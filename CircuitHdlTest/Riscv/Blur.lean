-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.FifoHarness
import CircuitHdlTest.Riscv.Model
import CircuitHdlTest.Riscv.Programs
import CircuitHdlTest.Riscv.BlurVeirProgram

/-!
The 3x3 blur as an RV64I program, on the five-stage core, against the dedicated datapath.

`CircuitHdl/Examples/Blur.lean` computes a blur in hardware and `CircuitHdl/Examples/Riscv/Pipelined.lean`
computes anything that can be written as instructions. This file puts the same frame through
both and compares the pixels -- and, more interestingly, the cost.

### The comparison worth having is not the pixels

That the two agree is close to a foregone conclusion: `CircuitHdlTest/Blur.lean` already pins the
hardware against `AbstractBlurModel`, so a correct program matching the model matches the
hardware by transitivity. The pixel comparison is here because it is the claim a reader wants
stated, not because it is independent of what is already checked.

What neither file says until now is what the dedicated datapath *buys*, and the two numbers are
far apart: a frame is `imgW*imgH + imgW + 3` cycles of hardware against some thousands of
instructions on the core. Both are pinned below.

### The program clamps at run time, and that is the point

The edge-replication rule could have been applied by the generator -- every address is known at
emit time, and an unrolled program would be shorter, faster and simpler. It would also share
`AbstractBlurModel.clampIdx` with the model it is compared against, and a convention both sides
follow cannot be checked by comparing them. So the program computes its own clamps in RV64I,
branchlessly, and `blurNoClamp` below is the control that says the comparison notices.

### What the memory holds

`RiscvModel.wordAt` truncates an address to bits 8..3, so the data memory is sixty-four
doublewords and both frames have to live in it. One pixel per doubleword, in the **hardware's own
packing** -- `0x00RRGGBB`, as `AbstractBlurModel` stores one -- so nothing is converted on either
side and the two results are compared as they are produced:

```
words  0 ..   w*h-1    the input frame
words  w*h .. 2*w*h-1  the output frame
```

At 5x4 that is forty of the sixty-four words.
-/

namespace CircuitHdl

open Lean
open RiscvPrograms

/-- Which single thing the generated program gets wrong. `ok` is the real one.

A knob rather than three transcriptions, for the reason `blurBent` in `CircuitHdlTest/Blur.lean`
is one: a separately written program is free to drift into testing something other than the
mutation it names. -/
inductive BlurAsm where
  /-- Nothing; `blurProgram w h .ok` is the program. -/
  | ok
  /-- The left column taken as `c - 1` with no guard, so the first column of every row reads
  off the start of its row instead of replicating. -/
  | noClamp
  /-- The centre tap weighted by two rather than four, so the kernel no longer sums to
  `blurDivisor`. -/
  | centre2
  deriving DecidableEq, Repr

/-! ### Registers the program uses

Written down because a generated program has no symbol table and a reader otherwise has to infer
the allocation from the uses. `w` and `h` are known to the generator, so they reach the program
as immediates and only `x18`/`x19` carry them -- `blt` compares two registers and the loop bounds
are the one place a constant has to be in one.
-/

private def rR  : BitVec 5 := 1   -- row
private def rC  : BitVec 5 := 2   -- column
private def rMid : BitVec 5 := 3  -- byte address of row r in the input frame
private def rUp : BitVec 5 := 4   -- ... of the row above, clamped
private def rDn : BitVec 5 := 5   -- ... of the row below, clamped
private def rOut : BitVec 5 := 6  -- byte address of the next output pixel
private def rCl : BitVec 5 := 7   -- column byte offsets, clamped
private def rCm : BitVec 5 := 8
private def rCr : BitVec 5 := 9
private def rB  : BitVec 5 := 10  -- the three channel accumulators
private def rG  : BitVec 5 := 11
private def rRr : BitVec 5 := 12
private def tA  : BitVec 5 := 13  -- scratch: address, loaded word, channel, two spares
private def tV  : BitVec 5 := 14
private def tC  : BitVec 5 := 15
private def t0  : BitVec 5 := 16
private def t1  : BitVec 5 := 17
private def rW  : BitVec 5 := 18  -- the loop bounds, for `blt`
private def rH  : BitVec 5 := 19

/-- A signed immediate as the twelve bits an I-type or S-type field holds. -/
private def im (n : Int) : BitVec 12 := BitVec.ofInt 12 n

/-- One tap: add the row base and the column offset, load the pixel, and accumulate each of its
three channels into its own register, shifted by `sh`.

`sh` is the tap's weight as a shift -- the kernel is `1 2 1 / 2 4 2 / 1 2 1`, so the weights are
exactly `1`, `2` and `4` and no multiply is needed, which matters because RV64I has none. A
weight of one emits no shift at all, which is why a corner tap is ten instructions and the centre
is thirteen.

The channels come out of the packed word with a shift and a mask; `andi` sign-extends its
immediate and `0xFF` is positive at twelve bits, so the mask is exact. -/
private def tap (rb co : BitVec 5) (sh : Nat) : List (BitVec 32) :=
  let weight : List (BitVec 32) := if sh == 0 then [] else [slli tC tC (BitVec.ofNat 6 sh)]
  [ addR tA rb co, ld tV tA 0 ]
    ++ [ andi tC tV 0xFF ] ++ weight ++ [ addR rB rB tC ]
    ++ [ srli tC tV 8,  andi tC tC 0xFF ] ++ weight ++ [ addR rG rG tC ]
    ++ [ srli tC tV 16, andi tC tC 0xFF ] ++ weight ++ [ addR rRr rRr tC ]

/-- The nine taps of one output pixel, in the kernel's own order.

Reading the weights off `AbstractBlurModel.blurWeight` would tie the program to the model; they
are written out here, and `blurProgram_weights_match_the_kernel` below checks the two agree
rather than arranging for them to. -/
private def taps (bug : BlurAsm) : List (BitVec 32) :=
  tap rUp rCl 0 ++ tap rUp rCm 1 ++ tap rUp rCr 0
    ++ tap rMid rCl 1 ++ tap rMid rCm (if bug == .centre2 then 1 else 2) ++ tap rMid rCr 1
    ++ tap rDn rCl 0 ++ tap rDn rCm 1 ++ tap rDn rCr 0

/-- Everything one output pixel costs, apart from the branch that closes the column loop.

The clamps are the first ten instructions and are the reason this is a loop. `cl` is `c - 1`
except at `c = 0`, where adding back the one-bit result of `c == 0` leaves it at zero; `cr` is
`c + 1` except at `c = w - 1`, where subtracting the same leaves it there. Neither branches.

The finish divides by `blurDivisor` with a four-place shift -- the weights sum to sixteen, so the
sum is below `2^12` and the quotient is a byte, needing no mask -- repacks the three channels into
the layout the input had, stores, and advances both the output pointer and the column. -/
private def pixelBody (w : Nat) (bug : BlurAsm) : List (BitVec 32) :=
  -- Column clamps, then each as a byte offset.
  (if bug == .noClamp then [ addi rCl rC (im (-1)) ]
   else [ sltiu t0 rC 1, addi rCl rC (im (-1)), addR rCl rCl t0 ])
  ++ [ xori t0 rC (im (w - 1)), sltiu t0 t0 1, addi rCr rC 1, subR rCr rCr t0,
       slli rCl rCl 3, slli rCm rC 3, slli rCr rCr 3 ]
  -- Three accumulators, cleared.
  ++ [ addi rB 0 0, addi rG 0 0, addi rRr 0 0 ]
  ++ taps bug
  -- Divide, repack, store, advance the output pointer.
  ++ [ srli rB rB 4, srli rG rG 4, srli rRr rRr 4,
       slli rG rG 8, slli rRr rRr 16,
       orR rB rB rG, orR rB rB rRr,
       sd rOut rB 0, addi rOut rOut 8, addi rC rC 1 ]

/-- The row head: the two neighbouring row bases, clamped, and the column counter.

`mid` is a running pointer advanced by `w * 8` each row, because RV64I has no multiply and `w * 8`
is not a power of two at every width. The neighbours are selected without a branch by masking:
`-t` is all ones when the predicate holds, so `andi` of it with `w * 8` is `w * 8` or zero. -/
private def rowHead (w h : Nat) : List (BitVec 32) :=
  let w8 : Nat := w * 8
  [ sltiu t0 rR 1, subR t1 0 t0, andi t1 t1 (im w8),
    addi rUp rMid (im (-(w8 : Int))), addR rUp rUp t1,
    xori t0 rR (im (h - 1)), sltiu t0 t0 1, subR t1 0 t0, andi t1 t1 (im w8),
    addi rDn rMid (im w8), subR rDn rDn t1,
    addi rC 0 0 ]

/-- The blur of a `w` by `h` frame, as RV64I.

The input frame is at address zero and the output at `w * h * 8`, one `0x00RRGGBB` pixel per
doubleword. Both loop backedges take their offsets from the length of what they jump over, so
nothing here depends on an instruction count written by hand.

The program ends in a branch to itself, so a tick budget only has to be large enough rather than
exact: every tick past the last store re-executes the same branch and changes nothing. -/
def blurProgram (w h : Nat) (bug : BlurAsm := .ok) : List (BitVec 32) :=
  let colNoBranch := pixelBody w bug
  let colBody := colNoBranch ++ [ blt rC rW (-(4 * colNoBranch.length : Int)) ]
  let rowNoBranch := rowHead w h ++ colBody ++ [ addi rMid rMid (im (w * 8)), addi rR rR 1 ]
  let rowBody := rowNoBranch ++ [ blt rR rH (-(4 * rowNoBranch.length : Int)) ]
  [ addi rR 0 0, addi rMid 0 0, addi rOut 0 (im (w * h * 8)),
    addi rW 0 (im w), addi rH 0 (im h) ]
    ++ rowBody
    ++ [ beq 0 0 0 ]

/-! ### The frame

The same ramp `CircuitHdlTest/Blur.lean` drives the hardware over: three channels moving at
different rates, so a program losing one is visible, over a pattern asymmetric in both axes. -/

/-- A 5x4 frame, `0x00RRGGBB` a pixel. -/
def blurImg : AbstractBlurModel :=
  { width := 5, height := 4, chanWidth := 8,
    pixels := (List.range 20).map fun i =>
      (i * 7 + 3) % 256 + ((i * 13 + 40) % 256) * 256 + ((i * 29 + 11) % 256) * 65536 }

/-- The data memory a run starts from: the frame at word zero, the rest zero. The output area
begins at word `w * h` and is written by the program. -/
def blurMem (img : AbstractBlurModel) : List (BitVec 64) :=
  (img.pixels.map (BitVec.ofNat 64)) ++ List.replicate (64 - img.pixels.length) 0

/-- The output frame, read back out of a data memory. -/
def blurOut (img : AbstractBlurModel) (mem : List (BitVec 64)) : List Nat :=
  (mem.drop img.size |>.take img.size).map (·.toNat)

/-! ### Running it

Two machines, one program. `RiscvModel` says what the program computes and needs no hardware;
the core says the hardware computes it.
-/

/-- The model after `n` instructions, as a fold rather than a recursion: at two and a half
thousand steps the recursive form is the slower of the two and buys nothing. -/
def blurOnModel (prog : List (BitVec 32)) (mem0 : List (BitVec 64)) (n : Nat) : RiscvModel :=
  (List.range n).foldl (fun s _ => s.step (RiscvModel.fetch prog s.pc))
    { RiscvModel.init with mem := mem0 }

/-- Run the core for `n` ticks and hand back the data memory.

Both memories answer the address presented on the **previous** tick, which is what
`CircuitHdlTest/Riscv/Pipelined.lean` establishes the pipeline expects, and one phase a tick
suffices for the reason recorded there: every signal read here is a register or driven straight
from one. The driver differs from that file's in the two ways this comparison needs -- it starts
from a loaded memory rather than zeros, and it reads the result out instead of comparing
retirements. -/
def blurOnCore (s : Sim) (prog : List (BitVec 32)) (mem0 : List (BitVec 64)) (n : Nat) :
    Option (List (BitVec 64)) :=
  go s.init mem0 0 0 n
where
  go (σ : s.Rep) (mem : List (BitVec 64)) (prevI prevD : Nat) :
      Nat → Option (List (BitVec 64))
    | 0 => some mem
    | k + 1 => do
        let instr := RiscvModel.fetch prog (BitVec.ofNat 64 prevI)
        let drive : State :=
          [ (`instr, Value.ofNat 32 instr.toNat),
            (`drdata, Value.ofNat 64 (mem.getD prevD 0).toNat),
            (`rst, Value.ofNat 1 0) ]
        let q := s.query σ
        let iaddr ← q.valueOf? `iaddr
        let daddr ← q.valueOf? `daddr
        let dwrite ← q.valueOf? `dwrite
        let dwdata ← q.valueOf? `dwdata
        let idx := RiscvModel.wordAt (BitVec.ofNat 64 daddr)
        let σ' := s.stepClock `clk σ drive
        guard (s.ok σ')
        let mem' := if dwrite == 1 then mem.set idx (BitVec.ofNat 64 dwdata) else mem
        go σ' mem' iaddr idx k

/-! ### What the two cost

The numbers this file exists for. A frame is `imgW*imgH + imgW + 3` ticks of `blur`, one pixel a
cycle plus the flush; the core spends 2645 instructions and 2860 cycles on the same frame, which
is 132 instructions a pixel and a hundred times the latency. The frame is actually complete at
tick 2639, six instructions before the program reaches its halt.

The gap is not the core being slow -- it retires at better than one instruction a cycle would
suggest, 2645 in 2860 with every load-use stall and taken branch included. It is that a blur is
nine multiply-accumulates and three channels of packing per pixel, and a datapath does all of it
at once where a scalar machine does one operation at a time and addresses each operand by hand.
-/

/-- Instructions the program retires before it reaches its halt, counted rather than written
down.

The program ends in a branch to itself, so "finished" is the program counter arriving at the
last instruction. Counting in one pass is what makes the figure a *check*: a tick count and an
instruction count written as literals on both sides of a comparison are compared with
themselves. -/
def blurInstrs (prog : List (BitVec 32)) (mem0 : List (BitVec 64)) (fuel : Nat) : Option Nat :=
  go { RiscvModel.init with mem := mem0 } 0 fuel
where
  halt : BitVec 64 := BitVec.ofNat 64 (4 * (prog.length - 1))
  go (s : RiscvModel) (n : Nat) : Nat → Option Nat
    | 0 => none
    | k + 1 => if s.pc == halt then some n else go (s.step (RiscvModel.fetch prog s.pc)) (n + 1) k

/-- `name: ok`, or `name: <what actually happened>`. -/
private def line [BEq α] [Repr α] (name : String) (actual expected : α) : String :=
  if actual == expected then s!"{name}: ok" else s!"{name}: {repr actual}"

private def sPort : AxisPort := { base := `s, clock := `clk, width := 24 }
private def mPort : AxisPort := { base := `m, clock := `clk, width := 24 }

/-- Every claim, in one evaluation so the core is driven once. -/
private def blurReport : String :=
  let prog := blurProgram 5 4
  let want := blurImg.blurred.pixels
  let core := riscvPipelined.fastSim
  let soft := blurOut blurImg (blurOnModel prog (blurMem blurImg) 2700).mem
  let hard := (blur 5 4 8).transfer sPort mPort blurImg.pixels
  String.intercalate "\n"
    [ -- The program is a blur. No hardware involved; if this fails nothing below is worth reading.
      line "program" soft want
      -- The core executes it, in 2645 instructions against the seven existing programs' 22.
    , line "core" ((blurOnCore core prog (blurMem blurImg) 2860).map (blurOut blurImg)) (some want)
      -- **2860 is exact**, pinned from both sides: the frame is complete at 2860 ticks and is
      -- not complete at 2859. A tick count asserted against itself would pass whatever the core
      -- did. The third component is the hardware's own latency for the same frame.
    , line "cycles"
        ((blurOnCore core prog (blurMem blurImg) 2860).map (blurOut blurImg) == some want,
         (blurOnCore core prog (blurMem blurImg) 2859).map (blurOut blurImg) == some want,
         blurImg.size + blurImg.width + 3)
        (true, false, 28)
      -- The comparison asked for. It *follows* from the line above and `CircuitHdlTest/Blur.lean`
      -- pinning the hardware against the same model, and is stated because it is the claim a
      -- reader wants rather than because it is independent of what is already checked.
    , line "hardware" hard (.ok soft)
      -- A flat frame is a fixed point of both, which is the property the replicated boundary
      -- buys and the sharpest single thing either implementation can be held to.
    , line "uniform"
        (blurOut (AbstractBlurModel.uniform 5 4 8 0xA5B4C3)
          (blurOnModel prog (blurMem (AbstractBlurModel.uniform 5 4 8 0xA5B4C3)) 2700).mem)
        (AbstractBlurModel.uniform 5 4 8 0xA5B4C3).blurred.pixels
      -- The program's own size, so a change to the generator shows up as a changed number
      -- rather than silently. Both counted: the static length from the list, the dynamic one by
      -- running to the halt.
    , line "size" (prog.length, blurInstrs prog (blurMem blurImg) 4000) (150, some 2645)
    , line "area"
        ((VeirBridge.of riscvPipelined).map (fun b => (b.info.regs.size, b.info.ops.size)),
         (VeirBridge.of (blur 5 4 8)).map (fun b => (b.info.regs.size, b.info.ops.size)))
        (some (89, 1095), some (14, 220)) ]

/--
info: program: ok
core: ok
cycles: ok
hardware: ok
uniform: ok
size: ok
area: ok
-/
#guard_msgs in
#eval IO.println blurReport

/-! ### Negative controls

Two mutations of the **program**, which is where they belong: a mutation of the core would be
caught by `CircuitHdlTest/Riscv/Pipelined.lean` and says nothing about whether this comparison
can fail.

Both are run on the model rather than the core, since what is being checked is that the
comparison notices a wrong blur, and the core has already been shown to execute whatever it is
given.
-/

private def wrongAt (bug : BlurAsm) (img : AbstractBlurModel) : List Nat :=
  let got := blurOut img (blurOnModel (blurProgram 5 4 bug) (blurMem img) 2700).mem
  (List.range img.size).filter fun i => got.getD i 0 != img.blurred.pixels.getD i 0

/-- The left column with its guard removed disturbs **exactly the left column** -- pixels 0, 5,
10 and 15 of a 5x4 frame, one per row -- which is what says the runtime clamp is what makes the
boundary right, and the reason the program loops rather than being unrolled at a known address.

A generator that clamped at emit time would share `AbstractBlurModel.clampIdx` with the model and
this line could not fail. -/
private def controlReport : String :=
  String.intercalate "\n"
    [ line "noClamp" (wrongAt .noClamp blurImg) [0, 5, 10, 15]
      -- …and on a *flat* frame it still shows, which is the opposite of what the hardware's
      -- matching mutation does. `CircuitHdlTest/Blur.lean` records that `noLeft` is invisible on
      -- a uniform image because every tap holds the same value; here the dropped guard sends the
      -- address *below* the frame rather than one pixel left, so rows 0 and 1 read a word the
      -- image never occupied. Predicted wrong before it was run, and recorded as measured.
    , line "noClamp-uniform" (wrongAt .noClamp (AbstractBlurModel.uniform 5 4 8 0xA5B4C3)) [0, 5]
      -- The centre weighted by two rather than four: the kernel stops summing to `blurDivisor`,
      -- so every pixel moves.
    , line "centre2" (wrongAt .centre2 blurImg).length 20 ]

/--
info: noClamp: ok
noClamp-uniform: ok
centre2: ok
-/
#guard_msgs in
#eval IO.println controlReport

/-! ## The same blur, compiled rather than written

`CircuitHdlTest/Riscv/BlurVeirProgram.lean` is the same computation compiled to RV64I by VeIR's
own backend -- `veir-opt -p=riscv` for instruction selection, LLVM's allocator for registers --
from the LLVM-dialect MLIR `scripts/genblur.py` emits. `scripts/veirblur.sh` regenerates it and
documents the chain.

**What is third-party here is the compilation, not the algorithm.** The loop nest, the nine taps
and the clamping are ours either way; what the backend supplies is instruction selection,
register allocation and scheduling. So this stands to the hand-written program as
`CircuitHdlTest/Fifo/Firrtl.lean` stands to the `module!` designs, and it is worth being precise
about that rather than claiming an independent description of a blur.

What it does buy, and the reason it is worth the two files:

- **The core runs words it was not written alongside.** Every other program the core has
  executed was encoded by `CircuitHdlTest/Riscv/Programs.lean`, whose encoders and the core's
  decoder were written together and could agree on a shared mistake. These came out of LLVM's
  assembler instead. Within this comparison they also reach `sub`, register-register `xor`,
  `bltu` and an actual `jal`/`jalr` call and return, none of which the hand-written program
  uses -- but the seven programs in `Riscv/Programs.lean` do, so that is coverage of *this
  comparison* and not of the core.
- **A second answer to "what does this cost".** Two independent attempts at the same program in
  the same instruction set land within 1.5% of each other, which is what says the figure is a
  property of the problem and the ISA rather than of either attempt.

### What the backend would not give

`llvm.select` lowers to `CZERO_EQZ`, from the Zicond extension, and there is no flag selecting
the target features. The generator therefore writes its clamps as `llvm.zext` of an `icmp`, which
the backend turns into `xor`/`sltiu` -- plain RV64I, and incidentally the same idiom the
hand-written program uses. Had it not had a branchless spelling available the comparison would be
between two different clamp strategies rather than two codegens.
-/

private def veirReport : String :=
  let want := blurImg.blurred.pixels
  let core := riscvPipelined.fastSim
  let run := fun n => (blurOnCore core veirBlurProgram (blurMem blurImg) n).map (blurOut blurImg)
  -- Bound so that it reads as one run, not to save one: hoisting these measured 14.89 s against
  -- 14.95 s inlined, which is inside the noise. The evaluator already shares the duplicate.
  let full := run 2835
  let short := run 2834
  String.intercalate "\n"
    [ -- The compiled program is a blur, on the model alone.
      line "veir-program" (blurOut blurImg (blurOnModel veirBlurProgram (blurMem blurImg) 2700).mem)
        want
      -- …and the core executes it. Same frame, same expected pixels as the hand-written program
      -- two reports up, so the two are compared through one image rather than two.
    , line "veir-core" full (some want)
      -- Exact, pinned from both sides for the reason the hand-written program's count is:
      -- complete at 2835 ticks and not complete at 2834.
    , line "veir-cycles" (full == some want, short == some want) (true, false)
      -- The two programs' cost, side by side. 155 static words against 150 -- VeIR's carries a
      -- four-instruction prologue the hand-written one does not need, so the `blur` function
      -- itself is 150 either way, which is a coincidence rather than a result. The dynamic
      -- figures are the comparison: 2608 instructions in 2835 cycles against 2645 in 2860, so
      -- the compiler is 1.4% ahead on instructions and 0.9% on cycles.
    , line "veir-size"
        (veirBlurProgram.length, blurInstrs veirBlurProgram (blurMem blurImg) 4000)
        (155, some 2608)
      -- Both retire at a shade over nine instructions every ten cycles, which is the same
      -- machine doing the same kind of work rather than two different schedules.
    , line "veir-vs-hand"
        ((blurProgram 5 4).length, blurInstrs (blurProgram 5 4) (blurMem blurImg) 4000)
        (150, some 2645) ]

/--
info: veir-program: ok
veir-core: ok
veir-cycles: ok
veir-size: ok
veir-vs-hand: ok
-/
#guard_msgs in
#eval IO.println veirReport

end CircuitHdl
