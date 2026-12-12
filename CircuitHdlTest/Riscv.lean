-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdl.Examples.Riscv
import CircuitHdlTest.FifoHarness
import CircuitHdlTest.Riscv.Model
import CircuitHdlTest.Riscv.Programs

/-!
The single-cycle core against the veir-backed reference machine.

`CircuitHdlTest/Riscv/Alu.lean` proves each operation computes what RV64I says, at every input.
This file asks the other half of the question: does the core apply the right operation to the
right operands, put the result where the ISA says, and advance the program counter correctly. It
asks it by running programs on the design and on `RiscvModel` in lockstep and comparing the whole
architectural state -- program counter, thirty-two registers, sixty-four memory words -- after
**every** instruction rather than at the end.

Comparing after every instruction is what makes a difference nameable. A final-state comparison on
a program with a loop reports that two numbers differ and leaves the tick to be found by hand.

### Three layers, and what each adds

| | |
|---|---|
| the evaluator against the model | `report riscv`, five programs |
| **the lowered netlist** against the model | `report riscvNet`, the same programs under `Veir.Netlist` |
| the conventions neither comparison can see | `conventions`, pinned directly |

The second layer is the one that says anything about what would be built: a refinement result
about `CircuitHdl.Semantics` is a result about an evaluator. The third exists because the core
and the model share three decisions, and a convention both sides follow is undetectable by
comparing them -- the lesson `AGENTS.md` records from reversing `Port.wires` and `Port.signals`
together.

### The testbench is both memories

The core holds no memory, so this file supplies two. The instruction side reads `iaddr` out of the
simulation, fetches the word at that address from the program image, and drives it back on
`instr`; `RiscvModel.fetch` does the same against the same image, so the two machines are compared
on identical instruction streams and the fetch is never what differs. The data side is a
sixty-four word list threaded through the trace, read at `daddr` and written when `dwrite` says
so.

**A tick is three phases**, and the reason is that both reads are combinational and one of them
feeds the write. The core computes `daddr` from `instr` and the register file, so the testbench
cannot know which word to present until a settle has happened; and `amocas.d` then decides
`dwrite` by comparing that word against `rd`, so the write enable cannot be sampled until the
word has been presented and the logic settled again. Settle, answer, settle, step.

**The second of those phases arrived late, and nothing failed loudly when it was missing.**
Before `amocas.d`, `daddr`, `dwdata` and `dwrite` were decided by the instruction word and the
register file alone -- nothing came back from memory and influenced them -- so two phases
sufficed and this header said so. Compare-and-swap is the first instruction here with a
combinational path from `drdata` to `dwrite`, and it made that claim false. The testbench went
on sampling `dwrite` before `drdata` had been driven, compared the loaded value against a word
it had not yet supplied, and reported that the design declined a swap it had in fact performed.
The design was right and the harness was wrong, and the only thing that said so was running two
independently written descriptions of the instruction against each other.

There is still no fixed point to solve: `daddr` depends on nothing the memory returns, so
settle-answer-settle terminates. A design computing its *address* from loaded data would not
have that property.
-/

namespace CircuitHdl

open Lean
open Veir.Data

/-! ### The design is well formed -/

#guard (Module.check riscv).isOk
#guard riscv.singleClocked
#guard riscv.settleOrder.unresolved = []
#guard riscv.arrays = [(`x, [32], 64)]
-- No memory of its own: both are ports now, and the register file is the only array.
#guard riscv.mems = []

/-! ### The statements, taken from the design rather than transcribed

`CircuitHdlTest/Riscv/Alu.lean` reduces `riscvAlu` symbolically, and the two pieces that make
that possible are cheap enough to carry here before anything uses them. The core is not reduced
yet -- see the note at the end of this file for what it would cost.
-/

/-- The core's combinational statements, in source order, derived from the design.

`simp` unfolds `Module.ofItems` and `Item.processes` to arrive at the list the surface syntax
produced, so a symbolic proof reads the design rather than a copy of it. Both `riscvAlu`
instances are flattened into this list, which is why it is an order of magnitude longer than the
ALU's sixteen. -/
def riscvSteps : List Stmt := (riscv.body.filter (!Process.isSequential ·)).flatMap Process.body

#guard riscvSteps.length = 74

-- **The settle order is source order**, so `Module.settleWith` runs exactly `riscvSteps`.
--
-- A `#guard` rather than a theorem for the ALU's reason: `SettleOrder.of` goes through a
-- `Std.HashMap`, which the kernel cannot reduce, and `Stmt` derives `Repr` and not `BEq`.
--
-- Measured, by moving `assign pcPlus4 = pcr + 4;` below the `nextPc` that reads it: **this guard
-- is the only thing that fires**, and all five programs stay green on both semantics, because
-- the sort repairs the order the source lost. That is the whole point of carrying it -- the
-- behavioural checks cannot see a source order a symbolic proof would reduce through.
#guard toString (repr riscv.settleOrder.steps) = toString (repr riscvSteps)

-- The list is what a theorem reduces; `Module.settle` is what the design *means* -- every wire ⊥
-- when a settle starts, the blocks run to a fixed point. `Module.settlesAs` checks the two agree
-- under arbitrary inputs, from two seeds of the wires so that a statement missing from the list
-- is visible whatever it computes, and `Module.check` is what makes one pass in dependency order
-- reach the fixed point in general. Without this the theorems would be about a list and not about
-- the design.
#guard
  let σ := riscv.initState.apply
    [(`instr, .sig (Value.ofNat 32 0x00b50533)), (`drdata, .sig (Value.ofNat 64 77))]
  riscv.settlesAs σ riscvSteps

/-! ### Encoding instructions and the programs

Both live in `CircuitHdlTest/Riscv/Programs.lean`, shared with the five-stage core so the
two machines are compared over one instruction stream rather than two that happen to have
the same names.
-/

open RiscvPrograms

/-! ### Running the design

Reads go through `Query`, so the same driver serves the evaluator and the netlist: the bridge in
`CircuitHdlTest/FifoHarness.lean` keys a netlist state by the design's own names, and reassembles
`x`'s thirty-two `seq.firreg`s into the one cell `memOf?` expects.
-/

/-- How many words the testbench's data memory holds.

This is the testbench's choice now rather than the core's -- the core emits a whole 64-bit
address and has no opinion about what answers it. It has to agree with `RiscvModel.wordAt`, which
decodes bits 8..3 and so addresses exactly sixty-four words; `alias-512` below is what pins the
pair, since the model and this memory share the decode and a shared convention is invisible to
the comparison between them. -/
private def dmemWords : Nat := 64

/-- The architectural state as the testbench can see it, for comparison with the model. -/
private structure Arch where
  pc : Nat
  regs : List Nat
  mem : List Nat
  deriving DecidableEq, Repr

private def Arch.ofModel (s : RiscvModel) : Arch :=
  { pc := s.pc.toNat, regs := s.regs.map (·.toNat), mem := s.mem.map (·.toNat) }

/-- Run `n` instructions on a simulator, supplying both memories, and collect the state after
every tick. `none` once the simulation has failed or a read has gone missing, which is
distinguishable from a mismatch.

Two phases a tick. `Sim.settle` drives the instruction and runs the combinational logic without
taking an edge, which is what makes `daddr` readable; the word at that address then goes in on
`drdata` as part of `Sim.stepClock`, whose own pre-edge settle is where the load lands on
`wbval`. The header says why one settle is enough. -/
private def designTrace (s : Sim) (prog : List (BitVec 32)) (n : Nat) : Option (List Arch) :=
  go s.init (List.replicate dmemWords 0) n
where
  go (σ : s.Rep) (mem : List (BitVec 64)) : Nat → Option (List Arch)
    | 0 => some []
    | k + 1 => do
        let q := s.query σ
        let pc ← q.valueOf? `iaddr
        let instr := RiscvModel.fetch prog (BitVec.ofNat 64 pc)
        -- Annotated, because `State` is `List (Name × Cell)` and the `Value → Cell` coercion
        -- fires on a list literal only where a `State` is expected.
        let drive : State := [(`instr, Value.ofNat 32 instr.toNat), (`rst, Value.ofNat 1 0)]
        -- Phase one: settle, so the data port is driven and can be read.
        let σ1 := s.settle σ drive
        guard (s.ok σ1)
        let daddr ← (s.query σ1).valueOf? `daddr
        let idx := RiscvModel.wordAt (BitVec.ofNat 64 daddr)
        -- Phase two: settle again with the addressed word presented, **before** sampling the
        -- write, because `amocas.d` decides `dwrite` by comparing that word against `rd`.
        let answered : State := (`drdata, Value.ofNat 64 (mem.getD idx 0).toNat) :: drive
        let σ2 := s.settle σ1 answered
        guard (s.ok σ2)
        let q2 := s.query σ2
        let dwrite ← q2.valueOf? `dwrite
        let dwdata ← q2.valueOf? `dwdata
        -- Phase three: the edge.
        let σ' := s.stepClock `clk σ2 answered
        guard (s.ok σ')
        let mem' := if dwrite == 1 then mem.set idx (BitVec.ofNat 64 dwdata) else mem
        let q' := s.query σ'
        let pc' ← q'.valueOf? `iaddr
        let regs ← q'.memOf? `x
        return { pc := pc', regs := regs, mem := mem'.map (·.toNat) } :: (← go σ' mem' k)

/-- Where a run first disagrees with the model, named by tick and by field. -/
private def firstDiff (got : List Arch) (want : List Arch) : Option String :=
  let rec go : Nat → List Arch → List Arch → Option String
    | _, [], [] => none
    | i, g :: gs, w :: ws =>
        if g.pc != w.pc then some s!"tick {i} pc {g.pc} against {w.pc}"
        else if g.regs != w.regs then
          let bad := (List.range 32).filter (fun k => g.regs.getD k 0 != w.regs.getD k 0)
          let k := bad.head?.getD 0
          some s!"tick {i} x{k} {g.regs.getD k 0} against {w.regs.getD k 0}"
        else if g.mem != w.mem then
          let bad := (List.range dmemWords).filter (fun k => g.mem.getD k 0 != w.mem.getD k 0)
          let k := bad.head?.getD 0
          some s!"tick {i} mem[{k}] {g.mem.getD k 0} against {w.mem.getD k 0}"
        else go (i + 1) gs ws
    | i, _, _ => some s!"trace ended at tick {i}"
  go 0 got want

/-- One program against the model on one simulator. -/
private def checkOne (s : Sim) (name : String) (prog : List (BitVec 32)) (n : Nat) : String :=
  let want := (RiscvModel.run prog n RiscvModel.init).map Arch.ofModel
  match designTrace s prog n with
  | none => s!"{name}: simulation failed"
  | some got => match firstDiff got want with
    | none => s!"{name}: ok"
    | some d => s!"{name}: {d}"

private def report (s : Sim) : String :=
  String.intercalate "\n" (programs.map fun (name, prog, n) => checkOne s name prog n)

/-! ### The evaluator against the model -/

/--
info: arith: ok
loop: ok
jump: ok
mem: ok
branch: ok
loaduse: ok
fwdpri: ok
cas: ok
casalias: ok
mempair: ok
casslot: ok
-/
#guard_msgs in
#eval IO.println (report riscv)

/-! ### The lowered netlist against the model

The same five programs, the same model, and `Veir.Netlist` underneath instead of
`CircuitHdl.Semantics`. This is the layer that says anything about what would be built: the
evaluator result above is a result about an evaluator, and a lowering that emitted the wrong
operation would leave it green.

`riscv` lowers to 33 `seq.firreg`s and 737 operations -- smaller than the mesh's 7214, because an
operation here is 64 bits wide where the mesh's are 13, and the register file is one `seq.firreg`
per register rather than one per bit. A tick is correspondingly cheap, so the netlist runs the
whole program set rather than a sample of it.

Externalising the data memory moved the operation count by **seven**, 667 to 660, and left the
register count alone: a `seq.firmem` is not a `seq.firreg`, and what went was the memory with its
two ports, the address extract and the write-back multiplexer, against four new ports' worth of
`hw.output` operands. Worth stating because the number is so much smaller than the change reads
-- the datapath is where the operations are, and the memory was never much of it.
-/

private def riscvNet : Sim := lowered riscv

/--
info: arith: ok
loop: ok
jump: ok
mem: ok
branch: ok
loaduse: ok
fwdpri: ok
cas: ok
casalias: ok
mempair: ok
casslot: ok
-/
#guard_msgs in
#eval IO.println (report riscvNet)

/-! ### What comparing the two machines cannot see

Three restrictions on RV64I stand between this pair of machines and the architecture, and
`RiscvModel` restates each. A convention both sides follow is undetectable by comparing them --
`AGENTS.md` records the two occasions that bit, reversing `Port.wires` and `Port.signals`
together and making the array layout column-major -- so each is pinned against a written-out
expectation instead.

**Only two of the three are the core's**, and the distinction arrived with the memory ports.
An unimplemented opcode advancing as a no-op and `x0` reading zero are decisions the hardware
makes. The 512-byte aliasing is not: the core emits a whole 64-bit address, and the truncation
lives in `designTrace`'s memory and in `RiscvModel.wordAt`. `alias-512` therefore pins the
*testbench* now, which is a weaker claim than it used to make and the honest one -- a different
memory attached to the same core would alias differently or not at all. It is still worth
pinning, and for exactly the usual reason: the two sides share `wordAt`, so the comparison
between them cannot see it.

The lowered size is pinned for the mesh's reason: the numbers are allowed to move, but not
silently, since a change there means the backend emits different hardware for the same design.
-/

private def line [BEq α] [Repr α] (name : String) (actual expected : α) : String :=
  if actual == expected then s!"{name}: ok" else s!"{name}: {repr actual}"

/-- The program counter and selected registers after a run. -/
private def after (s : Sim) (prog : List (BitVec 32)) (n : Nat) (which : List Nat) :
    Option (Nat × List Nat) :=
  (designTrace s prog n).bind fun tr =>
    tr.getLast?.map fun a => (a.pc, which.map (a.regs.getD · 0))

/-- A store at `0x240` and a load at `0x40` reach the same word, because the testbench's memory
decodes bits 8..3 of the address the core presents. -/
private def pAlias : List (BitVec 32) :=
  [ addi 1 0 576, addi 2 0 123, sd 1 2 0, addi 3 0 64, ld 4 3 0 ]

/-- An all-zero word is not an RV64I instruction. The core has nowhere to report a refusal, so it
advances and writes nothing. -/
private def pUndef : List (BitVec 32) := [ 0, addi 1 0 7 ]

/-- A write addressed to `x0` is not observable, on that cycle or any later one. -/
private def pZero : List (BitVec 32) := [ addi 0 0 5, addR 1 0 0 ]

private def conventions : String :=
  String.intercalate "\n"
    [ line "alias-512" (after riscv pAlias 5 [4]) (some (20, [123]))
    , line "undefined-advances" (after riscv pUndef 2 [1]) (some (8, [7]))
    , line "x0-is-zero" (after riscv pZero 2 [0, 1]) (some (8, [0, 0]))
    , line "size" ((VeirBridge.of riscv).map (fun b => (b.info.regs.size, b.info.ops.size)))
        (some (33, 737)) ]

/--
info: alias-512: ok
undefined-advances: ok
x0-is-zero: ok
size: ok
-/
#guard_msgs in
#eval IO.println conventions

/-! ### What a compare-and-swap writes, and what the comparison cannot see

Everything above compares *architectural state*: the program counter, the registers, the
contents of memory. For `amocas.d` that is not the whole of the instruction's behaviour, and
the gap is the one the Arm paper on ASL and herd7 found between two descriptions of the same
compare-and-swap.

**Whether a failed swap performs a write is invisible in architectural state.** The two
readings -- leave memory alone, or write the loaded value straight back so the access is
unconditionally a read-modify-write -- put identical bytes in identical places. No sequence of
loads can distinguish them on one hart. They differ in the memory *model*, where a write is an
event other harts can order against, and this package has one hart and no memory model.

What it does have is an **external memory port**, and the question is answerable there: the
design either asserts `dwrite` on the failing cycle or it does not. That observability is a
consequence of taking the data memory out of the core, which was done for unrelated reasons.

So the write trace is pinned directly rather than compared against the model, because
`RiscvModel` has no opinion to compare with -- it holds memory contents, not memory events.

**Measured.** Making the design read the other way -- `dwrite = isStore | isCas` with
`dwdata = (isCas & ~casHit) ? drdata : rs2v`, so the access is unconditionally a
read-modify-write -- leaves **every** architectural check green: both report layers, all nine
programs, the program counter and thirty-two registers and sixty-four memory words compared
after every instruction. The only behavioural line that moves is `cas-writes`, from
`[(8, 90), (8, 123)]` to `[(8, 90), (8, 123), (8, 123)]`.

Two things follow, and the second is the uncomfortable one:

- the observability is an accident of an unrelated decision. Taking the data memory out of the
  core, done to give the boundary a sane shape and to make a symbolic proof tractable, is what
  put `dwrite` on a wire a testbench can watch. With the memory inside, the two readings would
  be indistinguishable by anything in this package;
- **`RiscvModel` and the design are both ours**, so this pair cannot reproduce the paper's
  result, only its shape. The Arm paper's force came from two independently maintained
  specifications disagreeing. Here the pin records what one description does; it does not
  arbitrate between two. `Veir.Data.RISCV` cannot help -- it has no memory instructions at all
  -- and Sail's `Zacas` can, which `scripts/sailgen.sh` could generate and the lean-sail licence
  currently stops anything depending on.
-/

/-- Every word this run writes, as `(word index, value)` in order, which is strictly more than
the memory contents record: a write of the value already present leaves no trace in the
contents and one entry here. -/
private def writeTrace (s : Sim) (prog : List (BitVec 32)) (n : Nat) : Option (List (Nat × Nat)) :=
  go s.init (List.replicate dmemWords 0) n
where
  go (σ : s.Rep) (mem : List (BitVec 64)) : Nat → Option (List (Nat × Nat))
    | 0 => some []
    | k + 1 => do
        let pc ← (s.query σ).valueOf? `iaddr
        let instr := RiscvModel.fetch prog (BitVec.ofNat 64 pc)
        let drive : State := [(`instr, Value.ofNat 32 instr.toNat), (`rst, Value.ofNat 1 0)]
        let σ1 := s.settle σ drive
        guard (s.ok σ1)
        let daddr ← (s.query σ1).valueOf? `daddr
        let idx := RiscvModel.wordAt (BitVec.ofNat 64 daddr)
        let answered : State := (`drdata, Value.ofNat 64 (mem.getD idx 0).toNat) :: drive
        let σ2 := s.settle σ1 answered
        guard (s.ok σ2)
        let dwrite ← (s.query σ2).valueOf? `dwrite
        let dwdata ← (s.query σ2).valueOf? `dwdata
        let σ' := s.stepClock `clk σ2 answered
        guard (s.ok σ')
        let mem' := if dwrite == 1 then mem.set idx (BitVec.ofNat 64 dwdata) else mem
        let rest ← go σ' mem' k
        return (if dwrite == 1 then (idx, dwdata) :: rest else rest)

/-- `pCas` stores 90 at word 8, swaps it to 123, and then fails to swap it to 99.

**Two writes, not three.** The third entry is the one a different reading of the instruction
would produce, and the one no comparison of architectural state could ask about. -/
private def casWrites : String :=
  line "cas-writes" (writeTrace riscv pCas 11) (some [(8, 90), (8, 123)])

/-- The aliasing program writes four times, and the third entry is the interesting one: it is
`amocas x3, x3, (x1)` storing 123 where 123 already sits, so memory contents are identical
either side of a write that definitely happened. -/
private def casAliasWrites : String :=
  line "casalias-writes" (writeTrace riscv pCasAlias 11)
    (some [(8, 64), (8, 123), (8, 123), (9, 123)])

/--
info: cas-writes: ok
casalias-writes: ok
-/
#guard_msgs in
#eval IO.println (casWrites ++ "\n" ++ casAliasWrites)

/-! ### Negative controls

Eight one-site mutations of the design, each run and each recorded with the programs it falsifies.
Unlike the ALU's, these are mutations of the *design* rather than of a knob: the comparison above
is behavioural, so a broken core produces a wrong report rather than a build error, and the report
names the tick and the field.

| mutation | falsifies |
|---|---|
| `aluB` takes the immediate under `OP` and the register otherwise | all five, at tick 0 or 1 |
| a taken branch advances by four | `loop` at tick 5, `branch` at tick 3 |
| `jalr` leaves bit 0 of its target set | `jump` at tick 2, `pc 5 against 4` |
| `x0` is an ordinary register | `jump` at tick 2, `x0 16 against 0` |
| the load does not assert `we` | `mem` at tick 3, `x3 0 against 90` |
| `dwdata` takes `rs1v` | `mem` at tick 2, `mem[8] 64 against 90` |
| `dwrite` is `isStore \| isLoad` | `mem` at tick 3, `mem[8] 0 against 90` |
| `daddr` is `aluA` | `mem` at tick 5, `mem[9] 0 against 90` |

The third is the one worth keeping. With `pJump`'s return written `jalr x0, 0(x1)` the computed
target was already even, deleting the mask disturbed nothing, and the control was worthless;
the offset is `1` now so the mask decides where control lands. That is the second time in this
pair of files a control was found to be vacuous by running the mutation rather than by reading it.

**The last three replace one that externalising the memory deleted.** `maddr` was `aluY[8:3]` and
its mutation to `aluY[7:2]` falsified `mem` at tick 2; with the address whole there is no slice
to skew, so that control had to be replaced rather than kept. One per wire of the new port is
what replaced it -- the data, the enable and the address -- and each falsifies `mem` at a
different tick, which is what says they are three controls rather than one written three ways.
All five of the original mutations were re-run after the restructuring and still falsify exactly
what they are recorded as falsifying: a change that quietly stopped one from biting would look
from here exactly like a change that worked.

### What a symbolic step theorem would still need

`CircuitHdlTest/Riscv/Alu.lean` reduces `riscvAlu` against an abstract state and proves ten
`bv_decide` theorems over every 64-bit input. The same thing for the core is what would make this
file's claim quantified over instruction words rather than over five programs. With the data
memory outside, a tick is a function of `pcr`, two register values, `instr` and `drdata` -- all
`BitVec` -- so the obstacle is the reduction rather than the statement. Two things were measured
rather than guessed before leaving it:

**The register-file read is not the fan-out it looks like.** `assign rs1v = x[rs1];` is
`Expr.select` over thirty-two elements at a symbolic index, and the fear was a thirty-two way
nested `ite` that would have needed a folding lemma in the style of `fold_lsStage`. It does not
produce one. Given `State.HoldsArray σ \`x ws 64` and a hypothesis for `rs1`, the reduction stops
at `ws[off]?` with `off` symbolic -- a single opaque term, which is exactly the shape the rest of
the datapath wants. What it needs is a `eval_select_singleton` lemma beside `eval_elem` in
`CircuitHdl/SelectChain.lean`, discharging the range side condition from `BitVec.isLt`, and the
read then behaves like any other `BitVec 64` the theorem quantifies over.

**The expensive part is that the ALU is instantiated twice.** Flattening puts both six-stage
shift chains into these seventy-one statements, and those chains are what cost the ALU's
reduction 12.9 s of its 67. `cmp` only ever computes `slt` or `sltu`, so its shifters are dead
in every arm a branch reaches -- but the reduction does not know that and will walk them anyway.
`fold_lsStage` and `fold_rsStage` are what keep each chain linear rather than exponential and
would have to be reused, not reinvented.
-/

end CircuitHdl
