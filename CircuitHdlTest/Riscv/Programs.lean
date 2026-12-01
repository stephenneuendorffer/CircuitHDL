-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl

/-!
RV64I instruction encodings and the programs both cores are run on.

`CircuitHdlTest/Riscv.lean` drives the single-cycle core and `CircuitHdlTest/Riscv/Pipelined.lean`
the five-stage one, and they compare against the same `RiscvModel` over the same image. Sharing
the encoders and the programs is what makes those two results comparable: a program exercising a
hazard in one and a different instruction sequence in the other would leave the pipeline's extra
claim resting on nothing.

The encoders are shared with the model as well -- both machines are driven from one image -- so a
wrong encoder does not make a comparison lie, it makes a program test something other than its
name suggests. The three `#guard`s below pin encodings computable by hand against the ISA manual,
which is what keeps a program's name honest.
-/

namespace CircuitHdl
namespace RiscvPrograms

/-- An instruction word from its six fields, in the order RV64I lays them out. -/
def enc (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
    (op : BitVec 7) : BitVec 32 :=
  f7 ++ rs2 ++ rs1 ++ f3 ++ rd ++ op

/-- A byte offset as the 64-bit value a branch or jump field is cut from. -/
def off (n : Int) : BitVec 64 := BitVec.ofInt 64 n

def rT (f7 : BitVec 7) (f3 : BitVec 3) (rd rs1 rs2 : BitVec 5) : BitVec 32 :=
  enc f7 rs2 rs1 f3 rd 0x33
def iT (op : BitVec 7) (f3 : BitVec 3) (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  enc (imm.extractLsb 11 5) (imm.extractLsb 4 0) rs1 f3 rd op
def sT (f3 : BitVec 3) (rs1 rs2 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  enc (imm.extractLsb 11 5) rs2 rs1 f3 (imm.extractLsb 4 0) 0x23
def bT (f3 : BitVec 3) (rs1 rs2 : BitVec 5) (o : BitVec 64) : BitVec 32 :=
  enc (o.extractLsb 12 12 ++ o.extractLsb 10 5) rs2 rs1 f3
      (o.extractLsb 4 1 ++ o.extractLsb 11 11) 0x63
def uT (op : BitVec 7) (rd : BitVec 5) (imm : BitVec 20) : BitVec 32 := imm ++ rd ++ op
def jT (rd : BitVec 5) (o : BitVec 64) : BitVec 32 :=
  (o.extractLsb 20 20 ++ o.extractLsb 10 1 ++ o.extractLsb 11 11 ++ o.extractLsb 19 12)
    ++ rd ++ 0x6F#7

def addR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 0 0 rd rs1 rs2
def subR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 0x20 0 rd rs1 rs2
def sllR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 0 1 rd rs1 rs2
def sltR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 0 2 rd rs1 rs2
def sltuR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 0 3 rd rs1 rs2
def xorR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 0 4 rd rs1 rs2
def srlR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 0 5 rd rs1 rs2
def sraR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 0x20 5 rd rs1 rs2
def orR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 0 6 rd rs1 rs2
def andR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 0 7 rd rs1 rs2

-- Zicond, which shares `OP`'s opcode at `funct7 = 7`.
def czeroeqz (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 7 5 rd rs1 rs2
def czeronez (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 7 7 rd rs1 rs2

-- Two encodings this core deliberately does *not* implement, each sharing `OP`'s opcode with
-- something it does: `mul` is the M extension's multiply half, and `funct3 = 0` at
-- `funct7 = 7` is unassigned by Zicond. Both must advance without writing a register.
def mulR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 1 0 rd rs1 rs2
def zicondReserved (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 7 0 rd rs1 rs2

-- The M extension's division half, which shares `OP`'s opcode and is told apart by `funct7`.
def divR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 1 4 rd rs1 rs2
def divuR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 1 5 rd rs1 rs2
def remR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 1 6 rd rs1 rs2
def remuR (rd rs1 rs2 : BitVec 5) : BitVec 32 := rT 1 7 rd rs1 rs2

def addi (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 := iT 0x13 0 rd rs1 imm
def slti (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 := iT 0x13 2 rd rs1 imm
def sltiu (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 := iT 0x13 3 rd rs1 imm
def xori (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 := iT 0x13 4 rd rs1 imm
def ori (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 := iT 0x13 6 rd rs1 imm
def andi (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 := iT 0x13 7 rd rs1 imm
def slli (rd rs1 : BitVec 5) (sh : BitVec 6) : BitVec 32 :=
  iT 0x13 1 rd rs1 (0#6 ++ sh)
def srli (rd rs1 : BitVec 5) (sh : BitVec 6) : BitVec 32 :=
  iT 0x13 5 rd rs1 (0#6 ++ sh)
def srai (rd rs1 : BitVec 5) (sh : BitVec 6) : BitVec 32 :=
  iT 0x13 5 rd rs1 (0x10#6 ++ sh)
def lui (rd : BitVec 5) (imm : BitVec 20) : BitVec 32 := uT 0x37 rd imm
def auipc (rd : BitVec 5) (imm : BitVec 20) : BitVec 32 := uT 0x17 rd imm
def jal (rd : BitVec 5) (o : Int) : BitVec 32 := jT rd (off o)
def jalr (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 := iT 0x67 0 rd rs1 imm
def beq (rs1 rs2 : BitVec 5) (o : Int) : BitVec 32 := bT 0 rs1 rs2 (off o)
def bne (rs1 rs2 : BitVec 5) (o : Int) : BitVec 32 := bT 1 rs1 rs2 (off o)
def blt (rs1 rs2 : BitVec 5) (o : Int) : BitVec 32 := bT 4 rs1 rs2 (off o)
def bge (rs1 rs2 : BitVec 5) (o : Int) : BitVec 32 := bT 5 rs1 rs2 (off o)
def bltu (rs1 rs2 : BitVec 5) (o : Int) : BitVec 32 := bT 6 rs1 rs2 (off o)
def bgeu (rs1 rs2 : BitVec 5) (o : Int) : BitVec 32 := bT 7 rs1 rs2 (off o)
def ld (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 := iT 0x03 3 rd rs1 imm
/-- `amocas.d rd, rs2, (rs1)` from Zacas: funct5 `00101`, `aq` and `rl` clear, doubleword
width. The comparand is whatever `rd` holds, which is why the operand order reads oddly. -/
def amocas (rd rs2 rs1 : BitVec 5) : BitVec 32 := enc 0x14 rs2 rs1 3 rd 0x2F
def sd (rs1 rs2 : BitVec 5) (imm : BitVec 12) : BitVec 32 := sT 3 rs1 rs2 imm

-- Three encodings computable by hand from the ISA manual, so that a wrong encoder is caught here
-- rather than by a program quietly testing an instruction other than the one it names.
#guard addi 1 0 5 = 0x00500093#32
#guard addR 3 1 2 = 0x002081B3#32
#guard lui 1 0x12345 = 0x123450B7#32

/-! ### The programs -/

/-- Every `OP` and `OP-IMM` form, plus `LUI` and `AUIPC`, on operands that straddle the sign bit:
`x2` holds all ones, so the signed and unsigned comparisons disagree and the two right shifts do
as well. -/
def pArith : List (BitVec 32) :=
  [ lui 1 0x12345, addi 2 0 0xFFF, addi 3 0 7,
    addR 4 1 3, subR 5 1 3, andR 6 1 2, orR 7 3 1, xorR 8 1 2,
    sllR 9 3 3, srlR 10 2 3, sraR 11 2 3, sltR 12 2 3, sltuR 13 2 3,
    slti 14 2 5, sltiu 15 2 5, xori 16 3 0xFFF, ori 17 3 8, andi 18 2 0x55,
    slli 19 3 40, srli 20 2 40, srai 21 2 40, auipc 22 1 ]

/-- A backward branch: accumulate `1 + 2 + 3 + 4 + 5` and fall out when the counter reaches six.
The loop runs five times, so the trace covers a branch taken repeatedly and then not. -/
def pLoop : List (BitVec 32) :=
  [ addi 1 0 0, addi 2 0 1, addi 3 0 6,
    addR 1 1 2, addi 2 2 1, blt 2 3 (-8), addi 4 0 99 ]

/-- A jump and an indirect return, which is the only path that writes `pc + 4` to a register.

The return is `jalr x0, 1(x1)` rather than `jalr x0, 0(x1)` so that the computed target is **odd**
and the ISA's clearing of bit 0 decides where control lands. With the zero offset the mask was
dead: deleting it from the design disturbed nothing, measured. -/
def pJump : List (BitVec 32) :=
  [ jal 1 8, addi 5 0 11, addi 6 0 22, jalr 0 1 1, addi 7 0 33 ]

/-- Stores and loads at three word addresses, including one holding all ones. -/
def pMem : List (BitVec 32) :=
  [ addi 1 0 0x40, addi 2 0 0x5A, sd 1 2 0, ld 3 1 0,
    addi 4 1 8, sd 1 3 8, ld 5 4 0, addi 6 0 0xFFF, sd 1 6 16, ld 7 1 16 ]

/-- All six branch kinds, each on operands that make the answer depend on signedness: `x10` is
negative, so `blt` takes where `bltu` does not. -/
def pBranch : List (BitVec 32) :=
  [ addi 1 0 5, addi 2 0 7, addi 10 0 0xFFF,
    beq 1 1 8, addi 3 0 1, bne 1 1 8, addi 4 0 2,
    blt 1 2 8, addi 5 0 3, bge 1 2 8, addi 6 0 4,
    bltu 10 1 8, addi 7 0 5, blt 10 1 8, addi 8 0 6, addi 9 0 7 ]

/-- A load whose result the *next* instruction consumes, which is the one hazard forwarding
cannot cover: the value arrives from memory at the end of MEM, and the consumer wants it in EX
one tick earlier. The five-stage core stalls a cycle; the single-cycle core has no such notion
and runs the same program unchanged.

Measured, and the reason this program exists: none of the five programs above contains a
load-use pair. `pMem`'s loads are consumed two or more instructions later, so the interlock
could be deleted without any of them noticing. -/
def pLoadUse : List (BitVec 32) :=
  [ addi 1 0 0x40, addi 2 0 0x5A, sd 1 2 0,
    ld 3 1 0, addi 4 3 1, addR 5 3 4, ld 6 1 0, sd 1 6 8 ]

/-- Two instructions in flight writing the same register, with a third reading it. The consumer
must take the **newer** value, so the forwarding network's priority between EX/MEM and MEM/WB
decides the answer.

Also absent from the five above, and the subtlest of the hazards: a design preferring the older
source is wrong only when both match, which needs two writers to one register within three
instructions. `x1` is written twice in a row here and read immediately after, so `addR 2 1 0`
must see 7 rather than 5, and `addR 3 1 0` the tick later must see 7 as well. -/
def pFwdPriority : List (BitVec 32) :=
  [ addi 1 0 5, addi 1 0 7, addR 2 1 0, addR 3 1 0, addi 1 1 1, addR 4 1 0 ]

/-- Compare-and-swap, succeeding and then failing.

`x3` holds 90 and memory holds 90, so the first swap takes and leaves 123 behind; `x5` holds 90
and memory now holds 123, so the second does not. Both write the *loaded* value to their
destination, so `x3` ends at 90 and `x5` at 123 -- a failed compare-and-swap is still a load. -/
def pCas : List (BitVec 32) :=
  [ addi 1 0 0x40, addi 2 0 0x5A, sd 1 2 0,
    addi 3 0 0x5A, addi 4 0 0x7B, amocas 3 4 1,
    addi 5 0 0x5A, addi 6 0 0x63, amocas 5 6 1,
    ld 7 1 0 ]

/-- The three aliasing cases, which exist only because Zacas puts the comparand in `rd`.

Each of the three succeeds, which took arranging: a failing swap exercises the aliasing far
less, since nothing is written and the destination takes the loaded value either way.

`sd x1, 0(x1)` first stores the address at the address, so `amocas x1, x4, (x1)` compares `x1`
against a word equal to `x1` and takes. The destination is also the address register, so `x1`
ends holding the value loaded from the address it used to name.

`amocas x3, x3, (x1)` offers the comparand as the new value, so a success stores exactly what
it compared -- **a write of the word already present**. Memory contents cannot record that one
happened; the write trace can, which is the same observation the failing swap makes from the
other side.

`amocas x0, x4, (x1)` compares against zero and discards the loaded value, since `x0` absorbs
the write-back. The swap happens because the word is still zero. -/
def pCasAlias : List (BitVec 32) :=
  [ addi 1 0 0x40, sd 1 1 0, addi 4 0 0x7B,
    amocas 1 4 1,
    addi 1 0 0x40, addi 3 0 0x7B, amocas 3 3 1,
    addi 1 0 0x48, amocas 0 4 1,
    ld 5 1 0 ]

/-- Two stores and two loads at two addresses, arranged so that **three memory operations fall
in one three-wide group**. The five-stage core cannot tell this program from any other; the
three-issue core issues one memory operation per group and this is what makes it do so.

Measured, and the reason this program exists: none of the nine above has two memory operations
within three instructions, so the three-issue core's one-memory-operation rule could be deleted
without any of them noticing -- the `noMemLimit` control was `CLEAN` before this existed, which
is the same way `fwdPriority` and `noLoadUse` were found worthless before `pFwdPriority` and
`pLoadUse` did.

The two stores write different addresses and the two loads read them back separately, so a lost
store shows in memory and a load answered from the other address shows in a register. -/
def pMemPair : List (BitVec 32) :=
  [ addi 1 0 0x40, addi 2 0 11, addi 3 0 22,
    sd 1 2 0, sd 1 3 8, ld 4 1 0, ld 5 1 8 ]

/-- A compare-and-swap that reaches a slot other than slot 0, which the three-issue core
refuses and which nothing else here produces.

The filler is the point rather than an accident. An atomic's comparand is read from its
destination register, and the core's comparand interlock holds the atomic in ID while anything
in flight writes that register -- so an atomic only reaches a non-zero slot when its comparand
was written at least four groups earlier. Thirteen instructions is the shortest arrangement
that puts one there: `x3` is written by the first instruction of group 0 and the atomic is the
second slot of group 4.

With the slot rule the atomic ends the group and starts the next one in slot 0. Without it, the
atomic issues in slot 1 and the comparand read -- which exists only for slot 0 -- hands it
whatever slot 0's destination register held, so the swap compares 90 against 9 and declines. -/
def pCasSlot : List (BitVec 32) :=
  [ addi 3 0 0x5A, addi 4 0 0x7B, addi 1 0 0x40,
    sd 1 3 0, addi 5 0 1, addi 6 0 2,
    addi 7 0 3, addi 8 0 4, addi 9 0 5,
    addi 10 0 6, addi 11 0 7, addi 12 0 8,
    addi 13 0 9, amocas 3 4 1, ld 14 1 0 ]

/-! ### The division programs, which are deliberately not in the table below

`programs` is run by all three cores, and **only the five-stage core implements the M
extension**. Putting a division in it would hand a word to the single-cycle core and to the
three-issue one that neither decodes, where `RiscvModel` now says what it means -- so the two
would disagree about an instruction that is not a bug in either. They live here rather than in
the test module because the encoders do.

The arithmetic corners are *not* what these are for. `CircuitHdlTest/Riscv/Div.lean` covers
those exhaustively against `Veir.Data.RISCV`, at a cost of one small module rather than
sixty-five ticks of a hundred-statement datapath per division. What a program has to show is
the integration: that the opcode decodes, that the stall holds the right stages, that the
answer reaches the register file, and that the handshake survives the two arrangements the
divider's header says are difficult. -/

/-- Decode, both signednesses, a division immediately after a division, and an instruction
reading a division's result out of the forwarding network.

**Two divisions rather than four**, which is a cost decision and not an accident. Each costs
sixty-six ticks of the association-list evaluator here and sixty-six more of the netlist, and
`CircuitHdlTest/Riscv/Div.lean` covers the arithmetic over 212 divisions for a fraction of
one. What a program has to reach is the pair of control bits, and **the two chosen sit off the
diagonal deliberately**: `remu` is `sgn = 0, remSel = 1` and `div` is `sgn = 1, remSel = 0`.
Driving each bit to both values is not enough on its own -- `divu` and `rem`, the diagonal
pair, do that too, and were tried. Swapping the divider's two control bits in the instance
leaves them both unchanged, so that mutation came back CLEAN. Off the diagonal each becomes
the other operation and the swap is caught. -/
def pDiv : List (BitVec 32) :=
  [ addi 1 0 100, addi 2 0 7, addi 6 0 (-100),
    remuR 3 1 2,            -- 100 % 7 = 2; unsigned, remainder
    divR 4 6 2,             -- -100 / 7 = -14; signed, quotient, and back to back with the
                            -- division before it, so `req` never falls between the two
    addR 5 3 4 ]            -- -12, forwarded out of EX/MEM behind a division

/-- Both Zicond operations against both outcomes of their condition, and an instruction
reading a conditional zero out of the forwarding network.

`x1` is the copied value and `x2`/`x3` the two conditions, so the four conditional moves cover
the whole truth table of `(operation, condition is zero)` -- which is the entire input space
once the copied value is treated as opaque, since neither operation inspects it. -/
def pCzero : List (BitVec 32) :=
  [ addi 1 0 42, addi 2 0 0, addi 3 0 7,
    czeroeqz 4 1 2,         -- condition zero: write 0
    czeroeqz 5 1 3,         -- condition non-zero: copy 42
    czeronez 6 1 2,         -- condition zero: copy 42
    czeronez 7 1 3,         -- condition non-zero: write 0
    addR 8 5 6 ]            -- 84, forwarded out of EX/MEM behind a conditional zero

/-- The two unimplemented encodings that share `OP`'s opcode, each of which must leave its
destination register alone.

Without the `funct7` tests in `isOp` both decode as a plain logical operation -- `idAluOp` is
`{funct7[5], funct3}` and `funct7[5]` is clear in each -- so each would write the sum of its
operands. **No other program distinguishes that**, measured: deleting either test from the
design leaves every other program in the suite green, because a division and a conditional
zero both override the ALU result in EX whatever the decode said about them. The only
observable consequence is an encoding that should write nothing writing something, which needs
such an encoding in a program.

`x1` is preloaded and read afterwards so a spurious write shows up twice over. -/
def pUnimpl : List (BitVec 32) :=
  [ addi 1 0 111, addi 2 0 6, addi 3 0 3,
    mulR 1 2 3,             -- must not write: x1 stays 111, not 9
    zicondReserved 4 2 3,   -- must not write: x4 stays 0, not 9
    addR 5 1 2 ]            -- 117, so a clobbered x1 propagates

/-- A division entering EX on the tick an atomic enters MEM, which is the only way to get
`exBusy` and `memBusy` high together, plus both zero-divisor answers.

The overlap is cheap rather than dangerous, and measuring it is what corrected the divider's
header: a division entering EX as an atomic enters MEM runs through the atomic's busy cycle, so
it costs the pipeline sixty-five ticks where an isolated one costs sixty-six. `exBusy` bubbles
EX/MEM, so the atomic is gone a tick later and the two never contend again.

One division rather than two. The second was a remainder by zero, which
`CircuitHdlTest/Riscv/Div.lean` already covers at both signednesses, and sixty-six ticks of
two semantics is a high price for a second copy. -/
def pDivCas : List (BitVec 32) :=
  [ addi 1 0 0x40, addi 2 0 55, sd 1 2 0,
    addi 3 0 55, addi 4 0 99,
    amocas 3 4 1,           -- two cycles in MEM
    divuR 5 2 0 ]           -- enters EX as the atomic enters MEM; divisor x0 is zero

/-- Each program with a name and a tick count that carries it past its last instruction. -/
def programs : List (String × List (BitVec 32) × Nat) :=
  [ ("arith", pArith, 23), ("loop", pLoop, 20), ("jump", pJump, 12),
    ("mem", pMem, 11), ("branch", pBranch, 14),
    ("loaduse", pLoadUse, 9), ("fwdpri", pFwdPriority, 7),
    ("cas", pCas, 11), ("casalias", pCasAlias, 11),
    ("mempair", pMemPair, 8), ("casslot", pCasSlot, 16) ]


end RiscvPrograms
end CircuitHdl
