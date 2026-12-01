-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.FifoHarness
import CircuitHdlTest.Riscv.Model
import CircuitHdlTest.Riscv.Programs
import CircuitHdlTest.Riscv.Hazard

/-!
The five-stage core against the same reference machine, compared at retirement.

`CircuitHdlTest/Riscv.lean` compares the single-cycle core's whole architectural state after
every tick, which it can do because every tick of that design *is* an instruction. Nothing of
the sort is available here. Five instructions are in flight, the register file holds a mixture
of committed values and values the ISA says are not yet written, `iaddr` is a fetch pointer
rather than an architectural program counter, and two of the five may be on a path a branch is
about to discard.

### What is compared, and when

**One model step per retirement.** Each tick, the MEM/WB register is read: when `mw_valid` is
low -- a bubble, a stall or a flush -- nothing is compared and the model does not advance. When
it is high, the retiring instruction's `mw_pc` is checked against the model's program counter
*before* the step, and the register file against the model's *after* it. A pipeline is correct
exactly when the sequence of retirements is the sequence of instructions the ISA says to
execute, with the effects the ISA gives them, and that is what the pair of checks says.

**Both memories answer one cycle after the address**, which is what a real RAM does and what
the pipeline is for. The driver carries the two addresses the core presented on the *previous*
tick and answers those, rather than answering the address it is looking at.

**The answer is driven and settled before the port is read**, which this driver did not do
until `pCasSlot` existed, and the history is worth keeping because the broken version looked
right for a long time.

Most of what the driver reads -- `iaddr`, `daddr`, `mw_valid`, `mw_pc` -- is a register or a
wire driven straight from one, so none of it depends on `instr` or `drdata`. `dwrite` was in
that list and stopped being in it when `amocas.d` arrived: an atomic presents its conditional
write in the second of its two MEM cycles with `dwrite` gated by `casHit`, and `casHit` is a
comparison against `drdata`. The port's write enable is combinational in the word the port
returned, so a sample taken before the answer is driven is a sample against the *previous*
answer.

**Every compare-and-swap program passed anyway**, by an accident of the comparand interlock.
`pCas` and `pCasAlias` both stall their atomics in ID waiting for `rd`, and a payload advances
into EX/MEM whether or not its valid bit does, so the atomic's address sits on `daddr` for
several ticks before the atomic is valid in MEM -- long enough that the stale answer is the
word at the right address. `pCasSlot` is the first program whose atomic is not preceded by a
stall, and it reported `retire 14 x14 90 against 123`: a swap declining because `casHit`
compared against the word at the address of the `addi` that had been in MEM two ticks earlier.
The design was right and the driver was wrong, which is the harder of the two to notice.

`CircuitHdlTest/Riscv.lean` has paid for this phase since compare-and-swap was added to the
single-cycle core, and `AGENTS.md` records it as the thing that caught the memory protocol
breaking silently there. This file is the second time the same hazard has been met, and the
second time a *new program* rather than a reading of the code is what found it.

**The MEM/WB register is read through `Query`, not through a debug port.** `VeirBridge` keys a
netlist state by the design's own register names, so the same driver reads `mw_valid` and
`mw_pc` out of the evaluator and out of `Veir.Netlist` alike. The alternative is an RVFI-style
retirement port, which would be hardware existing only to be observed; this design has none.

**Memory is compared once, at the end.** A store writes memory in MEM and retires in WB, so for
one tick the testbench's memory holds a store the model has not yet made. Comparing memory at
retirement would report a difference on every store and say nothing about the design. Running
past the last instruction drains the pipeline, and the two memories are compared there.

### Two claims, and a third that would prove nothing

| | |
|---|---|
| the retirement sequence matches `RiscvModel` | `report riscvPipelined`, every shared program |
| the lowered netlist retires identically | `report pipeNet`, the same list |

A direct comparison between the two cores looks like the obvious third check and **is vacuous**,
which is worth recording rather than discovering twice. `checkOne` compares the program counter
and all thirty-two registers at every retirement against `modelTrace`, so two designs that both
pass agree with each other by construction: there is nothing a core-to-core comparison could
report that the model comparison has not already reported. `AGENTS.md`'s rule is that a check
unable to fail is worth nothing, and this one cannot.

The comparison that would *not* be vacuous is against a model written somewhere else, which is
what `CircuitHdlTest/Riscv/Alu.lean` already does for the arithmetic by calling `Veir.Data.RISCV`
rather than restating it. `RiscvModel`'s decode is this repository's, so a misreading of RV64I
shared by the model and both cores stays invisible here whatever is compared against what.
-/

namespace CircuitHdl

open Lean
open Veir.Data
open RiscvPrograms

/-! ### The design is well formed

`settleOrder.unresolved` matters more here than anywhere else in the package. Forwarding is a
genuine feedback path -- EX reads a value the stage ahead of it is producing -- so a
combinational loop is a real possibility rather than a formality, and `AGENTS.md` records that
the mesh's first switch closed exactly such a loop while simulating correctly on its own.
-/

#guard (Module.check riscvPipelined).isOk
#guard riscvPipelined.singleClocked
#guard riscvPipelined.settleOrder.unresolved = []
#guard riscvPipelined.arrays = [(`x, [32], 64)]
#guard riscvPipelined.mems = []
#guard ((riscvPipelined.body.filter (!Process.isSequential ·)).flatMap Process.body).length = 127

-- The lowered pair, pinned for the mesh's reason: the numbers may move, but not silently.
--
-- 72 `seq.firreg`s and 795 operations, against the single-cycle core's 33 and 660. The register
-- count is the honest measure of what a pipeline costs -- 32 of those are the file, which both
-- designs have, so the pipeline registers are 39 against the single-cycle core's 1. The
-- operation count moves far less, by a fifth, because the datapath is the same datapath: a
-- pipeline does not compute more, it computes the same things further apart.
--
-- Synchronous memory cost **two registers and three operations**, 70 to 72 and 792 to 795: the
-- instruction hold buffer's valid bit, `mw_isLoad`, and the multiplexers selecting between the
-- buffer and the port and between `mw_val` and `drdata`. A memory latency is almost free in the
-- core and expensive in the schedule, which is the usual shape and the reason to pipeline.
--
-- The divider is 12 registers and 92 operations of that, 77 to 89 and 1003 to 1095: eleven
-- registers in `riscvDiv` itself -- pinned separately in `CircuitHdlTest/Riscv/Div.lean` --
-- and `de_isDiv` to carry the opcode into EX. A sixty-six-cycle operation costs about as much
-- area as the whole five-stage control path, which is the trade a divider is.
--
-- Zicond is 1 register and 19 operations on top, 89 to 90 and 1095 to 1114 -- `de_isCzero`,
-- a 64-bit comparison against zero and a multiplexer. The contrast with the divider is the
-- point of putting both in one patch: two instructions for a twentieth of what four cost.
#guard ((VeirBridge.of riscvPipelined).map (fun b => (b.info.regs.size, b.info.ops.size)))
         = some (90, 1114)

-- The hazard unit stands alone as well, which is what lets `CircuitHdlTest/Riscv/Hazard.lean`
-- check the policy without a datapath around it.
#guard (Module.check riscvHazard).isOk
#guard riscvHazard.settleOrder.unresolved = []

/-! ### Running the design

The two-phase tick is the single-cycle core's: settle with the instruction to learn `daddr`,
then take the edge with the addressed word on `drdata`. What differs is everything after the
edge, since a tick is no longer an instruction. -/

/-- How many words the testbench's data memory holds, as in `CircuitHdlTest/Riscv.lean`: the
core emits a whole 64-bit address and the decode is `RiscvModel.wordAt`. -/
private def dmemWords : Nat := 64

/-- One retirement: the program counter of the instruction leaving WB, and the register file as
it stands after the write-back. -/
private structure Retire where
  pc : Nat
  regs : List Nat
  deriving DecidableEq, Repr

/-- The retirement trace of `n` ticks, and the memory the run left behind.

`none` once the simulation has failed or a read has gone missing, which is distinguishable from
a mismatch. Ticks on which nothing retires contribute nothing to the list, so its length is the
number of instructions the design believes it executed -- which is itself a thing worth
comparing, and a pipeline that retired a flushed instruction would be caught by the count before
any value was examined.

Public for `CircuitHdlTest/Riscv/PipeTiming.lean`, which compares the tick each instruction
retired on against what the timing model predicts. -/
def retireTraceAt (s : Sim) (prog : List (BitVec 32)) (n : Nat) (stale : Nat := 0) :
    Option (List (Nat × Retire) × List Nat) :=
  go s.init [List.replicate dmemWords 0] 0 0 0 n
where
  -- `hist` is the memory now, then one tick ago, and so on. A read is answered from
  -- `hist[stale]`, so `stale = 0` is a memory that publishes a write immediately and anything
  -- larger is one that lags. The lag exists for `CircuitHdlTest/Riscv/MemoryOrder.lean`, whose
  -- sequential-consistency family needs a way to fail; `stale = 0` is what every other caller
  -- gets and what the design is entitled to assume.
  go (σ : s.Rep) (hist : List (List (BitVec 64))) (prevI prevD tick : Nat) :
      Nat → Option (List (Nat × Retire) × List Nat)
    | 0 => some ([], (hist.headD []).map (·.toNat))
    | k + 1 => do
        -- Answer the addresses presented on the previous tick, which is what a synchronous
        -- memory does. At the first tick there is no previous address; the core is still in
        -- its power-up state with `fd_valid` low, so whatever is answered is discarded.
        let instr := RiscvModel.fetch prog (BitVec.ofNat 64 prevI)
        let drive : State :=
          [ (`instr, Value.ofNat 32 instr.toNat),
            (`drdata, Value.ofNat 64 ((hist.getD stale (hist.headD [])).getD prevD 0).toNat),
            (`rst, Value.ofNat 1 0) ]
        -- What the core is presenting *during* this tick, to be answered on the next one, and
        -- what retires at this tick's edge. The answer is driven and settled *before* any of
        -- it is read, because `dwrite` depends on `drdata` through an atomic's `casHit`: see
        -- the note above on the phase this costs and the program that found it necessary.
        let σs := s.settle σ drive
        guard (s.ok σs)
        let q := s.query σs
        let iaddr ← q.valueOf? `iaddr
        let daddr ← q.valueOf? `daddr
        let dwrite ← q.valueOf? `dwrite
        let dwdata ← q.valueOf? `dwdata
        let idx := RiscvModel.wordAt (BitVec.ofNat 64 daddr)
        let σ' := s.stepClock `clk σs drive
        guard (s.ok σ')
        -- A store commits at the edge of the tick its address is presented, so the word is in
        -- place for any read answered from the next tick onwards.
        let mem := hist.headD []
        let mem' := if dwrite == 1 then mem.set idx (BitVec.ofNat 64 dwdata) else mem
        -- `mw_valid` and `mw_pc` are read **before** the edge: the MEM/WB register then holds
        -- the instruction about to retire, and after the edge it already holds the next one.
        -- The register file is read **after**, since the write-back is what the edge performs.
        -- Reading both from the same side is an off-by-one that reports every first retirement
        -- as having written nothing.
        let valid ← q.valueOf? `mw_valid
        let rpc ← q.valueOf? `mw_pc
        let q' := s.query σ'
        let (rest, finalMem) ← go σ' ((mem' :: hist).take (stale + 1)) iaddr idx (tick + 1) k
        if valid == 1 then
          let regs ← q'.memOf? `x
          return ((tick, { pc := rpc, regs := regs }) :: rest, finalMem)
        else
          return (rest, finalMem)

/-- The retirements without their ticks, which is what the comparison wants. -/
private def retireTrace (s : Sim) (prog : List (BitVec 32)) (n : Nat) (stale : Nat := 0) :
    Option (List Retire × List Nat) :=
  (retireTraceAt s prog n stale).map (fun (rs, mem) => (rs.map Prod.snd, mem))

/-- The model's own retirement sequence over the same image: one entry per instruction, holding
the program counter *before* the step and the registers after it. -/
private def modelTrace (prog : List (BitVec 32)) (n : Nat) : List Retire :=
  go RiscvModel.init n
where
  go (m : RiscvModel) : Nat → List Retire
    | 0 => []
    | k + 1 =>
        let before := m.pc
        let m' := m.step (RiscvModel.fetch prog m.pc)
        { pc := before.toNat, regs := m'.regs.map (·.toNat) } :: go m' k

/-- The model's memory after `n` instructions. -/
private def modelMem (prog : List (BitVec 32)) (n : Nat) : List Nat :=
  go RiscvModel.init n |>.mem.map (·.toNat)
where
  go (m : RiscvModel) : Nat → RiscvModel
    | 0 => m
    | k + 1 => go (m.step (RiscvModel.fetch prog m.pc)) k

/-- Where a retirement sequence first disagrees with the model, named by retirement and field. -/
private def firstDiff (got want : List Retire) : Option String :=
  let rec go : Nat → List Retire → List Retire → Option String
    | _, [], [] => none
    | i, g :: gs, w :: ws =>
        if g.pc != w.pc then some s!"retire {i} pc {g.pc} against {w.pc}"
        else if g.regs != w.regs then
          let bad := (List.range 32).filter (fun k => g.regs.getD k 0 != w.regs.getD k 0)
          let k := bad.head?.getD 0
          some s!"retire {i} x{k} {g.regs.getD k 0} against {w.regs.getD k 0}"
        else go (i + 1) gs ws
    | i, [], _ => some s!"only {i} retirements"
    | i, _, [] => some s!"more than {i} retirements"
  go 0 got want

/-- Run one program and say what happened, in a line naming itself. -/
def checkOne (s : Sim) (name : String) (prog : List (BitVec 32)) (instrs ticks : Nat)
    (stale : Nat := 0) : String :=
  match retireTrace s prog ticks stale with
  | none => s!"{name}: simulation failed"
  | some (got, mem) =>
      -- A retirement past the end of the program is the all-zero word executing as a no-op that
      -- advances, which both machines agree on; the comparison is over the program's own
      -- instructions and the model is stepped exactly that many times.
      match firstDiff (got.take instrs) (modelTrace prog instrs) with
      | some d => s!"{name}: {d}"
      | none =>
          if got.length < instrs then s!"{name}: only {got.length} retirements"
          else if mem != modelMem prog instrs then s!"{name}: memory differs"
          else s!"{name}: ok"

/-- Does this design retire exactly what the model says, over this program?

The boolean form of `checkOne`, for callers running a *family* of programs rather than a named
handful: `CircuitHdlTest/Riscv/MemoryOrder.lean` checks hundreds and wants to count failures
rather than read seven lines. -/
def agreesWithModel (s : Sim) (prog : List (BitVec 32)) (instrs ticks : Nat)
    (stale : Nat := 0) : Bool :=
  checkOne s "x" prog instrs ticks stale == "x: ok"

/-! ### Which programs this core runs, and which it cannot

`CircuitHdlTest/Riscv/Programs.lean` exists so both cores are driven from one instruction
stream. That only works if the lists cannot drift apart, and they did: the shared module grew
two compare-and-swap programs and this one kept its seven, so the five-stage core's failure to
implement `amocas.d` went unnoticed. Measured after the fact -- `checkOne riscvPipelined "cas"
pCas 10 28` reports `retire 8 x5 90 against 123`, the model swapping where the core treats the
AMO opcode as unimplemented and advances.

So the list is **derived** now. A program is run if it has a budget and skipped if it is named
in `excluded` with a reason, and the guard below refuses anything that is neither. Adding a
program to the shared module without deciding which it is no longer compiles. -/

/-- What each program costs the five-stage core: instructions that must retire, and a tick
budget carrying the last of them out of WB. Four ticks beyond the last fetch to drain, plus one
per stall and two per taken branch. -/
private def budgets : List (String × Nat × Nat) :=
  [ ("arith", 22, 32), ("loop", 19, 44), ("jump", 5, 24),
    ("mem", 10, 24), ("branch", 13, 40),
    ("loaduse", 8, 24), ("fwdpri", 6, 20),
    ("cas", 10, 40), ("casalias", 10, 40),
    ("mempair", 7, 24), ("casslot", 15, 48) ]

/-- Programs this core cannot run, and why. **Empty, and kept rather than deleted**: the
guards below are what stop the shared list and this one drifting apart again, and an empty
exclusion is the honest way to say that nothing is currently skipped. A program added to
`CircuitHdlTest/Riscv/Programs.lean` must gain a budget or an entry here. -/
private def excluded : List (String × String) :=
  []

private def runs : List (String × List (BitVec 32) × Nat × Nat) :=
  programs.filterMap fun (name, prog, _) =>
    (budgets.find? (·.1 == name)).map fun (_, i, t) => (name, prog, i, t)

-- Every shared program is either run here or explicitly excluded, so a new one cannot be
-- silently dropped. Breaking this is what the two compare-and-swap programs did.
#guard programs.all fun (name, _, _) =>
  budgets.any (·.1 == name) || excluded.any (·.1 == name)
#guard runs.length + excluded.length = programs.length

private def report (s : Sim) : String :=
  String.intercalate "\n" (runs.map fun (name, prog, instrs, ticks) =>
    checkOne s name prog instrs ticks)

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
#eval IO.println (report riscvPipelined)

/-! ### The lowered netlist against the model

The same programs under `Veir.Netlist`. This is the layer that says anything about what
would be built: the result above is a result about an evaluator, and a lowering that emitted the
wrong operation would leave it green. The forwarding multiplexers are the new hardware here, and
they are the part a wrong lowering would most plausibly get right in the evaluator and wrong in
the netlist, since nothing else in the package selects between three sources by a two-bit value.
-/

private def pipeNet : Sim := lowered riscvPipelined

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
#eval IO.println (report pipeNet)

/-! ### The M extension, which runs from a list of its own

`pDiv` and `pDivCas` are deliberately absent from `programs`, because that list is run by all
three cores and **only this one implements the division instructions**. The single-cycle core
and the three-issue core would be handed a word neither decodes while `RiscvModel` now says
what it means, so both would disagree with the model about an instruction that is not a bug in
either. `CircuitHdlTest/Riscv/Programs.lean` says the same at the definitions.

What these two programs establish is the *integration*, and not the arithmetic:
`CircuitHdlTest/Riscv/Div.lean` sweeps 212 divisions against `Veir.Data.RISCV` for less than
the cost of one program here. What a program adds is the opcode reaching the right unit, the
stall holding the right stages, the answer reaching the register file through the forwarding
network, and the handshake surviving the two arrangements the divider's header calls out --
one division immediately after another, and a division in EX while an atomic holds MEM.

**The netlist runs `pDiv` and `pCzero`, and skips the other two.** `pDiv` is the one with
real quotients, so the 65-bit subtractor is exercised rather than short-circuited by the
zero-divisor multiplexer; `pCzero` reaches the comparison and multiplexer Zicond adds. What
`pDivCas` and `pUnimpl` add is a stall interaction and a decode, both the same in either
semantics and both far cheaper to check on the evaluator.

**The programs carry two divisions between them rather than five**, which `AGENTS.md` records
as a cost decision: a division is sixty-six ticks on each semantics, and the arithmetic is
covered 212 ways in `CircuitHdlTest/Riscv/Div.lean` for a fraction of one of them. -/

private def divRuns : List (String × List (BitVec 32) × Nat × Nat) :=
  [ ("div", pDiv, 6, 145), ("divcas", pDivCas, 7, 85), ("czero", pCzero, 8, 24),
    ("unimpl", pUnimpl, 6, 22) ]

private def divReport (s : Sim) (which : List (String × List (BitVec 32) × Nat × Nat)) :
    String :=
  String.intercalate "\n" (which.map fun (name, prog, instrs, ticks) =>
    checkOne s name prog instrs ticks)

/--
info: div: ok
divcas: ok
czero: ok
unimpl: ok
-/
#guard_msgs in
#eval IO.println (divReport riscvPipelined divRuns)

/--
info: div: ok
czero: ok
-/
#guard_msgs in
#eval IO.println (divReport pipeNet [divRuns[0]!, divRuns[2]!])

/-! ### What a division costs, which is sixty-six cycles

The figure the timing model has to reproduce. A division occupies EX for one cycle like any
instruction and sixty-five more while the divider iterates, so sixty-six separate consecutive
retirements -- read off the trace rather than asserted.

Two of the four gaps below are not sixty-six, and both are the point:

- `div` retires its fourth instruction at 72 and its fifth at 138, which is 66 -- a division
  immediately behind a division pays the full latency, because the unit is not pipelined and
  `req` never falls between the two. The instruction *after* a division retires one tick
  later, at 139, so a consumer of a quotient is served by ordinary forwarding and waits for
  nothing extra;
- `divcas` retires its atomic at 12 and its division at 77, which is **65**. The
  division entered EX on the tick the atomic entered MEM and the divider ran through the
  atomic's busy cycle, so one of the sixty-six is paid by both at once. `exBusy` bubbles
  EX/MEM, so the atomic leaves a tick later and the two never contend again -- which is why a
  one-cycle `done` pulse is a *clean* mutation of the divider rather than a broken one. The
  design's header says what `take` buys instead. -/

private def divTiming : String :=
  String.intercalate "\n" ((divRuns.take 2).map fun (name, prog, instrs, ticks) =>
    match retireTraceAt riscvPipelined prog ticks with
    | none => s!"{name}: failed"
    | some (got, _) =>
        let ts := (got.take instrs).map (·.1)
        s!"{name}: retires at {ts}")

/--
info: div: retires at [4, 5, 6, 72, 138, 139]
divcas: retires at [4, 5, 6, 7, 8, 12, 77]
-/
#guard_msgs in
#eval IO.println divTiming

/-! ### What the memory latency costs, which is nothing

Retirements and the ticks they took, per program. A correctness report says the machine is
right and says nothing about whether it is a pipeline; this is the line that would notice a
change making every instruction take five cycles.

**Moving both memories from answering immediately to answering a cycle later cost zero ticks on
every program**, and the figures below are identical either side of that change. That is the
pipeline doing its job rather than a measurement failure, and the two halves have different
explanations:

- the instruction side was already a cycle late. An asynchronous memory's word was latched into
  an IF/ID register and decoded the following cycle, so moving the register out of the core and
  into the memory changed where it sits and not when ID sees the word. The two are the same
  register;
- the data side genuinely moved, from MEM to WB, and no program notices because the load-use
  interlock already held a consumer back exactly that long. A latency the pipeline was already
  covering costs nothing to make real.

**The design is not indifferent to the protocol**, which was checked rather than assumed:
answering `instr` for the address being presented in the current tick rather than the previous
one falsifies every program at retire 0.
-/

private def timing : String :=
  String.intercalate "\n" (runs.map fun (name, prog, instrs, ticks) =>
    match retireTraceAt riscvPipelined prog ticks with
    | none => s!"{name}: failed"
    | some (got, _) =>
        -- The tick the program's last instruction retired on, read straight off the trace.
        -- Searching for it by re-running shorter traces costs a run per candidate tick and was
        -- most of this module's elaboration time before the tick was carried.
        let need := ((got.take instrs).getLast?.map (·.1 + 1)).getD 0
        s!"{name}: {instrs} instrs in {need} ticks (trace {got.length})")

/--
info: arith: 22 instrs in 26 ticks (trace 28)
loop: 19 instrs in 31 ticks (trace 32)
jump: 5 instrs in 13 ticks (trace 12)
mem: 10 instrs in 14 ticks (trace 20)
branch: 13 instrs in 23 ticks (trace 30)
loaduse: 8 instrs in 14 ticks (trace 18)
fwdpri: 6 instrs in 10 ticks (trace 16)
cas: 10 instrs in 20 ticks (trace 30)
casalias: 10 instrs in 21 ticks (trace 29)
mempair: 7 instrs in 11 ticks (trace 20)
casslot: 15 instrs in 20 ticks (trace 43)
-/
#guard_msgs in
#eval IO.println timing

/-! ### Negative controls

Each `PipeBug` setting instantiated into the *same* datapath, run over the same programs.
`pipeBent_ok_is_pipelined` in `CircuitHdlTest/Riscv/Hazard.lean` is what makes each of these a
one-site change against the design rather than a separate transcription of a core.

`CircuitHdlTest/Riscv/Hazard.lean` already shows every setting is wrong *as a policy*. This is
the other half and it is not the same question: a policy can be wrong in cases no program
reaches, and a program can be wrong for a reason the policy survey cannot see.

Three things the report below established, each by being run:

- **`fwdPriority` is caught by `fwdpri` and by nothing else**, and `noLoadUse` by `loaduse` and
  nothing else. Those are the two programs written for this design;  the five inherited from
  the single-cycle core leave both controls worthless. That is the third time in this pair of
  directories a control has been found vacuous by running it, and the first where the remedy
  was a program rather than a different mutation.
- **`flushOne` was CLEAN**, and the reason was a defect in the datapath rather than a gap in
  the programs: `fd_valid` was written from `taken` instead of from the hazard unit's
  `flushIF`, so that output had no reader and breaking it changed nothing. Wiring it made the
  mutation falsify `loop`, `jump` and `branch`. A mutation that cannot fail is the more
  valuable half of a mutation run, and this one earned its keep on the first attempt.
- **`noFwdEX` falsifies `loop` on the program counter**, at `retire 18 pc 12 against 24`, where
  every other data mutation shows up as a register. A branch whose operand is forwarded decides
  control flow, so a forwarding bug becomes a control-flow bug -- which is why the retirement
  comparison checks `pc` as well as the registers rather than trusting the instruction stream.
-/

private def bentReport : String :=
  String.intercalate "\n" (bugs.flatMap fun (name, b) =>
    let s : Sim := riscvPipelinedWith (riscvHazardBent b)
    let bad := runs.filterMap fun (pname, prog, instrs, ticks) =>
      let r := checkOne s pname prog instrs ticks
      if r == s!"{pname}: ok" then none else some s!"{name}/{r}"
    if bad.isEmpty then [s!"{name}: CLEAN -- no program sees it"] else bad)

/--
info: noFwdEX/arith: retire 3 x4 305418240 against 305418247
noFwdEX/loop: retire 18 pc 12 against 24
noFwdEX/mem: retire 3 x3 0 against 90
noFwdEX/loaduse: retire 3 x3 0 against 90
noFwdEX/fwdpri: retire 2 x2 5 against 7
noFwdEX/cas: retire 5 x3 0 against 90
noFwdEX/casalias: retire 3 x1 0 against 64
noFwdEX/casslot: retire 13 x3 0 against 90
noFwdMEM/arith: retire 4 x5 305418240 against 305418233
noFwdMEM/loop: retire 3 x1 0 against 1
noFwdMEM/mem: retire 3 x3 0 against 90
noFwdMEM/loaduse: retire 3 x3 0 against 90
noFwdMEM/fwdpri: retire 3 x3 5 against 7
noFwdMEM/cas: retire 5 x3 0 against 90
noFwdMEM/casalias: retire 6 x3 0 against 123
noFwdMEM/mempair: retire 5 x4 0 against 11
fwdPriority/fwdpri: retire 2 x2 5 against 7
noBypass/arith: retire 3 x4 7 against 305418247
noBypass/loop: retire 4 x2 1 against 2
noBypass/mem: retire 3 x3 0 against 90
noBypass/loaduse: retire 3 x3 0 against 90
noBypass/fwdpri: retire 4 x1 6 against 8
noBypass/cas: retire 8 x5 0 against 123
noBypass/mempair: retire 5 x4 0 against 11
noBypass/casslot: retire 13 x3 0 against 90
noLoadUse/loaduse: retire 4 x4 65 against 91
flushOne/loop: retire 6 pc 28 against 12
flushOne/jump: retire 2 pc 8 against 12
flushOne/branch: retire 5 pc 20 against 24
noCasWait/cas: retire 8 x5 90 against 123
noCasWait/casalias: retire 6 x3 64 against 123
-/
#guard_msgs in
#eval IO.println bentReport

end CircuitHdl
