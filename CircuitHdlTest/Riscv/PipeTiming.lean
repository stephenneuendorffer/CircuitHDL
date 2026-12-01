-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.Riscv.Pipelined

/-!
The timing model against the design it models.

`CircuitHdl/Examples/Riscv/PipeTiming.lean` predicts what a program costs on `riscvPipelined`
by running the pipeline's control with the datapath deleted. Nothing derives it from the
design; the two are written to agree, so this file is what notices when they stop.

### Vectors, not totals

The comparison is the **retirement tick of every instruction**, against what `retireTraceAt`
measured. Comparing cycle counts would be cheaper and much weaker: an error giving one
instruction a cycle too many and the next a cycle too few cancels in a sum, and two of the
three bugs found while writing the model were of exactly that kind -- one lost an entire
retirement per atomic, which a total hides completely because the program still finishes when
it finishes.

### What the model gets told

The dynamic instruction stream, with each branch's outcome. Branch outcomes depend on data, and
a model with no datapath cannot compute them, so `stream` below iterates `RiscvModel` to get
them -- which costs no settles and is what a trace-driven timing model does everywhere else.
-/

namespace CircuitHdl

open RiscvPrograms

/-! ### Driving both sides -/

/-- The dynamic instruction stream: each executed instruction, with whether its branch was
taken. `taken` is `pc` not advancing by four, which covers jumps and branches alike. -/
def stream (prog : List (BitVec 32)) (n : Nat) : List TimedInstr :=
  go RiscvModel.init n
where
  go (m : RiscvModel) : Nat → List TimedInstr
    | 0 => []
    | k + 1 =>
        let w := RiscvModel.fetch prog m.pc
        let m' := m.step w
        TimedInstr.of w (m'.pc != m.pc + 4) :: go m' k

/-- The tick each instruction retired on, measured by running the design. -/
private def measured (prog : List (BitVec 32)) (instrs ticks : Nat) : List Nat :=
  (((retireTraceAt riscvPipelined prog ticks).map (fun (rs, _) => rs.map Prod.fst)).getD
    []).take instrs

/-- The tick each instruction retires on, predicted without running anything.

The fuel is generous: the model needs one cycle an instruction plus the penalties, and
exhausting it would mean the state machine had a cycle rather than that the program was long. -/
private def predicted (prog : List (BitVec 32)) (instrs : Nat) : List Nat :=
  ((PipeTiming.run (stream prog instrs) (instrs * 8 + 40)).map Prod.snd).take instrs

/-! ### Conformance -/

private def cmp (name : String) (prog : List (BitVec 32)) (instrs ticks : Nat) : String :=
  let m := measured prog instrs ticks
  let p := predicted prog instrs
  if m == p then s!"{name}: ok ({instrs} instrs, last retires at {m.getLast?.getD 0})"
  else s!"{name}: measured {m} predicted {p}"

private def runs : List (String × List (BitVec 32) × Nat × Nat) :=
  [ ("arith", pArith, 22, 32), ("loop", pLoop, 19, 44), ("jump", pJump, 5, 24),
    ("mem", pMem, 10, 24), ("branch", pBranch, 13, 40),
    ("loaduse", pLoadUse, 8, 24), ("fwdpri", pFwdPriority, 6, 20),
    ("cas", pCas, 10, 40), ("casalias", pCasAlias, 10, 40) ]

private def conformance : String :=
  String.intercalate "\n" (runs.map fun (n, p, i, t) => cmp n p i t)

/--
info: arith: ok (22 instrs, last retires at 25)
loop: ok (19 instrs, last retires at 30)
jump: ok (5 instrs, last retires at 12)
mem: ok (10 instrs, last retires at 13)
branch: ok (13 instrs, last retires at 22)
loaduse: ok (8 instrs, last retires at 13)
fwdpri: ok (6 instrs, last retires at 9)
cas: ok (10 instrs, last retires at 19)
casalias: ok (10 instrs, last retires at 20)
-/
#guard_msgs in
#eval IO.println conformance

/-! ### Controls

A timing model wrong in the same direction as the design is indistinguishable from a correct
one, so the conformance above is worth exactly as much as its ability to fail. Each setting
below is one rule of the model changed, with the rest of `PipeTiming` reused: `bentStep` calls
the unbent `loadUse`, `casWait`, `memBusy` and `taken` except where the knob says otherwise,
which is the arrangement `riscvHazardBent` uses for the hazard policy.

Three of the five were real bugs in this model before they were controls. Two are worth the
space:

- **`dropOnBusy` is caught by `casalias` and by nothing else.** In `cas` the MEM/WB slot
  happens to be empty on the cycle the MEM stage is busy, so losing it loses nothing; only a
  program with an atomic close behind another instruction notices. The bug it stands for cost
  a retirement per atomic and was invisible in the cycle *total*, because a program still
  finishes when it finishes -- which is the argument for comparing vectors.
- **`cheapBranch` falsifies every program with a taken branch and no others**, which is what
  says the two-cycle penalty is being measured rather than absorbed into the fill constant.
-/

inductive TimingBug where
  /-- Nothing. -/
  | ok
  /-- No load-use penalty, so a dependent load and use issue back to back. -/
  | noLoadUse
  /-- A taken branch costs one cycle rather than two. -/
  | cheapBranch
  /-- The comparand interlock ignored, so an atomic never waits for its `rd`. -/
  | noCasWait
  /-- An atomic occupies MEM for one cycle rather than two. -/
  | fastAtomic
  /-- The instruction in MEM/WB does not retire on a cycle the MEM stage is busy -- the bug
  that lost one retirement per atomic and was invisible to a comparison of cycle totals. -/
  | dropOnBusy
  deriving DecidableEq, Repr

open PipeTiming in
/-- One cycle, with one rule bent. -/
private def bentStep (bug : TimingBug) (st : PipeTiming) (next : Option (Nat × TimedInstr)) :
    Option (Nat × TimedInstr) × PipeTiming × Bool :=
  let retiring := st.mw
  let busy := if bug == .fastAtomic then false else st.memBusy
  let lu := if bug == .noLoadUse then false else st.loadUse
  let cw := if bug == .noCasWait then false else st.casWait
  if busy then
    ((if bug == .dropOnBusy then none else retiring),
     { st with mw := none, casPhase := true }, false)
  else if lu || cw then
    (retiring, { st with de := none, em := st.de, mw := st.em, casPhase := false }, false)
  else
    let blockFd := (st.fd.map Prod.snd).elim false (·.taken)
    let blockDe := (st.de.map Prod.snd).elim false (·.taken)
    -- `cheapBranch` stops blocking fetch behind the branch once it reaches EX, which is one
    -- bubble rather than two.
    let blocked := blockFd || (if bug == .cheapBranch then false else blockDe)
    let fetched := if blocked then none else next
    (retiring,
     { fd := fetched, de := st.fd, em := st.de, mw := st.em, casPhase := false },
     fetched.isSome)

private def bentRun (bug : TimingBug) (strm : List TimedInstr) (fuel : Nat) : List (Nat × Nat) :=
  go {} strm.zipIdx 0 fuel
where
  go (st : PipeTiming) (rest : List (TimedInstr × Nat)) (tick : Nat) : Nat → List (Nat × Nat)
    | 0 => []
    | f + 1 =>
      let next := rest.head?.map fun (i, k) => (k, i)
      let (retiring, st', consumed) := bentStep bug st next
      let rest' := if consumed && !rest.isEmpty then rest.tail else rest
      let here := match retiring with | some (k, _) => [(k, tick)] | none => []
      if rest.isEmpty && st'.fd.isNone && st'.de.isNone && st'.em.isNone && st'.mw.isNone then
        here
      else here ++ go st' rest' (tick + 1) f

private def timingBugs : List (String × TimingBug) :=
  [ ("noLoadUse", .noLoadUse), ("cheapBranch", .cheapBranch), ("noCasWait", .noCasWait),
    ("fastAtomic", .fastAtomic), ("dropOnBusy", .dropOnBusy) ]

/-- Each program measured once, because measuring is the expensive half.

The design side costs three settles a tick over a hundred statements and the model side costs
a few list operations, so running `measured` inside the per-mutation loop would drive the
design fifty-four times to answer a question nine runs settle. -/
private def oracle : List (String × List TimedInstr × Nat × List Nat) :=
  runs.map fun (n, p, i, t) => (n, stream p i, i, measured p i t)

/-- Which programs each bent model stops predicting correctly. -/
private def bentReport : String :=
  String.intercalate "\n" (timingBugs.map fun (name, b) =>
    let bad := oracle.filterMap fun (n, strm, i, m) =>
      let q := ((bentRun b strm (i * 8 + 40)).map Prod.snd).take i
      if m == q then none else some n
    if bad.isEmpty then s!"{name}: CLEAN -- no program sees it"
    else s!"{name}: " ++ String.intercalate " " bad)

/--
info: noLoadUse: loaduse
cheapBranch: loop jump branch
noCasWait: cas casalias
fastAtomic: cas casalias
dropOnBusy: casalias
-/
#guard_msgs in
#eval IO.println bentReport

end CircuitHdl
