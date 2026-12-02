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

/-- Fuel enough for a stream, which a constant per instruction is not.

Every penalty but one is a few cycles, so `8` an instruction and `40` to drain covered the
nine programs this model was first checked over. A division is **sixty-six**, and `pDiv` holds
two: the budget came to 88 against the 139 ticks the program takes, the model ran out, and the
comparison reported four retirements predicted against six measured. That reads as a model
that loses instructions and was a model that was never run to the end.

So the budget counts divisions. A fuel figure derived from the stream cannot go quietly wrong
the way a constant can when an instruction class with a new order of cost arrives. -/
private def fuelFor (strm : List TimedInstr) : Nat :=
  strm.length * 8 + 40 + 70 * strm.countP (·.isDiv)

/-- The tick each instruction retires on, predicted without running anything. -/
private def predicted (prog : List (BitVec 32)) (instrs : Nat) : List Nat :=
  let strm := stream prog instrs
  ((PipeTiming.run strm (fuelFor strm)).map Prod.snd).take instrs

/-! ### Conformance -/

private def cmp (name : String) (prog : List (BitVec 32)) (instrs ticks : Nat) : String :=
  let m := measured prog instrs ticks
  let p := predicted prog instrs
  if m == p then s!"{name}: ok ({instrs} instrs, last retires at {m.getLast?.getD 0})"
  else s!"{name}: measured {m} predicted {p}"

/-! ### Which programs the model is checked over

**Derived from the shared list rather than transcribed.** A hand-written copy of it here fell
two programs behind without anything noticing -- `pMemPair` and `pCasSlot` joined
`CircuitHdlTest/Riscv/Programs.lean` and this file went on checking nine -- which is the drift
`CircuitHdlTest/Riscv/Pipelined.lean` already guards against and the reason it does. The
guards below are that guard, copied: a shared program must have a budget or an entry in
`excluded`, and one that has neither fails to compile.

`divRuns` is the other half of the same oversight. The five-stage core runs four programs the
other two cores cannot, and a division is the one instruction whose cost this model could get
wrong by sixty-five cycles, so leaving them out left the model unchecked exactly where it was
most likely to be wrong. -/

private def budgets : List (String × Nat × Nat) :=
  [ ("arith", 22, 32), ("loop", 19, 44), ("jump", 5, 24),
    ("mem", 10, 24), ("branch", 13, 40),
    ("loaduse", 8, 24), ("fwdpri", 6, 20),
    ("cas", 10, 40), ("casalias", 10, 40),
    ("mempair", 7, 24), ("casslot", 15, 48) ]

/-- Programs the five-stage core runs and the shared list deliberately excludes, because the
other two cores implement neither extension. -/
private def divRuns : List (String × List (BitVec 32) × Nat × Nat) :=
  [ ("div", pDiv, 6, 145), ("divcas", pDivCas, 7, 85), ("czero", pCzero, 8, 24),
    ("unimpl", pUnimpl, 6, 22) ]

/-- Programs this model cannot predict, and why. Empty, and kept rather than deleted: an empty
exclusion is the honest way to say that nothing is currently skipped. -/
private def excluded : List (String × String) := []

private def runs : List (String × List (BitVec 32) × Nat × Nat) :=
  (programs.filterMap fun (name, prog, _) =>
    (budgets.find? (fun b => b.1 == name)).map fun (_, i, t) => (name, prog, i, t)) ++ divRuns

#guard programs.all fun (name, _, _) =>
  budgets.any (fun b => b.1 == name) || excluded.any (fun e => e.1 == name)
#guard runs.length = programs.length - excluded.length + divRuns.length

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
mempair: ok (7 instrs, last retires at 10)
casslot: ok (15 instrs, last retires at 19)
div: ok (6 instrs, last retires at 139)
divcas: ok (7 instrs, last retires at 77)
czero: ok (8 instrs, last retires at 11)
unimpl: ok (6 instrs, last retires at 9)
-/
#guard_msgs in
#eval IO.println conformance

/-! ### What the hazard-free baseline reaches

`PipeTiming.run_tame` is a theorem rather than a check, and a theorem is worth what its
hypotheses admit. Both of them are decidable on a stream, so what they admit is a measurement
and is taken here rather than argued.

The two are of different kinds and the report is what shows each doing work. `tame` is a
property of one instruction -- excluding a redirect, an atomic and a division -- while
`noUseAfterLoad` is a condition on *adjacent* pairs, since the interlock compares EX against
ID and is therefore inexpressible by any predicate over single entries. `loaduse` is the
program separating the two: every instruction of that program is tame, the pair condition
fails, and the baseline fails with the condition.

**Six of the fifteen programs satisfy both, and the baseline holds for exactly those six.** The
converse is not a theorem -- `run_tame` says the hypotheses are sufficient and claims nothing
about their necessity -- so the agreement of the three columns on every row is a measurement
about this program set, and the last line is where it would stop agreeing.

`mem` and `mempair` are the two rows the pairwise form gained. Both carry loads, and a `tame`
excluding loads outright -- the predicate before this split -- admitted four programs rather
than six. Admitting a load while still excluding `loaduse` is the whole of what the second
predicate does.

**Two controls, and they fail in different places.** Restoring `!i.isLoad` to `tame` leaves
the theorem true and reddens three of these rows, with the summary line going false: the
report is what notices a hypothesis that is merely too *strong*. Making `pairOk` vacuous makes
the theorem **false**, and `CircuitHdl/Examples/Riscv/PipeTiming.lean` fails to build at
`loadUse_of_pairs` -- a hypothesis that is too weak is caught by the proof and never reaches
this report at all. Both were run. -/

/-- One program's row: what the two hypotheses say, what the conclusion does, and whether the
two agree. `decided` is the measurement the theorem does not make. -/
private structure BaselineRow where
  line : String
  decided : Bool
  hit : Bool

private def baselineRow (name : String) (prog : List (BitVec 32)) (instrs : Nat) : BaselineRow :=
  let strm := stream prog instrs
  let t := strm.all PipeTiming.tame
  let u := PipeTiming.noUseAfterLoad (strm.map some)
  let hit := PipeTiming.run strm (fuelFor strm)
               == PipeTiming.ticksOf (PipeTiming.drainOrder {} strm.zipIdx) 0
  { line := s!"{name}: tame={t} noUseAfterLoad={u} baseline={hit}"
    decided := (t && u) == hit
    hit := hit }

private def baselineReach : String :=
  let rows := runs.map fun (n, p, i, _) => baselineRow n p i
  String.intercalate "\n" (rows.map (·.line)) ++
    s!"\nhypotheses decide the baseline on every row: {rows.all (·.decided)}" ++
    s!"\nprograms reaching it: {rows.countP (·.hit)}"

/--
info: arith: tame=true noUseAfterLoad=true baseline=true
loop: tame=false noUseAfterLoad=true baseline=false
jump: tame=false noUseAfterLoad=true baseline=false
mem: tame=true noUseAfterLoad=true baseline=true
branch: tame=false noUseAfterLoad=true baseline=false
loaduse: tame=true noUseAfterLoad=false baseline=false
fwdpri: tame=true noUseAfterLoad=true baseline=true
cas: tame=false noUseAfterLoad=true baseline=false
casalias: tame=false noUseAfterLoad=true baseline=false
mempair: tame=true noUseAfterLoad=true baseline=true
casslot: tame=false noUseAfterLoad=true baseline=false
div: tame=false noUseAfterLoad=true baseline=false
divcas: tame=false noUseAfterLoad=true baseline=false
czero: tame=true noUseAfterLoad=true baseline=true
unimpl: tame=true noUseAfterLoad=true baseline=true
hypotheses decide the baseline on every row: true
programs reaching it: 6
-/
#guard_msgs in
#eval IO.println baselineReach

/-! ### What the floor is a statement about

`PipeTiming.run_lower` says every retirement of every stream lands at least four ticks past
the instruction's own index, so the hazard-free baseline is the model's floor rather than one
of its cases. A bound nothing attains would read as more than it says; `run_tame_tight`
settles attainment symbolically for a hazard-free stream, and the line below measures it over
the programs.

**Every one of the fifteen attains the floor**, not only the six that are hazard-free. The
first instruction of a program is fetched on cycle 0 and has nothing in front of it to wait
for, so its retirement is at `0 + 4` whatever the rest of the program does. The lower bound is
therefore a statement about the *fill*, and this line is what says so -- it would move if a
word took two cycles to reach IF/ID, or if a program acquired a stall ahead of its first
retirement. -/

/-- The least `t - k` over a run: how close to the floor the fastest retirement comes. -/
private def leastSlack (strm : List TimedInstr) : Nat :=
  ((PipeTiming.run strm (fuelFor strm)).map fun x => x.2 - x.1).foldl Nat.min 999

/-- A division in the very first slot, which is the one way an instruction can be held back
before anything has retired: the divider claims EX on the cycle the instruction enters it,
sixty-six cycles before the first retirement. -/
private def pLeadingDiv : List (BitVec 32) := [divuR 4 1 2, addi 5 0 1]

private def slackReport : String :=
  let rows := runs.map fun (n, p, i, _) => (n, leastSlack (stream p i))
  let least := (rows.map Prod.snd).foldl Nat.min 999
  s!"least slack over every retirement: {least}\n" ++
    s!"programs attaining it: {(rows.filter (·.2 == least)).length} of {rows.length}\n" ++
    s!"a stream led by a division: {leastSlack (stream pLeadingDiv 2)}"

/--
info: least slack over every retirement: 4
programs attaining it: 15 of 15
a stream led by a division: 69
-/
#guard_msgs in
#eval IO.println slackReport

/-! ### Trust

Four results about the model, none of which executes a design, so each should rest on the
kernel alone. `AGENTS.md` asks for that to be checked rather than stated, and the check is
cheap: a tactic reaching for `Decidable` instances or a `native_decide` creeping in would
show up here and nowhere else. -/

/-- info: 'CircuitHdl.PipeTiming.run_tame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms PipeTiming.run_tame

/-- info: 'CircuitHdl.PipeTiming.run_tame_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms PipeTiming.run_tame_tight

/-- info: 'CircuitHdl.PipeTiming.run_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms PipeTiming.run_lower

/-- info: 'CircuitHdl.PipeTiming.run_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms PipeTiming.run_stable

/-! ### Controls

A timing model wrong in the same direction as the design is indistinguishable from a correct
one, so the conformance above is worth exactly as much as its ability to fail. Each setting
below is one rule of the model changed, with the rest of `PipeTiming` reused: `bentStep` calls
the unbent `loadUse`, `casWait`, `memBusy` and `taken` except where the knob says otherwise,
which is the arrangement `riscvHazardBent` uses for the hazard policy.

Three of the first five were real bugs in this model before they were controls. Three results
are worth the space:

- **`dropOnBusy` is caught by `casalias` and `casslot` and by nothing else.** In `cas` the
  MEM/WB slot happens to be empty on the cycle the MEM stage is busy, so losing it loses
  nothing; only a program with an atomic close behind another instruction notices. The bug it
  stands for cost a retirement per atomic and was invisible in the cycle *total*, because a
  program still finishes when it finishes -- which is the argument for comparing vectors.
- **`cheapBranch` falsifies every program with a taken branch and no others**, which is what
  says the two-cycle penalty is being measured rather than absorbed into the fill constant.
- **Three of the four programs added to this file strengthened a control that already
  existed.** `casslot` joined `dropOnBusy` and `fastAtomic`, and `divcas` joined those and
  `noCasWait`. None of them was written for this model -- `pCasSlot` exists to put an atomic
  in a non-zero issue slot of the three-issue core -- which is the argument for deriving the
  program list rather than choosing it: a program written for one question covers another
  nobody was asking.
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
  /-- A division occupies EX for one cycle rather than sixty-six. -/
  | fastDivide
  deriving DecidableEq, Repr

open PipeTiming in
/-- One cycle, with one rule bent. -/
private def bentStep (bug : TimingBug) (st : PipeTiming) (next : Option (Nat × TimedInstr)) :
    Option (Nat × TimedInstr) × PipeTiming × Bool :=
  let retiring := st.mw
  let busy := if bug == .fastAtomic then false else st.memBusy
  let lu := if bug == .noLoadUse then false else st.loadUse
  let cw := if bug == .noCasWait then false else st.casWait
  let divLeft := st.divLeft - 1
  if busy then
    ((if bug == .dropOnBusy then none else retiring),
     { st with mw := none, casPhase := true, divLeft := divLeft }, false)
  else if st.exBusy then
    (retiring, { st with em := none, mw := st.em, casPhase := false, divLeft := divLeft }, false)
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
     { fd := fetched, de := st.fd, em := st.de, mw := st.em, casPhase := false,
       divLeft := if ((st.fd.map Prod.snd).elim false (·.isDiv)) then
                    (if bug == .fastDivide then 0 else 65) else 0 },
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
    ("fastAtomic", .fastAtomic), ("dropOnBusy", .dropOnBusy),
    ("fastDivide", .fastDivide) ]

/-- Each program measured once, because measuring is the expensive half.

The design side costs three settles a tick over a hundred statements and the model side costs
a few list operations, so running `measured` inside the per-mutation loop would drive the
design fifty-four times to answer a question nine runs settle. -/
private def oracle : List (String × List TimedInstr × Nat × List Nat) :=
  runs.map fun (n, p, i, t) => (n, stream p i, i, measured p i t)

/-- The transcription guard: `.ok` must reproduce the model it was copied from.

`bentStep` is a copy of `PipeTiming.step` with knobs in it, so a case added to one and not the
other leaves every mutation falsifying whichever programs reach that case -- which looks like
a set of unusually effective controls rather than like a broken copy. That is what happened
when the divider arrived: `bentStep` kept four cases where `step` had five, and `div` and
`divcas` appeared under *every* mutation, `cheapBranch` included, on programs holding no
branch. The guard is one line and would have said so immediately. -/
private def bentOk : String :=
  let bad := oracle.filterMap fun (n, strm, i, _) =>
    let q := ((bentRun .ok strm (fuelFor strm)).map Prod.snd).take i
    let r := ((PipeTiming.run strm (fuelFor strm)).map Prod.snd).take i
    if r == q then none else some n
  if bad.isEmpty then "ok-is-model: ok" else "ok-is-model: " ++ String.intercalate " " bad

/-- Which programs each bent model stops predicting correctly. -/
private def bentReport : String :=
  String.intercalate "\n" (timingBugs.map fun (name, b) =>
    let bad := oracle.filterMap fun (n, strm, i, m) =>
      let q := ((bentRun b strm (fuelFor strm)).map Prod.snd).take i
      if m == q then none else some n
    if bad.isEmpty then s!"{name}: CLEAN -- no program sees it"
    else s!"{name}: " ++ String.intercalate " " bad)

/--
info: ok-is-model: ok
noLoadUse: loaduse
cheapBranch: loop jump branch
noCasWait: cas casalias divcas
fastAtomic: cas casalias casslot divcas
dropOnBusy: casalias casslot
fastDivide: div divcas
-/
#guard_msgs in
#eval IO.println (bentOk ++ "\n" ++ bentReport)

end CircuitHdl
