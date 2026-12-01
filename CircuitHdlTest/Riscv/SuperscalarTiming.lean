-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.Riscv.SuperscalarDrive
import CircuitHdlTest.Riscv.PipeTiming

/-!
The three-issue timing model against the design it models.

`CircuitHdl/Examples/Riscv/SuperscalarTiming.lean` predicts what a program costs on
`riscvSuperscalar` by running the control with the datapath deleted. Nothing derives it from
the design; the two are written to agree, so this file is what notices when they stop.

The comparison is the **retirement tick of every instruction**, for the reason
`CircuitHdlTest/Riscv/PipeTiming.lean` gives at more length: an error giving one instruction a
cycle too many and the next a cycle too few cancels in a total. Here the point is sharper,
because a wide machine has a second way to be wrong that a total hides -- predicting the right
number of cycles with the wrong *grouping* is a model that has the fetch buffer wrong and the
arithmetic right.

`stream` comes from `CircuitHdlTest/Riscv/PipeTiming.lean` rather than being written again.
Both models want the dynamic instruction stream with each branch's outcome, and two copies of
four lines iterating `RiscvModel` would be two things to keep in step.

The measured side runs `Module.fastSim`. `CircuitHdlTest/Riscv/Superscalar.lean` pins that the
compiled path and the specification retire identically over these eleven programs, which is
what licenses the substitution here.
-/

namespace CircuitHdl

open RiscvPrograms

/-! ### Driving both sides -/

/-- The tick each instruction retires on, predicted without running anything. -/
def predictedWide (prog : List (BitVec 32)) (instrs : Nat) : List Nat :=
  ((SuperscalarTiming.run (stream prog instrs) (instrs * 8 + 40)).map Prod.snd).take instrs

/-- A break followed by more independent work than three slots hold.

Every program in the shared list leaves the three-slot cap slack: windows of up to six do
occur, but the issue rules always cut the leading run to three or fewer before the cap does,
so a model omitting the cap predicts the same ticks. Measured across the eleven, the largest
run is 3 and the largest window 6.

Here the two stores break the group after one slot, leaving two words buffered, and the seven
independent `addi`s behind them refill the window to five with nothing to stop a longer run.
**Every immediate is zero**, which is load-bearing rather than tidy: `rs2` is the raw field
whatever the opcode, both in `TimedInstr.of` and in the design, so `addi x4, x0, 3` reads a
false dependency on whichever slot writes `x3`. The first draft of this program used counting
immediates and broke its own groups.
The design issues three; a model without the cap issues five. The program exists for the
`wideWindow` control and is local to this file, since a program written to constrain a timing
model has no business in the list both cores are compared against. -/
def pWideWindow : List (BitVec 32) :=
  [ addi 1 0 0x40, addi 2 0 0, addi 3 0 0,
    sd 1 2 0, sd 1 3 8, addi 4 0 0,
    addi 5 0 0, addi 6 0 0, addi 7 0 0,
    addi 8 0 0, addi 9 0 0, addi 10 0 0 ]

/-- The shared programs, and the one written for the cap. -/
def timingRuns : List (String × List (BitVec 32) × Nat × Nat) :=
  runs ++ [("widewin", pWideWindow, 12, 30)]

/-! ### The abstraction, and a sharper conformance

Comparing retirement ticks compares one number an instruction. It is the number a reader
wants, and it is weak in a specific way: a model whose buffer is wrong and whose issue rules
are wrong in the opposite direction predicts the right ticks. What rules that out is comparing
the *state*, every tick, through an abstraction function from the design's registers to the
model's.

The design makes that cheap, and by accident rather than design: every stage already carries
the program counter of each slot -- `fb_pc`, `de_pc`, `em_pc`, `mw_pc` -- because the
retirement comparison needs `mw_pc` and the datapath needs the rest for `auipc` and for branch
targets. So the abstraction is a read of registers the design has anyway, with no debug port.

**The buffer is compared by occupancy, and the first version compared contents.** Expanding
`fb_pc` and `fb_n` into consecutive addresses and matching them against the model's buffer
agreed on every tick of every program **without a taken branch** -- `arith`, `mem`, `loaduse`,
`fwdpri`, `cas`, `casalias`, `mempair`, `casslot`, `widewin` -- and disagreed on all three
with one. It has to. The design fetches down the fall-through path and discards what the
branch invalidates; the dynamic stream has no wrong-path instructions to discard, so after a
redirect the two buffers hold different words by construction. `pJump` shows it at its
cleanest: at tick 2 the design holds the words at 4 and 8, which the `jal` at 0 is about to
kill, where the model holds the instructions at 8 and 12 that actually execute.

What survives is `fb_n`, and it is the half the timing depends on: `avail`, `keep` and `req`
are computed from the count alone, so every issue decision the buffer influences, it
influences through its occupancy. The contents are what the model cannot represent and does
not need to.

**The stream is extended past the program.** The design fetches beyond the last instruction and
issues the zero words as no-ops that advance, and `RiscvModel` does the same, so continuing the
stream rather than truncating it lets every tick be compared instead of only the ticks before
the pipeline drains. -/

/-- The control state of the three-issue core as both sides can report it: the program counter
of every word in flight, and the two bits that are not a stage. -/
structure WideState where
  /-- How many words the buffer holds, not which: see above. -/
  fbN : Nat
  pend : Bool
  de : List Nat
  em : List Nat
  mw : List Nat
  casPhase : Bool
  deriving DecidableEq, Repr

/-- The tick each instruction retired on, read off a state trace rather than measured by a
second pass over the design.

`mw` is the group retiring on that tick, so flattening the field across ticks gives the
retirements in program order and the index of each is the instruction it belongs to. One pass
over the design therefore answers both comparisons, which halves what this module costs: the
design is the expensive side by two orders of magnitude. -/
def ticksFromStates (ds : List WideState) : List Nat :=
  ds.zipIdx.flatMap fun (d, i) => List.replicate d.mw.length i

/-- The abstraction function: the design's registers, read through `Query`. A slot counts when
its valid bit is set, and the valid bits of a group are a prefix, since `riscvIssue` issues a
leading run. -/
def abstractDesign (q : Query) : Option WideState := do
  let fbN ← q.valueOf? `fb_n
  let pend ← q.valueOf? `fb_pend
  let cp ← q.valueOf? `casPhase
  let stage := fun (vs ps : List Nat) =>
    (List.range 3).filterMap fun k => if vs.getD k 0 == 1 then some (ps.getD k 0) else none
  let dv ← q.memOf? `de_valid; let dp ← q.memOf? `de_pc
  let ev ← q.memOf? `em_valid; let ep ← q.memOf? `em_pc
  let mv ← q.memOf? `mw_valid; let mp ← q.memOf? `mw_pc
  return { fbN := fbN,
           pend := pend == 1, de := stage dv dp, em := stage ev ep, mw := stage mv mp,
           casPhase := cp == 1 }

/-- The same state read off the model, with each entry's stream index resolved to the program
counter the design would hold for it. -/
def abstractModel (pcs : List Nat) (st : SuperscalarTiming) : WideState :=
  let stage := fun (xs : List (Nat × TimedInstr)) => xs.map fun (i, _) => pcs.getD i 0
  { fbN := st.fb.length, pend := st.pend, de := stage st.de, em := stage st.em,
    mw := stage st.mw, casPhase := st.casPhase }

/-- The dynamic stream's program counters, one per entry, which is what the abstraction needs
to name a model entry the way the design does. -/
def streamPcs (prog : List (BitVec 32)) (n : Nat) : List Nat :=
  go RiscvModel.init n
where
  go (m : RiscvModel) : Nat → List Nat
    | 0 => []
    | k + 1 => m.pc.toNat :: go (m.step (RiscvModel.fetch prog m.pc)) k

/-- The design's control state at each of `ticks` ticks, read through the abstraction.

Collected once per program and shared by the conformance check and every control, because
driving the design is the expensive half and the states it visits do not depend on which model
is being compared against them.

`s` is a parameter rather than `riscvSuperscalar.fastSim` written inline, because `Sim.Rep` is
a field and reducing it to state the type of `go`'s accumulator exhausts the heartbeat budget.
`groupTraceAt` takes a `Sim` for the same reason. -/
def designStates (s : Sim) (prog : List (BitVec 32)) (ticks : Nat) : Option (List WideState) :=
  go s.init (List.replicate 64 0) 0 0 ticks
where
  go (σ : s.Rep) (mem : List (BitVec 64)) (prevI prevD : Nat) : Nat → Option (List WideState)
    | 0 => some []
    | k + 1 => do
      let word := fun (o : Nat) =>
        Value.ofNat 32 (RiscvModel.fetch prog (BitVec.ofNat 64 (prevI + o))).toNat
      let drive : State :=
        [ (`instr, Cell.mem [word 0, word 4, word 8]),
          (`drdata, Cell.sig (Value.ofNat 64 (mem.getD prevD 0).toNat)),
          (`rst, Cell.sig (Value.ofNat 1 0)) ]
      let σs := s.settle σ drive
      guard (s.ok σs)
      let q := s.query σs
      let here ← abstractDesign q
      let iaddr ← q.valueOf? `iaddr
      let daddr ← q.valueOf? `daddr
      let dwrite ← q.valueOf? `dwrite
      let dwdata ← q.valueOf? `dwdata
      let idx := RiscvModel.wordAt (BitVec.ofNat 64 daddr)
      let mem' := if dwrite == 1 then mem.set idx (BitVec.ofNat 64 dwdata) else mem
      let rest ← go (s.stepClock `clk σs drive) mem' iaddr idx k
      return here :: rest

/-- The same, off a model. `stepf` is the cycle function, so a control supplies a bent one and
everything else here is shared. -/
def modelStates (stepf : SuperscalarTiming → List (Nat × TimedInstr) →
      List (Nat × TimedInstr) × SuperscalarTiming × List (Nat × TimedInstr))
    (pcs : List Nat) (strm : List (Nat × TimedInstr)) : Nat → List WideState :=
  go {} strm
where
  go (st : SuperscalarTiming) (strm : List (Nat × TimedInstr)) : Nat → List WideState
    | 0 => []
    | k + 1 =>
      let (_, st', strm') := stepf st strm
      abstractModel pcs st :: go st' strm' k

/-- The stream and its program counters, long enough that the design cannot outrun it: three
instructions a cycle is the most it consumes, so every tick of the budget is comparable. -/
def streamFor (prog : List (BitVec 32)) (instrs ticks : Nat) :
    List (Nat × TimedInstr) × List Nat :=
  let n := instrs + 3 * ticks
  ((stream prog n).zipIdx.map fun (i, k) => (k, i), streamPcs prog n)

/-- Where two state traces first differ. -/
def firstStateDiff (got want : List WideState) : Option String :=
  let rec go : Nat → List WideState → List WideState → Option String
    | _, [], _ => none
    | _, _, [] => none
    | i, g :: gs, w :: ws =>
        if g != w then some s!"tick {i} design {repr g} model {repr w}" else go (i + 1) gs ws
  go 0 got want

/-! ### Conformance, on both the output and the state

Two comparisons off **one** pass over the design, since driving it costs two orders of
magnitude more than running the model:

- the **retirement tick** of every instruction, which is the number a reader wants;
- the **state** every tick, through the abstraction above, which is what rules out a model
  whose buffer is wrong and whose issue rules are wrong in the compensating direction.

Neither implies the other, and the control report below is where that stops being an
assertion. -/

private def conformance : String :=
  let s : Sim := riscvSuperscalar.fastSim
  String.intercalate "\n" (timingRuns.map fun (n, p, i, t) =>
    match designStates s p t with
    | none => s!"{n}: simulation failed"
    | some ds =>
      let (strm, pcs) := streamFor p i t
      match firstStateDiff ds (modelStates SuperscalarTiming.step pcs strm t) with
      | some d => s!"{n}: {d}"
      | none =>
        let m := (ticksFromStates ds).take i
        let q := predictedWide p i
        if m == q then s!"{n}: ok ({i} instrs, last retires at {m.getLast?.getD 0})"
        else s!"{n}: measured {m} predicted {q}")

/--
info: arith: ok (22 instrs, last retires at 11)
loop: ok (19 instrs, last retires at 29)
jump: ok (5 instrs, last retires at 10)
mem: ok (10 instrs, last retires at 11)
branch: ok (13 instrs, last retires at 17)
loaduse: ok (8 instrs, last retires at 11)
fwdpri: ok (6 instrs, last retires at 6)
cas: ok (10 instrs, last retires at 16)
casalias: ok (10 instrs, last retires at 17)
mempair: ok (7 instrs, last retires at 8)
casslot: ok (15 instrs, last retires at 11)
widewin: ok (12 instrs, last retires at 8)
-/
#guard_msgs in
#eval IO.println conformance

/-! ### Controls

A timing model wrong in the same direction as the design is indistinguishable from a correct
one, so the conformance above is worth exactly as much as its ability to fail. Each setting
below is one rule changed, with the rest of `SuperscalarTiming` reused: `bentNIssue` and
`bentStep` call the unbent `live`, `reads`, `memBusy` and `taken` except where the knob says
otherwise, which is the arrangement `riscvIssueBent` uses for the issue policy itself.

Transcribing two functions risks the copy drifting from the original, so `bentOk` below runs
the `.ok` setting over every program and requires it to reproduce `run` exactly. That is the
cheap half of what `ssBent_ok_is_superscalar` does for the policy, which can be a theorem
because a `Module` is data where a function is not.

Every mutation is run against **both** comparisons -- the retirement trace and the state
abstraction -- and the pair is the finding:

**Neither comparison subsumes the other, and each has exactly one mutation the other misses.**

- **`freezeFetch` is caught by the state and invisible to the ticks.** Stopping the front end
  while the memory stage is busy changes what the buffer holds on `cas`, `casalias` and
  `casslot`, and the buffer recovers before any instruction retires later for it. A timing
  model can be wrong about the machine for several cycles and right about every answer.
- **`dropOnBusy` is caught by the ticks and invisible to the state**, which is the sharper
  half of the observation. Suppressing the retirement reported on a busy cycle leaves `mw`
  holding exactly what the design's MEM/WB register holds; what is wrong is the *output*
  rather than the transition. The abstraction compares states and the retirement trace
  compares outputs, and a state machine needs both compared.

Two more worth reading:

- **`noBypass` falsifies every program under both comparisons, `arith` included**, which
  sharpens the claim `AGENTS.md` records for the design. Reading the buffer alone costs a
  cycle at every refill rather than only at a redirect: issuing three a cycle holds the buffer
  empty, so the window *is* the arriving answer and latching it first delays every group.
- **`wideWindow` perturbs nine programs' states and one program's ticks.** Omitting the
  three-slot cap disturbs the buffer almost everywhere and reaches a retirement tick only on
  `pWideWindow`, which exists for it. Measured over the eleven shared programs, the largest
  leading run is 3 and the largest window 6 -- the issue rules cut the run before the cap
  does, so the cap never binds there. The first draft of that program broke its own groups,
  because `rs2` is the raw instruction field whatever the opcode, in the model and the design
  alike, so `addi x4, x0, 3` reads a false dependency on whoever writes `x3`. Every immediate
  in it is zero for that reason.
-/

inductive WideTimingBug where
  /-- Nothing; `bentRun .ok` reproduces `SuperscalarTiming.run`. -/
  | ok
  /-- The arriving words are latched into the buffer rather than joining the window, so the
  buffer is a pipeline stage of its own. The design decision this stands for is worth a cycle
  on every redirect. -/
  | noBypass
  /-- A redirect refills in one cycle rather than two. -/
  | cheapRedirect
  /-- The front end stops while the memory stage is busy. The design gates the three pipeline
  registers on `memBusy` and leaves the fetch buffer filling. -/
  | freezeFetch
  /-- The window is not cut to three, so a buffer holding more issues more. -/
  | wideWindow
  /-- No limit of one memory operation a group. -/
  | noMemLimit
  /-- No check on a dependency within the group. -/
  | noRaw
  /-- A control transfer is no longer last in its group. -/
  | noBrLast
  /-- An atomic may issue in any slot. -/
  | noCasSlot
  /-- No load-use interlock. -/
  | noLoadUse
  /-- An atomic occupies MEM for one cycle rather than two. -/
  | fastAtomic
  /-- The instruction in MEM/WB does not retire on a cycle the memory stage is busy. -/
  | dropOnBusy
  deriving DecidableEq, Repr

open SuperscalarTiming in
/-- The leading run, with one issue rule bent. -/
private def bentNIssue (bug : WideTimingBug) (st : SuperscalarTiming)
    (win : List (Nat × TimedInstr)) : Nat :=
  let w := (if bug == .wideWindow then win else win.take 3).map Prod.snd
  let inFlight := (st.de ++ st.em ++ st.mw).map Prod.snd
  let ok := fun (k : Nat) (s : TimedInstr) =>
    let earlier := w.take k
    let raw := bug != .noRaw && earlier.any fun e => live e && reads s e.rd
    let memHit := bug != .noMemLimit && s.isMem && earlier.any (·.isMem)
    let brHit := bug != .noBrLast && earlier.any (·.isCtrl)
    let casSlot := bug != .noCasSlot && k != 0 && s.isCas
    let loadUse := bug != .noLoadUse
      && st.de.any fun d => d.2.isLoad && d.2.rd != 0 && reads s d.2.rd
    let casWait := s.isCas && s.rd != 0 && inFlight.any fun x => live x && x.rd == s.rd
    !(raw || memHit || brHit || casSlot || loadUse || casWait)
  let rec leading (k : Nat) : List TimedInstr → Nat
    | [] => k
    | s :: rest => if ok k s then leading (k + 1) rest else k
  leading 0 w

open SuperscalarTiming in
/-- One cycle, with one rule bent. -/
private def bentStep (bug : WideTimingBug) (st : SuperscalarTiming)
    (strm : List (Nat × TimedInstr)) :
    List (Nat × TimedInstr) × SuperscalarTiming × List (Nat × TimedInstr) :=
  let busy := bug != .fastAtomic && st.memBusy
  let retiring := if busy && bug == .dropOnBusy then [] else st.mw
  let frozen := busy && bug == .freezeFetch
  let fetch := st.pend && !frozen
  let arrived := if fetch then strm.take 3 else []
  let rest := if fetch then strm.drop 3 else strm
  let win := if bug == .noBypass then st.fb else st.fb ++ arrived
  if st.taken then
    (retiring,
     { fb := [], pend := bug == .cheapRedirect,
       de := if busy then st.de else [],
       em := if busy then st.em else st.de,
       mw := if busy then [] else st.em,
       casPhase := busy },
     -- Under `noBypass` the answer never joined the window, so it goes back too.
     (if bug == .noBypass then win ++ arrived else win) ++ rest)
  else
    let n := if busy then 0 else bentNIssue bug st win
    let keep := win.drop n
    let fb' := if bug == .noBypass then keep ++ arrived else keep
    (retiring,
     { fb := fb', pend := fb'.length ≤ 3,
       de := if busy then st.de else win.take n,
       em := if busy then st.em else st.de,
       mw := if busy then [] else st.em,
       casPhase := busy },
     rest)

private def wideTimingBugs : List (String × WideTimingBug) :=
  [ ("noBypass", .noBypass), ("cheapRedirect", .cheapRedirect), ("freezeFetch", .freezeFetch),
    ("wideWindow", .wideWindow), ("noMemLimit", .noMemLimit), ("noRaw", .noRaw),
    ("noBrLast", .noBrLast), ("noCasSlot", .noCasSlot), ("noLoadUse", .noLoadUse),
    ("fastAtomic", .fastAtomic), ("dropOnBusy", .dropOnBusy) ]

/-- One program, with everything both comparisons need. A record rather than a tuple because
there are six fields and two readers. -/
private structure Oracle where
  name : String
  strm : List (Nat × TimedInstr)
  pcs : List Nat
  instrs : Nat
  ticks : Nat
  states : List WideState

/-- Each program's design states collected once, because driving the design is the expensive
half and what it does is the same whichever model is compared against it. -/
private def stateOracle : List Oracle :=
  let s : Sim := riscvSuperscalar.fastSim
  timingRuns.map fun (n, p, i, t) =>
    let (strm, pcs) := streamFor p i t
    { name := n, strm := strm, pcs := pcs, instrs := i, ticks := t,
      states := (designStates s p t).getD [] }

/-- The transcription guard: `.ok` must reproduce the model it was copied from, state for
state. -/
private def bentOk : String :=
  let bad := stateOracle.filterMap fun o =>
    if modelStates (bentStep .ok) o.pcs o.strm o.ticks
        == modelStates SuperscalarTiming.step o.pcs o.strm o.ticks
    then none else some o.name
  if bad.isEmpty then "ok-is-model: ok" else "ok-is-model: " ++ String.intercalate " " bad

/-- Which programs each bent model stops tracking the design's *state* through. -/
private def bentStateReport : String :=
  String.intercalate "\n" (wideTimingBugs.map fun (name, b) =>
    let bad := stateOracle.filterMap fun o =>
      if (firstStateDiff o.states (modelStates (bentStep b) o.pcs o.strm o.ticks)).isNone
      then none else some o.name
    if bad.isEmpty then s!"{name}: CLEAN -- no program sees it"
    else s!"{name}: " ++ String.intercalate " " bad)

private def bentRun (bug : WideTimingBug) (strm : List TimedInstr) (fuel : Nat) :
    List (Nat × Nat) :=
  go {} (strm.zipIdx.map fun (i, k) => (k, i)) 0 fuel
where
  go (st : SuperscalarTiming) (rest : List (Nat × TimedInstr)) (tick : Nat) :
      Nat → List (Nat × Nat)
    | 0 => []
    | f + 1 =>
      let (retiring, st', rest') := bentStep bug st rest
      let here := retiring.map fun (k, _) => (k, tick)
      if rest'.isEmpty && st'.fb.isEmpty && st'.de.isEmpty && st'.em.isEmpty
          && st'.mw.isEmpty then here
      else here ++ go st' rest' (tick + 1) f

/-- The same mutations against the retirement ticks, which is a different question. -/
private def bentTickReport : String :=
  String.intercalate "\n" (wideTimingBugs.map fun (name, b) =>
    let bad := stateOracle.filterMap fun o =>
      let m := (ticksFromStates o.states).take o.instrs
      let q := ((bentRun b (o.strm.map Prod.snd) (o.instrs * 8 + 40)).map Prod.snd).take o.instrs
      if m == q then none else some o.name
    if bad.isEmpty then s!"{name}: CLEAN -- no program sees it"
    else s!"{name}: " ++ String.intercalate " " bad)

/--
info: ok-is-model: ok
noBypass: arith loop jump mem branch loaduse fwdpri cas casalias mempair casslot widewin
cheapRedirect: loop jump branch
freezeFetch: cas casalias casslot
wideWindow: loop mem loaduse fwdpri cas casalias mempair casslot widewin
noMemLimit: mem loaduse cas casalias mempair casslot widewin
noRaw: loop mem loaduse fwdpri cas casalias
noBrLast: loop jump branch
noCasSlot: casslot
noLoadUse: mem loaduse
fastAtomic: cas casalias casslot
dropOnBusy: CLEAN -- no program sees it

noBypass: arith loop jump mem branch loaduse fwdpri cas casalias mempair casslot widewin
cheapRedirect: loop jump branch
freezeFetch: CLEAN -- no program sees it
wideWindow: widewin
noMemLimit: mem loaduse cas casalias mempair casslot widewin
noRaw: loop mem loaduse fwdpri cas casalias
noBrLast: loop jump branch
noCasSlot: casslot
noLoadUse: mem loaduse
fastAtomic: cas casalias casslot
dropOnBusy: casalias casslot
-/
#guard_msgs in
#eval IO.println (bentOk ++ "\n" ++ bentStateReport ++ "\n\n" ++ bentTickReport)

end CircuitHdl
