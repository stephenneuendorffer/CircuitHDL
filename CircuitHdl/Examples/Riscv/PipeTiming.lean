-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Core

/-!
What a program costs on the five-stage core, without running the five-stage core.

Asking the question by simulation means `retireTrace` driving `Module.sim` tick by tick, three
settles a tick over a hundred combinational statements. That is the right way to get an answer
you can trust and the wrong way to get one you want often. This file answers the same question
by running the pipeline's *control* and nothing else: no data values, no register file, no
arithmetic, a few list operations a cycle.

### Why it is a state machine and not a table of penalties

The obvious shape is a per-opcode constant -- a load-use pair costs one, a taken branch two, an
atomic three -- summed over the program. Measured against the design, that shape is wrong, and
the program that shows it is `pCasAlias`: three atomics costing **seven** cycles rather than
nine. The comparand interlock waits only while something in flight writes the atomic's `rd`, so
one of the three (`amocas x0`) never waits at all and the others wait by distance. A penalty
that depends on what is in flight is not a property of an instruction, and no table has
anywhere to put it.

So the model holds what the pipeline holds -- four slots and the atomic's phase bit -- and
computes `stall`, `memBusy` and `taken` from them exactly as `riscvHazard` and the datapath do.
It is a cycle-accurate model of the control path with the datapath deleted.

### What it is a model *of*

**This is a model of the pipeline, not the pipeline**, in the register
`CircuitHdl/SelectChain.lean` uses for the same gap. Nothing here is derived from
`CircuitHdl/Examples/Riscv/Pipelined.lean` mechanically; the two are written to agree and will
drift if someone changes one. `CircuitHdlTest/Riscv/PipeTiming.lean` is what notices, comparing
the predicted retirement tick of every instruction against the measured one rather than
comparing totals -- an error that gives one instruction a cycle too many and the next a cycle
too few cancels in a sum and does not cancel in a vector.

### What it is driven by

The **dynamic** instruction stream: each entry is an instruction word together with whether its
branch was taken. Branch outcomes depend on data, and a model that has deleted the datapath
cannot know them -- so they are an input, supplied by iterating `RiscvModel`, which costs no
settles. A trace-driven timing model is the usual arrangement and it keeps this one honest
about what it does not compute.

One consequence worth stating: the stream contains no wrong-path instructions, so a flush does
not skip entries. It costs cycles by leaving fetch slots empty, which is what the two bubbles
after a taken branch are.
-/

namespace CircuitHdl

/-- Everything the control path reads from an instruction, and nothing else.

`rs1` and `rs2` are the raw instruction fields rather than the registers an instruction
*architecturally* reads. That is deliberate and matches the design: `riscvHazard` compares
`id_rs1` and `id_rs2` whatever the opcode, so a `lui` whose `rs1` field happens to name a
register a load is about to write provokes a real stall in real hardware. A model that zeroed
the fields by opcode would be tidier and would predict the wrong number. -/
structure TimedInstr where
  rd : Nat
  rs1 : Nat
  rs2 : Nat
  we : Bool
  isLoad : Bool
  isCas : Bool
  taken : Bool
  /-- Anything reaching the data port, which is what bounds a group to one of them in
  `CircuitHdl/Examples/Riscv/SuperscalarTiming.lean`. The five-stage control path has one MEM
  stage and reads this field nowhere. -/
  isMem : Bool
  /-- A division, which occupies EX for sixty-six cycles where every other instruction spends
  one. The M extension's multiply half shares the `funct7` and is unimplemented, so `funct3`'s
  top bit is what separates the four division instructions from it. -/
  isDiv : Bool
  /-- Anything redirecting the front end, jumps included. Read by the wide model alone, for the
  rule putting a control transfer last in its group. -/
  isCtrl : Bool
  deriving Repr, DecidableEq

namespace TimedInstr

/-- Decode the fields the control path needs. `taken` comes from outside, since nothing here
computes a branch condition. -/
def of (w : BitVec 32) (taken : Bool) : TimedInstr :=
  let opcode := (w.extractLsb 6 0).toNat
  let f3 := (w.extractLsb 14 12).toNat
  let funct5 := (w.extractLsb 31 27).toNat
  let isLoad := opcode == 0x03
  let isCas := opcode == 0x2F && f3 == 3 && funct5 == 5
  let isStore := opcode == 0x23
  let funct7 := (w.extractLsb 31 25).toNat
  { rd := (w.extractLsb 11 7).toNat
    rs1 := (w.extractLsb 19 15).toNat
    rs2 := (w.extractLsb 24 20).toNat
    we := opcode == 0x33 || opcode == 0x13 || opcode == 0x37 || opcode == 0x17
          || opcode == 0x6F || opcode == 0x67 || isLoad || isCas
    isLoad := isLoad
    isCas := isCas
    taken := taken
    isMem := isLoad || isStore || isCas
    isDiv := opcode == 0x33 && funct7 == 1 && f3 >= 4
    isCtrl := opcode == 0x63 || opcode == 0x6F || opcode == 0x67 }

/-- Whether this stage can be the thing an interlock waits for: a live instruction writing a
register other than `x0`. The design spells it `emLive`/`mwLive`. -/
def live (s : Option TimedInstr) : Bool :=
  match s with
  | none => false
  | some i => i.we && i.rd != 0

end TimedInstr

/-- The pipeline's control state: which instruction occupies each stage, and which half of a
two-cycle atomic the MEM stage is in.

A slot carries the instruction's index in the dynamic stream alongside its fields, so a
retirement can be attributed. `fd` is IF/ID and therefore the instruction *in ID*, which is what
`riscvHazard` calls `id_`; `de` is ID/EX and so the instruction in EX. Reading a prefix as the
stage a signal describes rather than the register it sits in is the way to misread all of this,
and the design's own header says the same. -/
structure PipeTiming where
  fd : Option (Nat × TimedInstr) := none
  de : Option (Nat × TimedInstr) := none
  em : Option (Nat × TimedInstr) := none
  mw : Option (Nat × TimedInstr) := none
  casPhase : Bool := false
  /-- Cycles of EX still owed by a division occupying it, counting down from 65. A division
  spends sixty-six cycles in EX against every other instruction's one, so a counter is the
  only field here that is not a slot or a phase bit. -/
  divLeft : Nat := 0
  deriving Repr, DecidableEq

namespace PipeTiming

private def instr (s : Option (Nat × TimedInstr)) : Option TimedInstr := s.map Prod.snd

/-- `b` reads a register `a` loads into: the pair the interlock waits on.

The interlock is a relation between two instructions rather than a property of one, which is
the whole reason the hazard-free baseline below takes a condition on *adjacent* entries of the
stream alongside one on single entries. -/
def useAfterLoad (a b : TimedInstr) : Bool :=
  a.isLoad && a.rd != 0 && (a.rd == b.rs1 || a.rd == b.rs2)

/-- A load in EX whose destination a source of the instruction in ID reads. -/
def loadUse (st : PipeTiming) : Bool :=
  match instr st.de, instr st.fd with
  | some d, some f => useAfterLoad d f
  | _, _ => false

/-- An atomic in ID waiting for anything in flight to stop writing its `rd`. MEM/WB counts,
because the design has no `bypC`. -/
def casWait (st : PipeTiming) : Bool :=
  match instr st.fd with
  | none => false
  | some f =>
      f.isCas && f.rd != 0
        && ( (TimedInstr.live (instr st.de) && ((instr st.de).elim 0 (·.rd)) == f.rd)
           || (TimedInstr.live (instr st.em) && ((instr st.em).elim 0 (·.rd)) == f.rd)
           || (TimedInstr.live (instr st.mw) && ((instr st.mw).elim 0 (·.rd)) == f.rd) )

/-- The first of an atomic's two cycles in MEM, during which nothing behind it moves. -/
def memBusy (st : PipeTiming) : Bool :=
  match instr st.em with
  | some e => e.isCas && !st.casPhase
  | none => false

/-- A division still iterating in EX. The design calls it `exBusy` and owns it in the datapath
rather than in `riscvHazard`, since it is a structural busy rather than a policy. -/
def exBusy (st : PipeTiming) : Bool := st.divLeft > 0

/-- A branch or jump resolving in EX, which kills the two instructions behind it. -/
def taken (st : PipeTiming) : Bool := (instr st.de).elim false (·.taken)

/-- One cycle. Returns the instruction retiring on this cycle, the next state, and whether the
front end consumed an instruction from the stream.

The four cases are the design's four, and they differ in which stages move:

- **`memBusy`** -- the atomic's first MEM cycle. Nothing advances and MEM/WB takes a bubble, so
  nothing retires.
- **`exBusy`** -- a division iterating. One stage shallower: EX holds, EX/MEM takes a bubble
  because a busy EX has produced nothing for it, and MEM/WB advances.
- **`stall`** -- load-use or a waiting comparand. The front end holds, ID/EX takes a bubble, and
  EX/MEM and MEM/WB advance normally. This is a *different shape* from the one above and the
  two are deliberately not merged.
- otherwise everything advances, with `taken` emptying the two slots behind the branch.

**The divider counts down on every cycle, including a `memBusy` one.** Its `req` is
`de_valid & de_isDiv` and a busy MEM holds ID/EX, so the request stays raised and the unit
keeps iterating while the atomic occupies MEM. One tick is then paid by both at once, which is
why `pDivCas` retires its division sixty-five cycles after its atomic rather than sixty-six. -/
def step (st : PipeTiming) (next : Option (Nat × TimedInstr)) :
    Option (Nat × TimedInstr) × PipeTiming × Bool :=
  let retiring := st.mw
  -- The divider iterates whatever is stalling the stages around it; see the header.
  let divLeft := st.divLeft - 1
  if st.memBusy then
    -- The instruction already in MEM/WB still retires on this tick: the design samples
    -- `mw_valid` *before* the edge, and only the edge turns it into a bubble. Returning `none`
    -- here instead loses one retirement per atomic, which shows up as a short trace rather
    -- than a wrong tick and so is invisible to a comparison of cycle totals.
    (retiring, { st with mw := none, casPhase := true, divLeft := divLeft }, false)
  else if st.exBusy then
    (retiring, { st with em := none, mw := st.em, casPhase := false, divLeft := divLeft }, false)
  else if st.loadUse || st.casWait then
    (retiring, { st with de := none, em := st.de, mw := st.em, casPhase := false }, false)
  else
    -- **Fetch stops behind an unresolved taken branch rather than being flushed after it**, and
    -- the distinction is forced by what the stream contains. Real hardware fetches two
    -- wrong-path instructions and kills them; the dynamic stream holds no wrong-path
    -- instructions at all, so killing the two slots behind a branch would discard two *real*
    -- ones and lose them from the trace. Declining to fetch while a taken branch is in IF/ID or
    -- EX costs exactly the same two cycles and keeps every instruction.
    let blocked := (instr st.fd).elim false (·.taken) || (instr st.de).elim false (·.taken)
    let fetched := if blocked then none else next
    (retiring,
     { fd := fetched
       de := st.fd
       em := st.de
       mw := st.em
       casPhase := false
       -- A division entering EX owes sixty-five cycles beyond this one.
       divLeft := if ((st.fd.map Prod.snd).elim false (·.isDiv)) then 65 else 0 },
     fetched.isSome)

/-- Run the stream to completion and return the cycle each instruction retired on, indexed by
its position in the stream. `fuel` bounds the run; a correct model never needs more than a few
times the stream's length, and exhausting it means the state machine has a cycle. -/
def run (stream : List TimedInstr) (fuel : Nat) : List (Nat × Nat) :=
  go {} (stream.zipIdx) 0 fuel
where
  go (st : PipeTiming) (rest : List (TimedInstr × Nat)) (tick : Nat) : Nat → List (Nat × Nat)
    | 0 => []
    | f + 1 =>
      let next := rest.head?.map fun (i, k) => (k, i)
      let (retiring, st', consumed) := st.step next
      let rest' := if consumed && !rest.isEmpty then rest.tail else rest
      let here := match retiring with | some (k, _) => [(k, tick)] | none => []
      if rest.isEmpty && st'.fd.isNone && st'.de.isNone && st'.em.isNone && st'.mw.isNone then
        here
      else here ++ go st' rest' (tick + 1) f

/-- How many cycles the stream takes: one past the tick its last instruction retired on. -/
def cycles (stream : List TimedInstr) (fuel : Nat) : Nat :=
  ((run stream fuel).getLast?.map (·.2 + 1)).getD 0

/-! ### Fuel is enough, and the run says when

`run` is bounded by a fuel argument, so every statement about it has to say that the budget
was adequate -- and the budget is not a constant, since `CircuitHdlTest/Riscv/PipeTiming.lean`
derives it from the stream once a division costs sixty-six cycles. These four results are what
let a later theorem assume an adequate budget rather than carry one.

The argument is a measure. A cycle moves **exactly one** instruction out of the machine or
none, so `rest.length + inFlight st` falls by exactly the number of retirements reported, and
a run can therefore never report more retirements than there are instructions. Combined with
the fact that extra fuel only extends a run, a run that has reported one retirement an
instruction is a run that more fuel cannot change.

`#print axioms` gives `propext` and `Quot.sound` for all four: these sit with the mesh deadlock
theorem and `CircuitHdl/SelectChain.lean` rather than with the compiled results.

**None of this says the run terminates.** It says that *if* a budget retires everything then
every larger budget agrees, which is what a theorem about `cycles` needs; whether some budget
always exists is a termination argument about the state machine and is not made here. -/

/-- Extra fuel only ever extends the run by one cycle's worth. -/
theorem go_prefix_succ (st : PipeTiming) (rest : List (TimedInstr × Nat)) (tick f : Nat) :
    run.go st rest tick f <+: run.go st rest tick (f + 1) := by
  induction f generalizing st rest tick with
  | zero => simp [run.go]
  | succ n ih =>
    unfold run.go
    cases hs : st.step (Option.map (fun x => match x with | (i, k) => (k, i)) rest.head?) with
    | mk retiring p =>
      cases p with
      | mk st' consumed =>
        simp only [hs]
        split
        · exact List.prefix_rfl
        · exact List.prefix_self_append_iff.mpr (ih _ _ _)

/-- One if the slot holds an instruction. -/
def slot (s : Option (Nat × TimedInstr)) : Nat := if s.isSome then 1 else 0

/-- How many instructions the pipeline holds. -/
def inFlight (st : PipeTiming) : Nat := slot st.fd + slot st.de + slot st.em + slot st.mw

/-- Every cycle moves exactly one instruction out of the machine, or none. -/
theorem step_measure (st : PipeTiming) (rest : List (TimedInstr × Nat)) :
    (if (st.step (rest.head?.map fun x => match x with | (i, k) => (k, i))).2.2 && !rest.isEmpty
       then rest.tail else rest).length
      + inFlight (st.step (rest.head?.map fun x => match x with | (i, k) => (k, i))).2.1
      + slot (st.step (rest.head?.map fun x => match x with | (i, k) => (k, i))).1
    = rest.length + inFlight st := by
  unfold step
  cases rest <;> (repeat' split) <;> (try simp_all [inFlight, slot]) <;>
    (repeat' split) <;> (try simp_all) <;> (try omega)

@[simp] theorem slot_none : slot none = 0 := rfl
@[simp] theorem slot_some (x : Nat × TimedInstr) : slot (some x) = 1 := rfl

/-- The same, with the step's result named, which is the form the induction wants. -/
theorem step_measure' (st : PipeTiming) (rest : List (TimedInstr × Nat))
    (retiring : Option (Nat × TimedInstr)) (st' : PipeTiming) (consumed : Bool)
    (h : st.step (rest.head?.map fun x => match x with | (i, k) => (k, i))
           = (retiring, st', consumed)) :
    (if consumed && !rest.isEmpty then rest.tail else rest).length + inFlight st' + slot retiring
      = rest.length + inFlight st := by
  have hm := step_measure st rest
  rw [h] at hm
  exact hm

/-- The run reports at most one retirement per instruction the machine will ever hold. -/
theorem go_length_le (st : PipeTiming) (rest : List (TimedInstr × Nat)) (tick f : Nat) :
    (run.go st rest tick f).length ≤ rest.length + inFlight st := by
  induction f generalizing st rest tick with
  | zero => simp [run.go]
  | succ n ih =>
    unfold run.go
    cases hs : st.step (Option.map (fun x => match x with | (i, k) => (k, i)) rest.head?) with
    | mk retiring p =>
      cases p with
      | mk st' consumed =>
        have hm := step_measure' st rest retiring st' consumed hs
        have ihx := ih st' (if consumed && !rest.isEmpty then rest.tail else rest) (tick + 1)
        simp only [hs]
        cases retiring with
        | none =>
          rw [slot_none] at hm
          split
          · simp
          · simp only [List.nil_append]; omega
        | some kv =>
          rw [slot_some] at hm
          split
          · simp; omega
          · simp only [List.singleton_append, List.length_cons]; omega

/-- Extra fuel only ever extends the run. -/
theorem go_prefix (st : PipeTiming) (rest : List (TimedInstr × Nat)) (tick : Nat) {f g : Nat}
    (h : f ≤ g) : run.go st rest tick f <+: run.go st rest tick g := by
  induction g with
  | zero => have : f = 0 := Nat.le_zero.mp h; subst this; exact List.prefix_rfl
  | succ n ih =>
    rcases Nat.lt_or_ge f (n + 1) with hlt | hge
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (go_prefix_succ st rest tick n)
    · have : f = n + 1 := Nat.le_antisymm h hge
      subst this; exact List.prefix_rfl

/-- **Fuel sufficiency.** Once a run has reported a retirement for every instruction the
machine will ever hold, more fuel changes nothing. -/
theorem go_stable (st : PipeTiming) (rest : List (TimedInstr × Nat)) (tick : Nat) {f g : Nat}
    (hfg : f ≤ g)
    (hfull : (run.go st rest tick f).length = rest.length + inFlight st) :
    run.go st rest tick g = run.go st rest tick f :=
  (List.IsPrefix.eq_of_length_le (go_prefix st rest tick hfg)
    (by have := go_length_le st rest tick g; omega)).symm

/-- The same for `run`: a fuel budget that retires every instruction is enough, and any larger
one gives the same answer. -/
theorem run_stable (strm : List TimedInstr) {f g : Nat} (hfg : f ≤ g)
    (hfull : (run strm f).length = strm.length) :
    run strm g = run strm f := by
  have hz : inFlight ({} : PipeTiming) = 0 := rfl
  have hl : (strm.zipIdx).length = strm.length := by simp
  exact go_stable {} strm.zipIdx 0 hfg (by rw [hl, hz]; simpa [run] using hfull)

/-! ### A stream that stalls nothing retires one instruction a cycle

The statement that proves is not `cycles = n + 4`. It is the one about an **arbitrary**
pipeline state, with the hazard-free baseline falling out as the corollary at the empty one:
the uncommitted instructions are a four-place window, entry `j` of it retires at `tick + j`,
and a `none` is a bubble that occupies its cycle and retires nothing.

Inducting on the stream alone cannot work, because after one cycle the machine is no longer
empty and the hypothesis no longer applies. Generalising over the state is what makes the
induction go through, and it is also the better theorem: `go_tame` describes a run from any
state, and `run_tame` is the corollary at the power-up one.

**`cycles = n + 4` is not stated separately.** `run_tame` says instruction `j` retires at tick
`j + 4`, which is strictly stronger and from which the total is arithmetic. A theorem about
`cycles` would have to reason about `getLast?` of the result for no extra content.

**A load is admitted; a load-*use* pair is not.** `tame` is a property of one instruction and
`loadUse` is a relation between two, so the interlock is inexpressible by any predicate over
stream entries. `noUseAfterLoad` is the condition on *adjacent* entries, and `pairs` is the
sequence `noUseAfterLoad` ranges over. Two details of that sequence are forced rather than
chosen. The sequence starts inside the machine rather than at the stream, since the pair
compared on the first cycle is EX against ID, and carries `Option` rather than `TimedInstr`,
since a bubble between two instructions breaks the chain exactly as a bubble does in hardware.

The remaining three clauses of `tame` are genuinely per-instruction: `casWait` reaches three
stages back but is raised by the atomic in ID alone, and a division or a taken branch stalls
whatever surrounds it.

The fuel hypothesis is `rest.length + 4 ≤ f`, which `run_stable` above turns into a statement
about any adequate budget. -/

/-- An instruction that stalls nothing on its own account: no redirect, no atomic, no division.
A **load** is tame: a load stalls nothing unless the instruction behind it reads what the
load fetched, which `noUseAfterLoad` decides and this predicate cannot. -/
def tame (i : TimedInstr) : Bool := !i.taken && !i.isCas && !i.isDiv

/-- A slot that stalls nothing, an empty one included. -/
def optTame (s : Option (Nat × TimedInstr)) : Bool := s.elim true (fun x => tame x.2)

-- Each of the three projects one conjunct out of `tame`. They refute the negation rather than
-- indexing into the conjunction, so adding a clause to `tame` leaves them proving what they say
-- rather than failing to elaborate -- which is what lets a stricter `tame` be *measured* in
-- `CircuitHdlTest/Riscv/PipeTiming.lean` instead of merely failing to build.
theorem tame_taken {i : TimedInstr} (h : tame i = true) : i.taken = false := by
  cases hx : i.taken with
  | false => rfl
  | true => simp [tame, hx] at h
theorem tame_isCas {i : TimedInstr} (h : tame i = true) : i.isCas = false := by
  cases hx : i.isCas with
  | false => rfl
  | true => simp [tame, hx] at h
theorem tame_isDiv {i : TimedInstr} (h : tame i = true) : i.isDiv = false := by
  cases hx : i.isDiv with
  | false => rfl
  | true => simp [tame, hx] at h

/-- A pair of neighbours in the drain order the interlock lets through. A bubble on either
side is admitted, since an empty stage between a load and its consumer is the cycle the
interlock would otherwise insert. -/
def pairOk : Option TimedInstr → Option TimedInstr → Bool
  | some a, some b => !useAfterLoad a b
  | _, _ => true

/-- Every adjacent pair of the order is free of a load followed by a reader of its
destination. -/
def noUseAfterLoad : List (Option TimedInstr) → Bool
  | a :: b :: l => pairOk a b && noUseAfterLoad (b :: l)
  | _ => true

/-- The instructions whose neighbouring pairs the interlock will compare, in order: the one in
EX, the one in ID, and then the stream. `em` and `mw` are absent because a load that far along
is forwarded rather than waited for. -/
def pairs (st : PipeTiming) (rest : List (TimedInstr × Nat)) : List (Option TimedInstr) :=
  instr st.de :: instr st.fd :: rest.map (fun x => some x.1)

/-- A leading bubble leaves the condition unchanged. -/
theorem noUseAfterLoad_none_cons (l : List (Option TimedInstr)) :
    noUseAfterLoad (none :: l) = noUseAfterLoad l := by
  cases l <;> simp [noUseAfterLoad, pairOk]

/-- The head of `pairs` is the pair the interlock tests this cycle. -/
theorem loadUse_of_pairs {st : PipeTiming} {rest : List (TimedInstr × Nat)}
    (h : noUseAfterLoad (pairs st rest)) : st.loadUse = false := by
  unfold pairs at h
  rw [noUseAfterLoad] at h
  cases hd : instr st.de with
  | none => simp [loadUse, instr] at hd ⊢; simp [hd]
  | some d =>
    cases hf : instr st.fd with
    | none => simp [loadUse, instr] at hf ⊢; simp [hf]
    | some f =>
      simp only [hd, hf, Bool.and_eq_true] at h
      simpa [loadUse, hd, hf, pairOk] using h.1

/-- An empty ID stage leaves the interlock with nothing to compare. -/
theorem loadUse_of_fd_none {st : PipeTiming} (h : st.fd = none) : st.loadUse = false := by
  simp [loadUse, instr, h]

/-- A shift drops the head of the order and retains the rest, so the condition survives the
shift. `pairs st (x :: xs)` *is* `instr st.de` followed by `pairs` of the shifted machine,
which is what makes the induction go through. -/
theorem noUseAfterLoad_pairs_cons {st : PipeTiming} {x : TimedInstr × Nat}
    {xs : List (TimedInstr × Nat)} (h : noUseAfterLoad (pairs st (x :: xs))) :
    noUseAfterLoad (pairs { fd := some (x.2, x.1), de := st.fd, em := st.de, mw := st.em } xs) := by
  simp only [pairs, List.map_cons, instr, Option.map_some] at h ⊢
  rw [noUseAfterLoad, Bool.and_eq_true] at h
  exact h.2

/-- With nothing able to stall it, a cycle is a shift: the window moves one place, the oldest
slot retires, and the fetched word enters. -/
theorem step_tame (st : PipeTiming) (next : Option (Nat × TimedInstr))
    (hdiv : st.divLeft = 0) (hfd : optTame st.fd) (hde : optTame st.de) (hem : optTame st.em)
    (hl : st.loadUse = false) :
    st.step next =
      (st.mw,
       { fd := next, de := st.fd, em := st.de, mw := st.em, casPhase := false, divLeft := 0 },
       next.isSome) := by
  have hm : st.memBusy = false := by
    cases hx : st.em with
    | none => simp [memBusy, instr, hx]
    | some x =>
      rw [hx] at hem
      simp [memBusy, instr, hx, tame_isCas (by simpa [optTame] using hem)]
  have he : st.exBusy = false := by simp [exBusy, hdiv]
  have hc : st.casWait = false := by
    cases hx : st.fd with
    | none => simp [casWait, instr, hx]
    | some x =>
      rw [hx] at hfd
      simp [casWait, instr, hx, tame_isCas (by simpa [optTame] using hfd)]
  have hb : ((instr st.fd).elim false (·.taken) || (instr st.de).elim false (·.taken)) = false := by
    cases hx : st.fd <;> cases hy : st.de <;>
      simp_all [instr, optTame, tame_taken]
  -- The division counter is set from the instruction *entering* EX, which is `fd`.
  have hfdd : ((st.fd.map Prod.snd).elim false (·.isDiv)) = false := by
    cases hx : st.fd <;> simp_all [optTame, tame_isDiv]
  unfold step
  simp [hm, he, hl, hc, hb, hfdd]

/-- The retirements a fully-advancing machine reports from a drain order: entry `j` leaves at
`tick + j`, and a `none` is a bubble that occupies its cycle and retires nothing. -/
def ticksOf : List (Option Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | none :: l, t => ticksOf l (t + 1)
  | some k :: l, t => (k, t) :: ticksOf l (t + 1)

/-- The uncommitted instructions, in the order they will leave. -/
def drainOrder (st : PipeTiming) (rest : List (TimedInstr × Nat)) : List (Option Nat) :=
  [st.mw.map Prod.fst, st.em.map Prod.fst, st.de.map Prod.fst, st.fd.map Prod.fst]
    ++ rest.map (fun x => some x.2)

/-- The drain order of a machine with a word waiting is its own head followed by the drain
order after the shift. -/
theorem drainOrder_cons (st : PipeTiming) (x : TimedInstr × Nat)
    (xs : List (TimedInstr × Nat)) :
    drainOrder st (x :: xs) =
      st.mw.map Prod.fst ::
        drainOrder { fd := some (x.2, x.1), de := st.fd, em := st.de, mw := st.em } xs := by
  simp [drainOrder]

/-- A trailing bubble is invisible: it retires nothing and nothing follows it. -/
theorem ticksOf_append_none (l : List (Option Nat)) (t : Nat) :
    ticksOf (l ++ [none]) t = ticksOf l t := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => cases a <;> simp [ticksOf, ih]

/-- One cycle of the drain, with the stream already exhausted. -/
theorem go_nil_succ (st : PipeTiming) (tick f : Nat)
    (hdiv : st.divLeft = 0)
    (hfd : optTame st.fd) (hde : optTame st.de) (hem : optTame st.em) (hl : st.loadUse = false) :
    run.go st [] tick (f + 1) =
      ticksOf [st.mw.map Prod.fst] tick ++
        (if st.fd = none ∧ st.de = none ∧ st.em = none then []
         else run.go { fd := none, de := st.fd, em := st.de, mw := st.em } [] (tick + 1) f) := by
  have hs := step_tame st none hdiv hfd hde hem hl
  simp only [run.go, List.head?_nil, Option.map_none, hs]
  cases hm : st.mw <;> cases hf : st.fd <;> cases hd : st.de <;> cases he : st.em <;>
    simp_all [ticksOf]

/-- The stream exhausted, the machine drains in four cycles -- one for each stage, which is
where the `+ 4` of the hazard-free baseline comes from. -/
theorem go_drain (st : PipeTiming) (tick g : Nat)
    (hdiv : st.divLeft = 0)
    (hfd : optTame st.fd) (hde : optTame st.de) (hem : optTame st.em) (hl : st.loadUse = false) :
    run.go st [] tick (g + 4) = ticksOf (drainOrder st []) tick := by
  have hn : optTame (none : Option (Nat × TimedInstr)) := by simp [optTame]
  -- After the first cycle nothing is in ID, so the interlock has nothing to compare and the
  -- remaining three cycles need no hypothesis about loads at all.
  have hz : ∀ st' : PipeTiming, st'.fd = none → st'.loadUse = false := fun _ h =>
    loadUse_of_fd_none h
  show run.go st [] tick (g + 3 + 1) = _
  rw [go_nil_succ st tick (g + 3) hdiv hfd hde hem hl]
  show _ ++ (if _ then _ else run.go _ [] (tick + 1) (g + 2 + 1)) = _
  rw [go_nil_succ _ (tick + 1) (g + 2) rfl hn hfd hde (hz _ rfl)]
  show _ ++ (if _ then _ else _ ++ (if _ then _ else run.go _ [] (tick + 2) (g + 1 + 1))) = _
  rw [go_nil_succ _ (tick + 2) (g + 1) rfl hn hn hfd (hz _ rfl),
      go_nil_succ _ (tick + 3) g rfl hn hn hn (hz _ rfl)]
  cases hf : st.fd <;> cases hd : st.de <;> cases he : st.em <;> cases hm : st.mw <;>
    simp_all [ticksOf, drainOrder, optTame]

/-- One cycle with the stream still supplying: the window shifts, the fetched word enters, and
the test for the end cannot fire because the stream is not empty. -/
theorem go_cons_succ (st : PipeTiming) (x : TimedInstr × Nat)
    (xs : List (TimedInstr × Nat)) (tick f : Nat)
    (hdiv : st.divLeft = 0)
    (hfd : optTame st.fd) (hde : optTame st.de) (hem : optTame st.em)
    (hl : st.loadUse = false) :
    run.go st (x :: xs) tick (f + 1) =
      ticksOf [st.mw.map Prod.fst] tick ++
        run.go { fd := some (x.2, x.1), de := st.fd, em := st.de, mw := st.em } xs (tick + 1) f := by
  have hs := step_tame st (some (x.2, x.1)) hdiv hfd hde hem hl
  simp only [run.go, List.head?_cons, Option.map_some, hs]
  cases hm : st.mw <;> simp_all [ticksOf]

/-- **The hazard-free run, from any state.** The uncommitted instructions are a four-place
window followed by the stream, and entry `j` of that order retires at `tick + j`. -/
theorem go_tame (rest : List (TimedInstr × Nat)) (st : PipeTiming) (tick f : Nat)
    (hdiv : st.divLeft = 0)
    (hfd : optTame st.fd) (hde : optTame st.de) (hem : optTame st.em)
    (hrest : ∀ x ∈ rest, tame x.1)
    (hpairs : noUseAfterLoad (pairs st rest))
    (hf : rest.length + 4 ≤ f) :
    run.go st rest tick f = ticksOf (drainOrder st rest) tick := by
  induction rest generalizing st tick f with
  | nil =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 4 := ⟨f - 4, by simp at hf; omega⟩
    exact go_drain st tick g hdiv hfd hde hem (loadUse_of_pairs hpairs)
  | cons x xs ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hx : tame x.1 := hrest x (List.mem_cons_self ..)
    rw [go_cons_succ st x xs tick g hdiv hfd hde hem (loadUse_of_pairs hpairs),
        ih _ (tick + 1) g rfl (by simpa [optTame] using hx) hfd hde
          (fun y hy => hrest y (List.mem_cons_of_mem _ hy)) (noUseAfterLoad_pairs_cons hpairs)
          (by simp at hf ⊢; omega)]
    rw [drainOrder_cons]
    cases hm : st.mw <;> simp [ticksOf]

/-- **The hazard-free baseline.** From the power-up state, a stream that stalls nothing retires
instruction `j` at tick `j + 4` -- which is the `n + 4` of the informal statement, in the
stronger per-instruction form rather than as a total.

The four bubbles at the head of the drain order are the fill, one per stage.

The two hypotheses are of different kinds and that is the content of the result. `tame` is
per-instruction and rules out the three stalls an instruction raises by itself; `noUseAfterLoad` is
over adjacent pairs and rules out the one it raises against its neighbour. A load is admitted,
and so is a use of a load with anything at all between them. -/
theorem run_tame (strm : List TimedInstr) (f : Nat)
    (h : ∀ i ∈ strm, tame i) (hlu : noUseAfterLoad (strm.map some))
    (hf : strm.length + 4 ≤ f) :
    run strm f = ticksOf (drainOrder {} strm.zipIdx) 0 := by
  refine go_tame strm.zipIdx {} 0 f rfl (by simp [optTame]) (by simp [optTame])
    (by simp [optTame]) ?_ ?_ (by simpa using hf)
  · intro x hx
    exact h x.1 (List.fst_mem_of_mem_zipIdx hx)
  · have hmap : strm.zipIdx.map (fun x => some x.1) = strm.map some := by
      rw [show (fun x : TimedInstr × Nat => some x.1)
            = (fun y : TimedInstr => some y) ∘ Prod.fst from rfl,
          ← List.map_map, List.zipIdx_map_fst]
    show noUseAfterLoad (pairs {} strm.zipIdx)
    rw [pairs, hmap]
    show noUseAfterLoad (none :: none :: strm.map some) = true
    rw [noUseAfterLoad_none_cons, noUseAfterLoad_none_cons]
    exact hlu

/-! ### Nothing retires sooner than the baseline

`run_tame` says a hazard-free stream retires instruction `j` at tick `j + 4`. `run_lower` says
**every** stream retires instruction `j` at tick `j + 4` or later, so the baseline is the
model's floor rather than one of its cases, and `run_tame_tight` is the two put together.

**The per-instruction form is what makes the bound unconditional**, and this file recorded the
opposite before the proof was attempted. A statement about `cycles` does need the fuel
hypothesis `run_stable` exists for, since a budget too small returns a prefix and the total is
then anything at all. A bound on each retirement the run *reports* holds of whatever prefix the
run reached, so `run_lower` stands without one.

The invariant is the fill read backwards. An instruction in ID at tick `t` entered the machine
at tick `t - 1` at the earliest, so its index is at most `t - 1`; one in EX is at most `t - 2`,
and so on to MEM/WB at `t - 4`, which is the retirement bound. `StreamInTime` is the same fact
for the instructions still outside the machine.

**Every stall weakens the invariant rather than threatening it**, so the proof's only case
analysis is `step`'s own four branches. An instruction held back arrives later than the bound
requires, and `StreamInTime.mono` is the one lemma saying so. -/

/-- The stream has not run ahead of the clock: entry `i` of what remains carries an index of
at most `t + i`. The front end takes at most one word a cycle, so instruction `k` is still
outside the machine at tick `t` only when `k` is within reach of `t`. -/
def StreamInTime (t : Nat) : List (TimedInstr × Nat) → Prop
  | [] => True
  | x :: xs => x.2 ≤ t ∧ StreamInTime (t + 1) xs

/-- A later tick is a weaker claim, which is what every stall needs. -/
theorem StreamInTime.mono {t t' : Nat} {l : List (TimedInstr × Nat)}
    (h : StreamInTime t l) (ht : t ≤ t') : StreamInTime t' l := by
  induction l generalizing t t' with
  | nil => trivial
  | cons x xs ih => exact ⟨Nat.le_trans h.1 ht, ih h.2 (Nat.succ_le_succ ht)⟩

/-- The power-up stream satisfies the condition exactly: entry `i` carries index `i`. -/
theorem streamInTime_zipIdx (l : List TimedInstr) (n : Nat) :
    StreamInTime n (l.zipIdx n) := by
  induction l generalizing n with
  | nil => trivial
  | cons a l ih => exact ⟨Nat.le_refl n, ih (n + 1)⟩

/-- Each stage's occupant is as far along as the fill allows, and the stream behind the stages
has not run ahead. The four clauses are the fill read backwards -- MEM/WB at `t - 4` is the
retirement bound, and the three earlier stages are what make the claim inductive. -/
structure InTime (t : Nat) (st : PipeTiming) (rest : List (TimedInstr × Nat)) : Prop where
  fd : ∀ x, st.fd = some x → x.1 + 1 ≤ t
  de : ∀ x, st.de = some x → x.1 + 2 ≤ t
  em : ∀ x, st.em = some x → x.1 + 3 ≤ t
  mw : ∀ x, st.mw = some x → x.1 + 4 ≤ t
  stream : StreamInTime t rest

/-- One cycle preserves the invariant, in all four of `step`'s branches. A stall leaves a stage
where it was while the tick advances, which weakens the clause rather than threatening it. -/
theorem inTime_step (t : Nat) (st : PipeTiming) (rest : List (TimedInstr × Nat))
    (h : InTime t st rest) :
    InTime (t + 1)
      (st.step (rest.head?.map fun x => match x with | (i, k) => (k, i))).2.1
      (if (st.step (rest.head?.map fun x => match x with | (i, k) => (k, i))).2.2
        && !rest.isEmpty then rest.tail else rest) := by
  have hfd := h.fd; have hde := h.de; have hem := h.em; have hmm := h.mw
  have hst := h.stream
  have hmono : StreamInTime (t + 1) rest := hst.mono (Nat.le_succ t)
  cases rest with
  | nil =>
    simp only [List.head?_nil, Option.map_none, List.isEmpty_nil, Bool.not_true,
      Bool.and_false]
    unfold step
    split
    · exact ⟨fun x hx => Nat.le_succ_of_le (hfd x hx), fun x hx => Nat.le_succ_of_le (hde x hx),
        fun x hx => Nat.le_succ_of_le (hem x hx), by simp, trivial⟩
    · split
      · exact ⟨fun x hx => Nat.le_succ_of_le (hfd x hx), fun x hx => Nat.le_succ_of_le (hde x hx),
          by simp, fun x hx => Nat.succ_le_succ (hem x hx), trivial⟩
      · split
        · exact ⟨fun x hx => Nat.le_succ_of_le (hfd x hx), by simp,
            fun x hx => Nat.succ_le_succ (hde x hx),
            fun x hx => Nat.succ_le_succ (hem x hx), trivial⟩
        · exact ⟨by simp, fun x hx => Nat.succ_le_succ (hfd x hx),
            fun x hx => Nat.succ_le_succ (hde x hx),
            fun x hx => Nat.succ_le_succ (hem x hx), trivial⟩
  | cons y ys =>
    unfold step
    split
    · exact ⟨fun x hx => Nat.le_succ_of_le (hfd x hx), fun x hx => Nat.le_succ_of_le (hde x hx),
        fun x hx => Nat.le_succ_of_le (hem x hx), by simp, by simpa using hmono⟩
    · split
      · exact ⟨fun x hx => Nat.le_succ_of_le (hfd x hx), fun x hx => Nat.le_succ_of_le (hde x hx),
          by simp, fun x hx => Nat.succ_le_succ (hem x hx), by simpa using hmono⟩
      · split
        · exact ⟨fun x hx => Nat.le_succ_of_le (hfd x hx), by simp,
            fun x hx => Nat.succ_le_succ (hde x hx),
            fun x hx => Nat.succ_le_succ (hem x hx), by simpa using hmono⟩
        · split <;> split <;>
            refine ⟨?_, fun x hx => Nat.succ_le_succ (hfd x hx),
              fun x hx => Nat.succ_le_succ (hde x hx),
              fun x hx => Nat.succ_le_succ (hem x hx), ?_⟩ <;>
            simp_all [StreamInTime]

/-- Whatever else a cycle does, the instruction it reports is the one in MEM/WB. -/
theorem step_retiring (st : PipeTiming) (next : Option (Nat × TimedInstr)) :
    (st.step next).1 = st.mw := by
  unfold step; repeat' split
  all_goals rfl

/-- **The lower bound, from any state satisfying the invariant.** Every retirement the run
reports is at least four ticks past the instruction's index. -/
theorem go_lower (st : PipeTiming) (rest : List (TimedInstr × Nat)) (tick f : Nat)
    (h : InTime tick st rest) {k t : Nat} (hm : (k, t) ∈ run.go st rest tick f) :
    k + 4 ≤ t := by
  induction f generalizing st rest tick with
  | zero => simp [run.go] at hm
  | succ n ih =>
    unfold run.go at hm
    cases hs : st.step (Option.map (fun x => match x with | (i, k) => (k, i)) rest.head?) with
    | mk retiring p =>
      cases p with
      | mk st' consumed =>
        have hr : retiring = st.mw := by
          have := step_retiring st (Option.map (fun x => match x with | (i, k) => (k, i))
            rest.head?)
          rw [hs] at this; exact this
        have hstep := inTime_step tick st rest h
        rw [hs] at hstep
        simp only [hs] at hm
        cases hret : retiring with
        | none =>
          rw [hret] at hm
          simp only at hm
          split at hm
          · simp at hm
          · simp only [List.nil_append] at hm
            exact ih st' _ (tick + 1) hstep hm
        | some kv =>
          rw [hret] at hm
          simp only at hm
          have hk : kv.1 + 4 ≤ tick := h.mw kv (by rw [← hr, hret])
          split at hm
          · simp at hm
            obtain ⟨h1, h2⟩ := hm
            subst h1; subst h2; exact hk
          · rw [List.singleton_append, List.mem_cons] at hm
            rcases hm with hm | hm
            · injection hm with h1 h2
              subst h1; subst h2; exact hk
            · exact ih st' _ (tick + 1) hstep hm

/-- **No stream beats the baseline.** From the power-up state, instruction `j` retires at tick
`j + 4` at the earliest, whatever the stream contains -- and without any hypothesis on fuel,
since a budget too small returns a prefix of a run whose every entry already obeys the bound. -/
theorem run_lower (strm : List TimedInstr) (f : Nat) {k t : Nat}
    (hm : (k, t) ∈ run strm f) : k + 4 ≤ t :=
  go_lower {} strm.zipIdx 0 f
    ⟨by simp, by simp, by simp, by simp, streamInTime_zipIdx strm 0⟩ hm

/-- A drain order that is the stream itself, read off at a constant offset. -/
theorem mem_ticksOf_zipIdx : ∀ (l : List TimedInstr) (n t0 : Nat), t0 = n + 4 →
    ∀ {k t : Nat}, (k, t) ∈ ticksOf ((l.zipIdx n).map (fun x => some x.2)) t0 → t = k + 4 := by
  intro l
  induction l with
  | nil => intro n t0 _ k t hm; simp [ticksOf] at hm
  | cons a l ih =>
    intro n t0 hc k t hm
    rw [List.zipIdx_cons, List.map_cons, ticksOf, List.mem_cons] at hm
    rcases hm with hm | hm
    · injection hm with h1 h2; subst h1; subst h2; exact hc
    · exact ih (n + 1) (t0 + 1) (by omega) hm

/-- **The baseline is tight.** A hazard-free stream retires instruction `j` at exactly `j + 4`,
which `run_lower` has just said is the earliest any stream manages. The two together are the
statement that this model's floor is reached rather than approached. -/
theorem run_tame_tight (strm : List TimedInstr) (f : Nat)
    (h : ∀ i ∈ strm, tame i) (hlu : noUseAfterLoad (strm.map some))
    (hf : strm.length + 4 ≤ f) {k t : Nat} (hm : (k, t) ∈ run strm f) : t = k + 4 := by
  rw [run_tame strm f h hlu hf] at hm
  rw [drainOrder] at hm
  simp only [List.cons_append, List.nil_append] at hm
  exact mem_ticksOf_zipIdx strm 0 4 rfl hm


end PipeTiming

end CircuitHdl
