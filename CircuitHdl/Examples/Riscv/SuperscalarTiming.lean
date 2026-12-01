-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Core
import CircuitHdl.Examples.Riscv.PipeTiming

/-!
What a program costs on the three-issue core, without running the three-issue core.

`CircuitHdl/Examples/Riscv/PipeTiming.lean` does the same for the five-stage core and states
the general argument: a model holding the control state and deleting the datapath answers a
timing question in a few list operations a cycle, where simulation answers it in three settles
a tick over 366 statements. This file is the wide version, and the difference between the two
is almost entirely the front end.

### The fetch buffer is what the model exists to get right

A per-opcode penalty table describes the five-stage core badly and describes this one not at
all. On a scalar machine an instruction costs a cycle plus its hazards; here it costs a
*share* of a cycle, decided by how many of its neighbours issue beside it, and the neighbours
are decided by a buffer whose occupancy depends on every preceding group's width. Nothing
about that is a property of an instruction.

So the model carries the buffer, and carries it the way the design does: a list of the words
held, and `pend` for whether the three words arriving this cycle were asked for. The window ID
decodes is the buffer with those three behind it, which is the bypass the design has, and the
unissued tail is what stays.

### A redirect returns instructions to the stream rather than discarding them

The dynamic stream holds no wrong-path instructions -- `CircuitHdl/Examples/Riscv/PipeTiming.lean`
explains why a trace-driven model cannot have any -- so a flush cannot be modelled by throwing
the window away. The words in the window after a taken branch are the ones the design refetches
from the target, and they are exactly the stream entries that follow. `step` therefore pushes
the window back onto the stream and empties the buffer, which costs the two cycles the design
spends refilling and keeps every instruction.

That is the one place the model's shape departs from the design's, and it is forced by what the
stream contains rather than chosen.

### What it is a model of

**This is a model of the three-issue core, not the three-issue core**, in the register
`CircuitHdl/SelectChain.lean` uses for the same gap. Nothing derives it from
`CircuitHdl/Examples/Riscv/Superscalar.lean`; the two are written to agree and will drift if
someone changes one. `CircuitHdlTest/Riscv/SuperscalarTiming.lean` compares the predicted
retirement tick of every instruction against the measured one, rather than comparing totals.
-/

namespace CircuitHdl

/-- The control state of the three-issue core: the fetch buffer, the three pipeline registers
as the groups occupying them, and the atomic's phase bit.

A group is a list of at most three entries rather than three slots, because `riscvIssue` issues
a *leading run* -- a slot is occupied exactly when its index is below `nIssue`, so position in
the list is slot number and the length is the width achieved. Each entry carries the
instruction's index in the dynamic stream, so a retirement can be attributed.

`fb` holds at most six, which is the depth the design's request rule bounds it to. -/
structure SuperscalarTiming where
  fb : List (Nat × TimedInstr) := []
  /-- Whether the three words arriving this cycle answer a request this model made. The design
  spells it `fb_pend`, and it is what makes the answer after a redirect get dropped. -/
  pend : Bool := false
  de : List (Nat × TimedInstr) := []
  em : List (Nat × TimedInstr) := []
  mw : List (Nat × TimedInstr) := []
  casPhase : Bool := false
  deriving Repr, DecidableEq

namespace SuperscalarTiming

/-- A producer an interlock can wait for: writing a register other than `x0`. -/
def live (i : TimedInstr) : Bool := i.we && i.rd != 0

/-- Does this instruction read `rd` as either source? The comparand is deliberately absent --
`riscvIssue` has no forwarding path for one and waits instead. -/
def reads (i : TimedInstr) (rd : Nat) : Bool := i.rs1 == rd || i.rs2 == rd

/-- The first cycle of an atomic's two in MEM, during which the front end and both earlier
pipeline registers hold. At most one memory operation occupies a group, so an atomic in EX/MEM
*is* the memory operation. -/
def memBusy (st : SuperscalarTiming) : Bool :=
  st.em.any (fun e => e.2.isCas) && !st.casPhase

/-- A control transfer resolving in EX, which redirects the front end. -/
def taken (st : SuperscalarTiming) : Bool := st.de.any (fun d => d.2.taken)

/-- How many of the window start, by the six rules `CircuitHdl/Examples/Riscv/Issue.lean`
lists. The window is cut to three first, since the design has three slots however many words
the buffer holds. -/
def nIssue (st : SuperscalarTiming) (win : List (Nat × TimedInstr)) : Nat :=
  let w := (win.take 3).map Prod.snd
  let inFlight := (st.de ++ st.em ++ st.mw).map Prod.snd
  let ok := fun (k : Nat) (s : TimedInstr) =>
    let earlier := w.take k
    -- A register an earlier slot of this group writes; one data port, so one memory
    -- operation; a control transfer last; an atomic in slot 0 alone.
    let raw := earlier.any fun e => live e && reads s e.rd
    let memHit := s.isMem && earlier.any (·.isMem)
    let brHit := earlier.any (·.isCtrl)
    let casSlot := k != 0 && s.isCas
    -- A load still in EX, and an atomic whose comparand is still in flight.
    let loadUse := st.de.any fun d => d.2.isLoad && d.2.rd != 0 && reads s d.2.rd
    let casWait := s.isCas && s.rd != 0 && inFlight.any fun x => live x && x.rd == s.rd
    !(raw || memHit || brHit || casSlot || loadUse || casWait)
  let rec leading (k : Nat) : List TimedInstr → Nat
    | [] => k
    | s :: rest => if ok k s then leading (k + 1) rest else k
  leading 0 w

/-- One cycle. Returns the group retiring on this cycle, the next state, and what is left of
the dynamic stream.

The stream is threaded through rather than offered one entry at a time, because the front end
consumes three words at once and a redirect puts some back. Three cases, and they differ in
what moves:

- **`memBusy`** -- the atomic's first MEM cycle. The three pipeline registers hold and MEM/WB
  takes a bubble, while the fetch buffer keeps filling: the design gates ID/EX, EX/MEM and
  MEM/WB on `memBusy` and leaves `pc`, `fb_n` and `fb_pend` alone, so a model stopping the
  front end too would predict a refill the design has already done.
- **`taken`** -- a control transfer resolving in EX. The window goes back to the stream and the
  buffer empties, which is the refill.
- otherwise the leading run issues and the rest stays buffered.

The instruction in MEM/WB retires on a `memBusy` cycle like any other: the design samples
`mw_valid` before the edge and only the edge turns it into a bubble. -/
def step (st : SuperscalarTiming) (strm : List (Nat × TimedInstr)) :
    List (Nat × TimedInstr) × SuperscalarTiming × List (Nat × TimedInstr) :=
  let retiring := st.mw
  let busy := st.memBusy
  -- The answer arriving this cycle joins the window ahead of being buffered, which is the
  -- design's bypass; an answer arriving unasked is dropped.
  let arrived := if st.pend then strm.take 3 else []
  let rest := if st.pend then strm.drop 3 else strm
  let win := st.fb ++ arrived
  if st.taken then
    (retiring,
     { fb := [], pend := false,
       de := if busy then st.de else [],
       em := if busy then st.em else st.de,
       mw := if busy then [] else st.em,
       casPhase := busy },
     win ++ rest)
  else
    let n := if busy then 0 else st.nIssue win
    let keep := win.drop n
    (retiring,
     { fb := keep, pend := keep.length ≤ 3,
       de := if busy then st.de else win.take n,
       em := if busy then st.em else st.de,
       mw := if busy then [] else st.em,
       casPhase := busy },
     rest)

/-- Run the stream to completion and return the cycle each instruction retired on, indexed by
its position in the stream. `fuel` bounds the run; exhausting it means the state machine has a
cycle rather than that the program was long. -/
def run (strm : List TimedInstr) (fuel : Nat) : List (Nat × Nat) :=
  go {} (strm.zipIdx.map fun (i, k) => (k, i)) 0 fuel
where
  go (st : SuperscalarTiming) (rest : List (Nat × TimedInstr)) (tick : Nat) :
      Nat → List (Nat × Nat)
    | 0 => []
    | f + 1 =>
      let (retiring, st', rest') := st.step rest
      let here := retiring.map fun (k, _) => (k, tick)
      if rest'.isEmpty && st'.fb.isEmpty && st'.de.isEmpty && st'.em.isEmpty
          && st'.mw.isEmpty then here
      else here ++ go st' rest' (tick + 1) f

/-- How many cycles the stream takes: one past the tick its last instruction retired on. -/
def cycles (strm : List TimedInstr) (fuel : Nat) : Nat :=
  ((run strm fuel).getLast?.map (·.2 + 1)).getD 0

end SuperscalarTiming

end CircuitHdl
