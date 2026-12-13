-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.KernelRfl
import CircuitHdl.Semantics
import CircuitHdl.Examples.Fifo.Shift
import CircuitHdlTest.Fifo.ShiftDesigns

/-!
`shiftFifo 4 8` refines `AbstractQueueModel` along **every** input sequence, of any length, under
`Module.settle` and `Module.stepClock`, by the kernel.

`CircuitHdlTest/Fifo/Shift.lean` checks the same refinement over `allSchedules`, every schedule of
a bounded length. `shiftFifo_refines_queue` below drops the bound, and drops the schedule's shape
as well: every tick drives `rst`, `s.valid`, `s.data` and `m.ready` arbitrarily, reset included,
where a schedule offers a counter and asserts reset only between idle ticks.

The claim is a trace equality. Each tick contributes one `Record`: the three outputs read after the
settle, and `shiftQueueAbstractionOf` -- the bounded check's own abstraction function -- after the
edge. The model contributes the outputs `qObs` derives from the queue alone and the queue `qStep`
moves to. So the design's flags are exactly the queue's -- never conservative -- and `m.data`
is the head whenever `m.valid` is high, whether or not `m.ready` is.

### How

Three layers, each closed by a different means.

- **The design is a typed model, for one tick.** `Inputs`, `Regs`, `Wires`, `comb`, `next` and
  `toState` are `scripts/RenderModel.lean`'s output for `DESIGN=shiftFifo4x8`, unedited. An array
  becomes one field per element. `tick` and `settle_eq` say the semantics computes the model, by
  `kernel_rfl`, as in `CircuitHdlTest/Riscv/DivTick.lean`.
- **The model simulates the queue, one tick at a time.** `step_ok` says that from a state with
  `count ≤ 4`, a tick preserves the bound, moves the abstraction as `qStep` moves the queue, and
  shows `qObs`'s outputs. The proof splits on the three control inputs and the five reachable
  counts; each of the forty cases is then a reduction over symbolic data words.
- **An induction over the input list** threads `step_ok` through `tick`. Nothing in it mentions
  the design's statements, so it is the shape any design with a typed model and an invariant
  would take.

### What the controls show

Each of `shiftFifoOffByOne`, `shiftFifoLateData` and `shiftFifoResetKeepsCount` is refuted:
the universally quantified statement is false, by a counterexample of two or three ticks
evaluated in the kernel.

Mutating the queue's side, measured: ungating `sReady` from `rst`, presenting the queue's last
word rather than its head, and admitting a push into a full queue that is popping each fail
`step_ok`. **Pushing before popping does not**, and cannot: `s.ready` and `m.valid` both read
the occupancy before the edge, so a push meets a full queue only when `s.ready` refused it and a
pop meets an empty one only when `m.valid` did. The harness's "pop before push" is a choice this
design never exercises.

### Trust and scope

`propext`, `Classical.choice` and `Quot.sound`, pinned below. One instance, depth four and width
eight: `tick` reduces the design at a concrete shape, and the case split enumerates `count`.
-/

namespace ShiftUnbounded

open CircuitHdl

structure Inputs where
  rst : BitVec 1
  s_valid : BitVec 1
  s_data : BitVec 8
  m_ready : BitVec 1

structure Regs where
  count : BitVec 3
  r_0 : BitVec 8
  r_1 : BitVec 8
  r_2 : BitVec 8
  r_3 : BitVec 8

structure Wires where
  m_valid : BitVec 1
  m_data : BitVec 8
  s_ready : BitVec 1
  wfire : BitVec 1
  rfire : BitVec 1
  widx : BitVec 3

def comb (i : Inputs) (r : Regs) : Wires :=
  let s_ready := ((BitVec.not i.rst) &&& (BitVec.not (BitVec.ofBool (r.count == (BitVec.ofNat 3 4)))))
  let m_valid := ((BitVec.not i.rst) &&& (BitVec.not (BitVec.ofBool (r.count == (BitVec.ofNat 3 0)))))
  let m_data := r.r_0
  let wfire := (i.s_valid &&& s_ready)
  let rfire := (m_valid &&& i.m_ready)
  let widx := (r.count - (if rfire = 1#1 then (BitVec.ofNat 3 1) else (BitVec.ofNat 3 0)))
  { m_valid := m_valid, m_data := m_data, s_ready := s_ready, wfire := wfire, rfire := rfire, widx := widx }

def next (i : Inputs) (r : Regs) : Regs :=
  let w := comb i r
  {
    count := (if i.rst = 1#1 then (BitVec.ofNat 3 0) else ((r.count + (if w.wfire = 1#1 then (BitVec.ofNat 3 1) else (BitVec.ofNat 3 0))) - (if w.rfire = 1#1 then (BitVec.ofNat 3 1) else (BitVec.ofNat 3 0)))),
    r_0 := (if i.rst = 1#1 then (BitVec.ofNat 8 0) else (if (w.wfire &&& (BitVec.ofBool (w.widx == (BitVec.ofNat 3 0)))) = 1#1 then i.s_data else (if w.rfire = 1#1 then r.r_1 else r.r_0))),
    r_1 := (if i.rst = 1#1 then (BitVec.ofNat 8 0) else (if (w.wfire &&& (BitVec.ofBool (w.widx == (BitVec.ofNat 3 1)))) = 1#1 then i.s_data else (if w.rfire = 1#1 then r.r_2 else r.r_1))),
    r_2 := (if i.rst = 1#1 then (BitVec.ofNat 8 0) else (if (w.wfire &&& (BitVec.ofBool (w.widx == (BitVec.ofNat 3 2)))) = 1#1 then i.s_data else (if w.rfire = 1#1 then r.r_3 else r.r_2))),
    r_3 := (if i.rst = 1#1 then (BitVec.ofNat 8 0) else (if (w.wfire &&& (BitVec.ofBool (w.widx == (BitVec.ofNat 3 3)))) = 1#1 then i.s_data else r.r_3)) }

def toState (c : BitVec 1) (i : Inputs) (r : Regs) (w : Wires) : State :=
  [(`clk, .sig ⟨1, c⟩),
   (`rst, .sig ⟨1, i.rst⟩),
   (`s.valid, .sig ⟨1, i.s_valid⟩),
   (`s.data, .sig ⟨8, i.s_data⟩),
   (`m.ready, .sig ⟨1, i.m_ready⟩),
   (`m.valid, .sig ⟨1, w.m_valid⟩),
   (`m.data, .sig ⟨8, w.m_data⟩),
   (`s.ready, .sig ⟨1, w.s_ready⟩),
   (`count, .sig ⟨3, r.count⟩),
   (`wfire, .sig ⟨1, w.wfire⟩),
   (`rfire, .sig ⟨1, w.rfire⟩),
   (`widx, .sig ⟨3, w.widx⟩),
   (`r, .mem [⟨8, r.r_0⟩, ⟨8, r.r_1⟩, ⟨8, r.r_2⟩, ⟨8, r.r_3⟩])]

def inputsOf (i : Inputs) : State :=
  [(`rst, .sig ⟨1, i.rst⟩),
   (`s.valid, .sig ⟨1, i.s_valid⟩),
   (`s.data, .sig ⟨8, i.s_data⟩),
   (`m.ready, .sig ⟨1, i.m_ready⟩)]


theorem tick (c : BitVec 1) (i0 i : Inputs) (r : Regs) (w : Wires) :
    (shiftFifo 4 8).stepClock `clk (toState c i0 r w) (inputsOf i) =
      .ok (toState c i (next i r) (comb i (next i r))) := by
  kernel_rfl

/-- The settle the harness reads the outputs from. -/
theorem settle_eq (c : BitVec 1) (i0 i : Inputs) (r : Regs) (w : Wires) :
    (shiftFifo 4 8).settle ((toState c i0 r w).apply (inputsOf i)) =
      .ok (toState c i r (comb i r)) := by
  kernel_rfl

theorem initState_eq :
    (shiftFifo 4 8).initState = toState 0 ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0⟩ := by
  kernel_rfl

/-! ### The queue the registers hold -/

/-- The queue the registers encode: the first `count` words, oldest at `r_0`. Agrees with
`shiftQueueAbstractionOf` by `abstraction_toState`. -/
def queueOf (r : Regs) : AbstractQueueModel :=
  { depth := 4, queue := ([r.r_0, r.r_1, r.r_2, r.r_3].map BitVec.toNat).take r.count.toNat }

/-- `count` never exceeds the depth. Three bits reach seven, so the bound is a fact about the
states the design reaches rather than about the encoding. -/
def Inv (r : Regs) : Prop := r.count.toNat ≤ 4

/-- What a testbench sees on one tick: both flags, and the data word while it is valid. -/
structure Obs where
  sReady : Bool
  mValid : Bool
  mData : Option Nat
  deriving DecidableEq, Repr

/-- The outputs read out of a settled state, by name. -/
def readObs (q : Query) : Option Obs := do
  let sr ← q.valueOf? `s.ready
  let mv ← q.valueOf? `m.valid
  let md ← q.valueOf? `m.data
  return { sReady := sr == 1, mValid := mv == 1, mData := if mv == 1 then some md else none }

/-- `readObs` over the typed model's wires. -/
def wireObs (w : Wires) : Obs :=
  { sReady := w.s_ready.toNat == 1, mValid := w.m_valid.toNat == 1,
    mData := if w.m_valid.toNat == 1 then some w.m_data.toNat else none }

/-- The outputs a queue of this depth shows: ready while it has room, valid while it holds a word,
the head as data, and both flags low under reset. -/
def qObs (i : Inputs) (q : AbstractQueueModel) : Obs :=
  let on := i.rst.toNat == 0
  { sReady := on && decide (q.queue.length < q.depth),
    mValid := on && !q.queue.isEmpty,
    mData := if on && !q.queue.isEmpty then q.queue.head? else none }

/-- One tick of the queue: reset, or pop on a completed read and then push on a completed write,
each handshake completing on the flags `qObs` shows. -/
def qStep (i : Inputs) (q : AbstractQueueModel) : AbstractQueueModel :=
  if i.rst.toNat == 1 then q.reset else
  let o := qObs i q
  let q' := if o.mValid && i.m_ready.toNat == 1 then q.popped else q
  if i.s_valid.toNat == 1 && o.sReady then q'.push i.s_data.toNat else q'

theorem bv1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  obtain ⟨⟨n, h⟩⟩ := b
  match n, h with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl
  | n + 2, h => exact absurd h (by omega)

theorem count_cases (b : BitVec 3) (h : b.toNat ≤ 4) :
    b = 0#3 ∨ b = 1#3 ∨ b = 2#3 ∨ b = 3#3 ∨ b = 4#3 := by
  obtain ⟨⟨n, hn⟩⟩ := b
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr (.inl rfl)))
  | 4, _ => exact .inr (.inr (.inr (.inr rfl)))
  | n + 5, _ => exact absurd h (by simp [BitVec.toNat])

/-- One tick of the model simulates one tick of the queue, from any state within the bound.

With the controls and `count` concrete, every `if` in `next` and `comb` is decided and what is
left moves symbolic data words between list positions, which the kernel compares directly. -/
theorem step_ok (i : Inputs) (r : Regs) (h : Inv r) :
    Inv (next i r) ∧ queueOf (next i r) = qStep i (queueOf r) ∧
      wireObs (comb i r) = qObs i (queueOf r) := by
  obtain ⟨rst, sv, sd, mr⟩ := i
  obtain ⟨cnt, a, b, c, d⟩ := r
  rcases bv1_cases rst with rfl | rfl <;> rcases bv1_cases sv with rfl | rfl <;>
    rcases bv1_cases mr with rfl | rfl <;>
    rcases count_cases cnt h with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨Nat.le_of_ble_eq_true (by kernel_rfl), by kernel_rfl, by kernel_rfl⟩

/-! ### Every input sequence -/

/-- One tick's record: the outputs read after the settle, and the abstraction after the edge. -/
abbrev Record := Option Obs × Option AbstractQueueModel

/-- Drive `m` from `σ`, one tick per input vector, recording each tick as `Record` says. A tick is
the harness's: settle with the inputs, read, then `Module.stepClock`. -/
def traceOf (m : Module) (σ : State) : List Inputs → Except EvalError (List Record)
  | [] => .ok []
  | i :: is => do
      let s ← m.settle (σ.apply (inputsOf i))
      let σ' ← m.stepClock `clk σ (inputsOf i)
      let rest ← traceOf m σ' is
      return (readObs s.query, shiftQueueAbstractionOf 4 σ'.query) :: rest

/-- The same records, from the queue alone. -/
def qTrace (q : AbstractQueueModel) : List Inputs → List Record
  | [] => []
  | i :: is => (some (qObs i q), some (qStep i q)) :: qTrace (qStep i q) is

theorem readObs_toState (c : BitVec 1) (i : Inputs) (r : Regs) (w : Wires) :
    readObs (State.query (toState c i r w)) = some (wireObs w) := by
  kernel_rfl

theorem abstraction_toState (c : BitVec 1) (i : Inputs) (r : Regs) (w : Wires) :
    shiftQueueAbstractionOf 4 (State.query (toState c i r w)) = some (queueOf r) := by
  kernel_rfl

theorem traceOf_toState (c : BitVec 1) (i0 : Inputs) (r : Regs) (w : Wires) (h : Inv r) :
    ∀ is, traceOf (shiftFifo 4 8) (toState c i0 r w) is = .ok (qTrace (queueOf r) is) := by
  intro is
  induction is generalizing i0 r w with
  | nil => rfl
  | cons i is ih =>
      obtain ⟨hinv, hqueue, hobs⟩ := step_ok i r h
      simp only [traceOf, settle_eq, tick, bind, Except.bind, pure, Except.pure,
        readObs_toState, abstraction_toState, ih i (next i r) (comb i (next i r)) hinv, qTrace,
        hobs, hqueue]

/-- From power-up, along every input sequence, the design's trace is the queue's. -/
theorem shiftFifo_refines_queue (is : List Inputs) :
    traceOf (shiftFifo 4 8) (shiftFifo 4 8).initState is =
      .ok (qTrace (AbstractQueueModel.empty 4) is) := by
  rw [initState_eq]
  exact traceOf_toState _ _ _ _ (by show (0 : Nat) ≤ 4; decide) is

/-! ### Controls

Each mutant of `CircuitHdlTest/Fifo/ShiftDesigns.lean` falsifies the statement, shown by a
counterexample the kernel evaluates. -/

/-- A trace with the abstraction reduced to its contents, where equality is decidable. -/
def view (t : Except EvalError (List Record)) : Option (List (Option Obs × Option (List Nat))) :=
  t.toOption.map (·.map fun (o, q) => (o, q.map (·.queue)))

/-- `m` departs from the queue somewhere along `cex`. -/
abbrev Departs (m : Module) (cex : List Inputs) : Prop :=
  view (traceOf m m.initState cex) ≠ view (.ok (qTrace (AbstractQueueModel.empty 4) cex))

theorem not_refines {m : Module} {cex : List Inputs} (h : Departs m cex) :
    ¬ ∀ is, traceOf m m.initState is = .ok (qTrace (AbstractQueueModel.empty 4) is) :=
  fun hall => h (congrArg view (hall cex))

-- Write, then write and read together: the word lands one slot too high and the shift loses it.
theorem offByOne_refuted :
    ¬ ∀ is, traceOf shiftFifoOffByOne shiftFifoOffByOne.initState is =
      .ok (qTrace (AbstractQueueModel.empty 4) is) :=
  not_refines (cex := [⟨0, 1, 1, 0⟩, ⟨0, 1, 2, 1⟩, ⟨0, 0, 0, 0⟩]) (by decide +kernel)

-- Write, then hold the word with `m.ready` low: the data bus shows zero under `m.valid`.
theorem lateData_refuted :
    ¬ ∀ is, traceOf shiftFifoLateData shiftFifoLateData.initState is =
      .ok (qTrace (AbstractQueueModel.empty 4) is) :=
  not_refines (cex := [⟨0, 1, 1, 0⟩, ⟨0, 0, 0, 0⟩]) (by decide +kernel)

-- Write, then reset: the queue keeps a word reset should have discarded.
theorem resetKeepsCount_refuted :
    ¬ ∀ is, traceOf shiftFifoResetKeepsCount shiftFifoResetKeepsCount.initState is =
      .ok (qTrace (AbstractQueueModel.empty 4) is) :=
  not_refines (cex := [⟨0, 1, 1, 0⟩, ⟨1, 0, 0, 0⟩]) (by decide +kernel)

/-- info: 'ShiftUnbounded.shiftFifo_refines_queue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shiftFifo_refines_queue

/-- info: 'ShiftUnbounded.offByOne_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms offByOne_refuted

end ShiftUnbounded
