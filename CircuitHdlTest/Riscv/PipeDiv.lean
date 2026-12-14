-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.KernelRfl
import CircuitHdlTest.Riscv.PipeTick
import CircuitHdlTest.Riscv.DivCorrect

/-!
The five-stage core is proved to use its divider correctly, for every input stream, by the kernel.

`CircuitHdlTest/Riscv/DivCorrect.lean` states what the divider promises a parent:
`DivTick.contract` says that a division started on an idle unit, with `take` held low, raises
`done` sixty-four ticks later at the earliest and then answers `DivTick.spec` of its starting
inputs. Such a promise is useful only to a parent meeting the parent's side, and this module
proves `riscvPipelined` meets that side. The core is `CircuitHdlTest/Riscv/PipeTick.lean`'s typed model,
which `PipeTick.tick` equates with `Module.stepClock` over the design.

Three obligations are proved:

- **start**: `idle_after_advance` -- on any tick where EX advances, the divider is idle
  afterwards, so whatever enters EX finds it idle. `Owned`, preserved by every tick
  (`owned_step`) and true at power-up (`owned_init`), is the invariant making the claim hold
  without assumptions about earlier ticks.
- **hold**: `held_run` -- while EX is held, the division stays in ID/EX and every tick drives
  `take` low, which is the contract's hypothesis on the trace.
- **consume**: `core_divides` -- a division held in EX until EX next advances is held at least
  sixty-five ticks, and what EX/MEM latches when EX advances is `DivTick.spec` of the operands the
  divider saw on the first tick.

The bridge between the two models is `next_div`, `done_div` and `y_div`: the core's divider
registers after a tick are `DivTick.next` of the divider inputs the core computes, by
reduction. `divRegs_run` lifts the bridge to any input list, so the contract applies to the trace
the core drives.

What is **not** claimed: that the operands `exA` and `exB` are the right register values. They
are what forwarding supplies, and forwarding correctness is a separate invariant. Nor is the
division's arrival in ID/EX related to an instruction stream, which is the decode invariant.

Each obligation is pinned by a mutation of the typed model, measured:

- `holdD := memBusy` -- EX no longer stalls on a pending division -- falsifies `owned_step`,
  `holdD_of_pending` and `idle_after_advance`, and leaves the bridge lemmas standing.
- `divTake := ~memBusy` -- the core consumes the answer while EX is still held -- falsifies
  `take_of_hold`.
- `divIn`'s `take := divReq` falsifies `next_div`, so the bridge reads the wire the design
  actually drives.
- Dropping `Owned`'s first clause falsifies `owned_step` and `idle_after_advance`; dropping the
  second falsifies `idle_after_advance` alone.
-/

open CircuitHdl

namespace PipeDiv
open PipeTick

/-- The divider's registers, read out of the core's. -/
def divRegs (r : Regs) : DivTick.Regs :=
  ⟨r.dvu_num, r.dvu_rem, r.dvu_dvsr, r.dvu_cnt, r.dvu_busy, r.dvu_doneR, r.dvu_negQ, r.dvu_negR,
   r.dvu_byZero, r.dvu_dvnd, r.dvu_wantRem⟩
/-- The divider's inputs, as the core drives them on a tick. -/
def divIn (i : Inputs) (r : Regs) : DivTick.Inputs :=
  let w := comb i r
  ⟨i.rst, w.divReq, w.divTake, w.dvu_sgn, w.dvu_remSel, w.exA, w.exB⟩

theorem next_div (i : Inputs) (r : Regs) :
    divRegs (next i r) = DivTick.next (divIn i r) (divRegs r) := by kernel_rfl
theorem done_div (i : Inputs) (r : Regs) :
    (comb i r).divDone = (DivTick.comb (divIn i r) (divRegs r)).done := by kernel_rfl
theorem y_div (i : Inputs) (r : Regs) :
    (comb i r).divY = (DivTick.comb (divIn i r) (divRegs r)).y := by kernel_rfl

/-- The divider works for the instruction in ID/EX and for nothing else: it is never both
computing and holding an answer, and whenever it is doing either, ID/EX holds a valid division. -/
def Owned (r : Regs) : Prop :=
  ¬ (r.dvu_busy = 1#1 ∧ r.dvu_doneR = 1#1) ∧
  ((r.dvu_busy = 1#1 ∨ r.dvu_doneR = 1#1) → r.de_valid = 1#1 ∧ r.de_isDiv = 1#1)

theorem nx_busy (i : Inputs) (r : Regs) : (next i r).dvu_busy =
    if i.rst = 1#1 then 0#1
    else if ((r.de_valid &&& r.de_isDiv) &&& ~~~r.dvu_busy &&& ~~~r.dvu_doneR) = 1#1 then 1#1
    else if (r.dvu_busy &&& BitVec.ofBool (r.dvu_cnt == 1#7)) = 1#1 then 0#1
    else r.dvu_busy := by kernel_rfl

theorem nx_doneR (i : Inputs) (r : Regs) : (next i r).dvu_doneR =
    if i.rst = 1#1 then 0#1
    else if (r.dvu_busy &&& BitVec.ofBool (r.dvu_cnt == 1#7)) = 1#1 then 1#1
    else if ((~~~(comb i r).memBusy &&& ~~~((r.de_valid &&& r.de_isDiv) &&& ~~~r.dvu_doneR))
        &&& r.dvu_doneR) = 1#1 then 0#1
    else r.dvu_doneR := by kernel_rfl

theorem holdD_eq (i : Inputs) (r : Regs) :
    (comb i r).holdD = (comb i r).memBusy ||| ((r.de_valid &&& r.de_isDiv) &&& ~~~r.dvu_doneR) := by
  kernel_rfl

theorem nx_de_valid (i : Inputs) (r : Regs) (h : i.rst = 0#1) (hh : (comb i r).holdD = 1#1) :
    (next i r).de_valid = r.de_valid := by
  have : (next i r).de_valid = if i.rst = 1#1 then 0#1
      else if (comb i r).holdD = 1#1 then r.de_valid
      else if ((comb i r).flushID ||| (comb i r).stall) = 1#1 then 0#1 else r.fd_valid := by
    kernel_rfl
  rw [this, h, hh]; rfl

theorem nx_de_isDiv (i : Inputs) (r : Regs) (hh : (comb i r).holdD = 1#1) :
    (next i r).de_isDiv = r.de_isDiv := by
  have : (next i r).de_isDiv = if (comb i r).holdD = 1#1 then r.de_isDiv else (comb i r).isDiv := by
    kernel_rfl
  rw [this, hh]; rfl

/-- A one-bit vector is one of two values; every case split below goes through here. -/
theorem bv1 (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := DivTick.bv1_cases b

/-- **The core keeps the divider to the instruction in EX.** `Owned` is preserved by every
tick, whatever the inputs, reset included. The proof is a case split over the seven bits the
two registers' next values read. -/
theorem owned_step (i : Inputs) (r : Regs) (h : Owned r) : Owned (next i r) := by
  have hd := holdD_eq i r
  have hv := nx_de_valid i r
  have hx := nx_de_isDiv i r
  rw [Owned, nx_busy, nx_doneR]
  generalize (comb i r).memBusy = m at hd ⊢
  generalize (comb i r).holdD = hD at hd hv hx
  generalize BitVec.ofBool (r.dvu_cnt == 1#7) = c
  obtain ⟨h1, h2⟩ := h
  rcases bv1 i.rst with hr | hr <;> rcases bv1 r.dvu_busy with hb | hb <;>
    rcases bv1 r.dvu_doneR with hdn | hdn <;> rcases bv1 r.de_valid with hva | hva <;>
    rcases bv1 r.de_isDiv with hi | hi <;> rcases bv1 m with hm | hm <;>
    rcases bv1 c with hc | hc <;>
    simp_all

/-- The core driven by one input vector per tick. -/
def runC : List Inputs → Regs → Regs
  | [], r => r
  | i :: is, r => runC is (next i r)

/-- What the divider is driven with on each of those ticks. -/
def trace : List Inputs → Regs → List DivTick.Inputs
  | [], _ => []
  | i :: is, r => divIn i r :: trace is (next i r)

theorem trace_length : ∀ (is : List Inputs) (r : Regs), (trace is r).length = is.length
  | [], _ => rfl
  | _ :: is, r => by simp [trace, trace_length is]

/-- Inside the core, the divider's registers run as `DivTick.runL` over the trace. -/
theorem divRegs_run : ∀ (is : List Inputs) (r : Regs),
    divRegs (runC is r) = DivTick.runL (trace is r) (divRegs r)
  | [], _ => rfl
  | i :: is, r => by rw [runC, trace, DivTick.runL, divRegs_run is, next_div]

theorem take_eq (i : Inputs) (r : Regs) : (divIn i r).take =
    ~~~(comb i r).memBusy &&& ~~~((r.de_valid &&& r.de_isDiv) &&& ~~~r.dvu_doneR) := by
  kernel_rfl

/-- `take` is the complement of `holdD`: the divider lets go exactly when EX advances. -/
theorem take_of_hold (i : Inputs) (r : Regs) (h : (comb i r).holdD = 1#1) :
    (divIn i r).take = 0#1 := by
  rw [take_eq]; rw [holdD_eq] at h
  generalize (comb i r).memBusy = m at h ⊢
  generalize (r.de_valid &&& r.de_isDiv) &&& ~~~r.dvu_doneR = e at h ⊢
  rcases bv1 m with rfl | rfl <;> rcases bv1 e with rfl | rfl <;> simp_all <;> decide

theorem req_eq (i : Inputs) (r : Regs) : (divIn i r).req = r.de_valid &&& r.de_isDiv := by
  kernel_rfl

theorem rst_eq (i : Inputs) (r : Regs) : (divIn i r).rst = i.rst := rfl

/-- EX held on every tick of a run: the division stays in ID/EX and the divider is never told to
let go of its answer. -/
theorem held_run : ∀ (is : List Inputs) (r : Regs), (∀ i ∈ is, i.rst = 0#1) →
    (∀ k (h : k < is.length), (comb is[k] (runC (is.take k) r)).holdD = 1#1) →
    (runC is r).de_valid = r.de_valid ∧ (runC is r).de_isDiv = r.de_isDiv ∧
      ∀ d ∈ trace is r, d.take = 0#1
  | [], _, _, _ => by simp [runC, trace]
  | i :: is, r, hr, hh => by
      have h0 : (comb i r).holdD = 1#1 := hh 0 (by simp)
      have ih := held_run is (next i r) (fun j hj => hr j (by simp [hj]))
        (fun k hk => by
          have := hh (k + 1) (by simp; omega)
          simpa only [runC, List.take_succ_cons, List.getElem_cons_succ] using this)
      refine ⟨?_, ?_, ?_⟩
      · rw [runC, ih.1, nx_de_valid i r (hr i (by simp)) h0]
      · rw [runC, ih.2.1, nx_de_isDiv i r h0]
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact take_of_hold i r h0
        · exact ih.2.2 d hd

theorem bv1_not_one (b : BitVec 1) : ~~~b = 0#1 ↔ b = 1#1 := by
  rcases bv1 b with rfl | rfl <;> decide

theorem nx_em_aluY (i : Inputs) (r : Regs) (h : (comb i r).holdD = 0#1) (hx : r.de_isDiv = 1#1) :
    (next i r).em_aluY = (DivTick.comb (divIn i r) (divRegs r)).y := by
  have e1 : (next i r).em_aluY = if (comb i r).holdD = 1#1 then r.em_aluY else (comb i r).exY := by
    kernel_rfl
  have e2 : (comb i r).exY = if r.de_isDiv = 1#1 then (comb i r).divY
      else if r.de_isCzero = 1#1 then (comb i r).czeroY else (comb i r).exAddr := by kernel_rfl
  rw [e1, h, e2, hx, y_div]; rfl

theorem holdD_of_pending (i : Inputs) (r : Regs) (hv : r.de_valid = 1#1) (hx : r.de_isDiv = 1#1)
    (hd : r.dvu_doneR = 0#1) : (comb i r).holdD = 1#1 := by
  rw [holdD_eq, hv, hx, hd]
  generalize (comb i r).memBusy = m
  rcases bv1 m with rfl | rfl <;> decide

theorem trace_rst : ∀ (is : List Inputs) (r : Regs), (∀ i ∈ is, i.rst = 0#1) →
    ∀ d ∈ trace is r, d.rst = 0#1
  | [], _, _ => by simp [trace]
  | i :: is, r, h => by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact h i (by simp)
      · exact trace_rst is (next i r) (fun j hj => h j (by simp [hj])) d hd

/-- **A division in EX is consumed correctly.** Given a division in ID/EX with the unit idle,
EX held on every tick of `pre` and advancing on `iadv`: `pre` is at least sixty-five ticks long,
and EX/MEM latches `DivTick.spec` of the divider inputs on the first tick of `pre`. -/
theorem core_divides (r : Regs) (hb : r.dvu_busy = 0#1) (hd : r.dvu_doneR = 0#1)
    (hv : r.de_valid = 1#1) (hx : r.de_isDiv = 1#1)
    (pre : List Inputs) (hne : pre ≠ []) (hr : ∀ i ∈ pre, i.rst = 0#1)
    (hheld : ∀ k (h : k < pre.length), (comb pre[k] (runC (pre.take k) r)).holdD = 1#1)
    (iadv : Inputs) (hadv : (comb iadv (runC pre r)).holdD = 0#1) :
    65 ≤ pre.length ∧
      (next iadv (runC pre r)).em_aluY = DivTick.spec (divIn (pre.head hne) r) := by
  obtain ⟨i0, rest, rfl⟩ : ∃ i0 rest, pre = i0 :: rest := ⟨pre.head hne, pre.tail, by simp⟩
  have hk := held_run (i0 :: rest) r hr hheld
  have hrun := divRegs_run (i0 :: rest) r
  simp only [trace] at hrun hk
  have hlen : (trace rest (next i0 r)).length = rest.length := trace_length _ _
  have htk : (trace rest (next i0 r)).take rest.length = trace rest (next i0 r) := by
    rw [← hlen]; exact List.take_length
  have hct := DivTick.contract (divRegs r) hb hd (divIn i0 r) (by rw [req_eq, hv, hx]; rfl)
    (trace rest (next i0 r))
    (by
      intro d hdm
      rcases List.mem_cons.mp hdm with rfl | hdm
      · exact hr i0 (by simp)
      · exact trace_rst rest (next i0 r) (fun j hj => hr j (by simp [hj])) d hdm)
  have hsv : (runC (i0 :: rest) r).de_valid = 1#1 := hk.1.trans hv
  have hsx : (runC (i0 :: rest) r).de_isDiv = 1#1 := hk.2.1.trans hx
  have h64 : 64 ≤ rest.length := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have h0 := hct.1 rest.length hlt
    rw [htk, ← hrun] at h0
    have := holdD_of_pending iadv _ hsv hsx h0
    rw [hadv] at this; exact absurd this (by decide)
  refine ⟨by simp; omega, ?_⟩
  obtain ⟨hfin, -, -⟩ := hct.2 rest.length h64 (by omega)
    (by rw [htk]; intro d hdm; exact hk.2.2 d (List.mem_cons_of_mem _ (List.mem_of_mem_drop hdm)))
  rw [htk, ← hrun] at hfin
  rw [nx_em_aluY iadv _ hadv hsx, hfin, DivTick.comb_y _ (divIn i0 r), DivTick.final_y]
  rfl

/-- After a tick on which EX advances, the divider is idle -- so the next instruction to enter
EX, division or not, finds it idle. -/
theorem idle_after_advance (i : Inputs) (r : Regs) (h : Owned r) (hrst : i.rst = 0#1)
    (hadv : (comb i r).holdD = 0#1) :
    (next i r).dvu_busy = 0#1 ∧ (next i r).dvu_doneR = 0#1 := by
  have hd := (holdD_eq i r).symm.trans hadv
  clear hadv
  rw [nx_busy, nx_doneR, hrst]
  generalize (comb i r).memBusy = m at hd ⊢
  generalize BitVec.ofBool (r.dvu_cnt == 1#7) = c
  obtain ⟨h1, h2⟩ := h
  rcases bv1 r.dvu_busy with hb | hb <;> rcases bv1 r.dvu_doneR with hdn | hdn <;>
    rcases bv1 r.de_valid with hva | hva <;> rcases bv1 r.de_isDiv with hi | hi <;>
    rcases bv1 m with hm | hm <;> rcases bv1 c with hc | hc <;> simp_all


theorem owned_run : ∀ (is : List Inputs) (r : Regs), Owned r → Owned (runC is r)
  | [], _, h => h
  | i :: is, r, h => owned_run is (next i r) (owned_step i r h)

/-- The core's registers at power-up, all zero. -/
def regs0 : Regs :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- `regs0` is the register half of the design's own `initState`, by `PipeTick.initState_eq`. -/
theorem initState_regs0 : ∃ w, riscvPipelined.initState = toState 0 ⟨0, 0, 0⟩ regs0 w :=
  ⟨_, initState_eq⟩

theorem owned_init : Owned regs0 := by unfold Owned regs0; decide

/-- Every state the core reaches from power-up satisfies `Owned`. -/
theorem owned_reachable (is : List Inputs) : Owned (runC is regs0) :=
  owned_run is regs0 owned_init

/-- info: 'PipeDiv.core_divides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms core_divides

/-- info: 'PipeDiv.idle_after_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idle_after_advance

/-- info: 'PipeDiv.owned_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owned_reachable

/-- info: 'PipeDiv.next_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms next_div

end PipeDiv
