-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdlTest.Riscv.DivTick
import CircuitHdlTest.Riscv.DivModel
import Veir.Data.RISCV.Reg.Basic

/-!
`riscvDiv` computes RISC-V's `div`, `divu`, `rem` and `remu`, for every pair of operands, under
`Module.stepClock`, by the kernel.

`riscvDiv_divides` says that from power-up, with `req` high and the operands and the operation
held, `done` is low on ticks 1 to 64 and high from tick 65 on, with `y` equal to `spec` -- and
that the answer holds for as long as `take` stays low. `spec_eq_riscv` says `spec` is
`Veir.Data.RISCV`'s four functions, so the specification is the one the ALU theorems use, written
in another repository.

`contract` is the same result in the form a parent can use: inputs are a list of vectors, one per
tick, and only the first -- the one that starts the division -- is held. `done` is low for
sixty-four ticks and then high with `y = spec i0` until a tick asserts `take`, whatever `req`,
the operands and the operation do meanwhile; `next_take` says the taking tick leaves the unit
idle. It is stated on the model, and `tick` carries it to the design.

### How

`CircuitHdlTest/Riscv/DivTick.lean` makes one tick of the design one `next` of a typed model, and
`CircuitHdlTest/Riscv/DivModel.lean`'s `hw_divides` says sixty-four `hwStep`s divide. What lies
between is the sequencer and the wrappers, and each is a lemma about `next` alone:

- `next_start` -- an idle unit with `req` high loads the operands' magnitudes, the signs, the
  zero test and `cnt = 64`;
- `next_busy` and `next_last` -- an iteration is one `hwStep`, and the one with `cnt = 1`
  raises `doneR` and drops `busy`;
- `next_hold` -- a finished unit holds while `take` is low;
- `final_y` -- what `y` shows in the finished state is `spec`, through the sign fixup and the
  zero-divisor case.

`run_busy` is the induction over the iterations, on the model's registers, which is where the
earlier attempt over `State` stalled: `DivOn` never has to be re-established after a tick,
because `tick` hands back a `toState` of the model's next registers and nothing else.

### What a mutation does

Each of `CircuitHdlTest/Riscv/Div.lean`'s five `DivBug`s was rendered with
`scripts/RenderModel.lean`, its `tick` proved against `riscvDivBent`, and this file's proof
re-run over it. Every one falsifies a lemma, and the lemma says where the bug is: `noRemSign` and
`noZero` fail `final_y`, `strictCmp` and `invBit` fail `next_busy` and `next_last`, and
`shortCount` fails `next_start`. `riscvDivBent .ok` through the same harness proves everything.

### Trust

`propext`, `Classical.choice` and `Quot.sound`, pinned below.
-/

namespace DivTick
open CircuitHdl


theorem bv1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  obtain ⟨⟨n, h⟩⟩ := b
  match n, h with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl
  | n + 2, h => exact absurd h (by omega)

/-- The registers a start loads. -/
def loaded (i : Inputs) : Regs :=
  let w := comb i reset
  { num := w.ua, rem := 0, dvsr := 0#1 ++ w.ub, cnt := 64, busy := 1, doneR := 0,
    negQ := w.aNeg ^^^ w.bNeg, negR := w.aNeg, byZero := BitVec.ofBool (i.b == 0),
    dvnd := i.a, wantRem := i.remSel }

theorem next_start (i : Inputs) (r : Regs) (hrst : i.rst = 0) (hreq : i.req = 1)
    (hb : r.busy = 0) (hd : r.doneR = 0) : next i r = loaded i := by
  obtain ⟨rst, req, take, sgn, remSel, a, b⟩ := i
  obtain ⟨num, rem, dvsr, cnt, busy, doneR, negQ, negR, byZero, dvnd, wantRem⟩ := r
  simp only at hrst hreq hb hd
  subst hrst hreq hb hd
  simp [next, comb, loaded]

/-- An iteration: `num` and `rem` take one `hwStep`, `cnt` counts down, everything else holds. -/
theorem next_busy (i : Inputs) (r : Regs) (hrst : i.rst = 0) (hb : r.busy = 1) (hd : r.doneR = 0)
    (hc : r.cnt ≠ 1) :
    next i r = { r with num := (hwStep r.dvsr (r.num, r.rem)).1,
                        rem := (hwStep r.dvsr (r.num, r.rem)).2, cnt := r.cnt - 1 } := by
  obtain ⟨rst, req, take, sgn, remSel, a, b⟩ := i
  obtain ⟨num, rem, dvsr, cnt, busy, doneR, negQ, negR, byZero, dvnd, wantRem⟩ := r
  simp only at hrst hb hd hc
  subst hrst hb hd
  have : (cnt == 1#7) = false := by simpa using hc
  simp [next, comb, hwStep, divT, this]
  rfl

/-- The sixty-fourth iteration: `done` rises and the unit goes idle. -/
theorem next_last (i : Inputs) (r : Regs) (hrst : i.rst = 0) (hb : r.busy = 1) (hd : r.doneR = 0)
    (hc : r.cnt = 1) :
    next i r = { r with num := (hwStep r.dvsr (r.num, r.rem)).1,
                        rem := (hwStep r.dvsr (r.num, r.rem)).2, cnt := 0, busy := 0,
                        doneR := 1 } := by
  obtain ⟨rst, req, take, sgn, remSel, a, b⟩ := i
  obtain ⟨num, rem, dvsr, cnt, busy, doneR, negQ, negR, byZero, dvnd, wantRem⟩ := r
  simp only at hrst hb hd hc
  subst hrst hb hd hc
  simp [next, comb, hwStep, divT]
  rfl

/-- A finished division holds until it is taken. -/
theorem next_hold (i : Inputs) (r : Regs) (hrst : i.rst = 0) (htake : i.take = 0)
    (hb : r.busy = 0) (hd : r.doneR = 1) : next i r = r := by
  obtain ⟨rst, req, take, sgn, remSel, a, b⟩ := i
  obtain ⟨num, rem, dvsr, cnt, busy, doneR, negQ, negR, byZero, dvnd, wantRem⟩ := r
  simp only at hrst htake hb hd
  subst hrst htake hb hd
  simp [next, comb]

/-- `n` ticks of the model with the inputs held. -/
def run (i : Inputs) : Nat → Regs → Regs
  | 0, r => r
  | n + 1, r => run i n (next i r)

theorem hwIter_succ' (d : BitVec 65) (p : BitVec 64 × BitVec 65) :
    ∀ k, hwIter d (k + 1) p = hwIter d k (hwStep d p) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [hwIter] at ih ⊢; rw [ih]

/-- From `cnt = k + 1` mid-division, `k + 1` ticks finish it. -/
theorem run_busy (i : Inputs) (hrst : i.rst = 0) :
    ∀ k (r : Regs), r.busy = 1 → r.doneR = 0 → r.cnt.toNat = k + 1 →
      run i (k + 1) r =
        { r with num := (hwIter r.dvsr (k + 1) (r.num, r.rem)).1,
                 rem := (hwIter r.dvsr (k + 1) (r.num, r.rem)).2, cnt := 0, busy := 0,
                 doneR := 1 } := by
  intro k
  induction k with
  | zero =>
      intro r hb hd hc
      have : r.cnt = 1 := BitVec.eq_of_toNat_eq (by simpa using hc)
      simp only [run, next_last i r hrst hb hd this]
      rfl
  | succ k ih =>
      intro r hb hd hc
      have hne : r.cnt ≠ 1 := fun h => by rw [h] at hc; simp at hc
      rw [run, next_busy i r hrst hb hd hne, ih _ (by exact hb) (by exact hd) (by
        show (r.cnt - 1).toNat = k + 1
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega)]
      simp only [hwIter_succ' r.dvsr (r.num, r.rem) (k + 1)]

/-- The registers sixty-five ticks after a start. -/
def final (i : Inputs) : Regs :=
  { loaded i with num := (hwIter (loaded i).dvsr 64 ((loaded i).num, 0)).1,
                  rem := (hwIter (loaded i).dvsr 64 ((loaded i).num, 0)).2, cnt := 0,
                  busy := 0, doneR := 1 }

theorem run_65 (i : Inputs) (r : Regs) (hrst : i.rst = 0) (hreq : i.req = 1)
    (hb : r.busy = 0) (hd : r.doneR = 0) : run i 65 r = final i := by
  rw [run, next_start i r hrst hreq hb hd, run_busy i hrst 63 _ rfl rfl rfl]
  rfl


/-! ### The answer

`hw_divides` gives the loop's quotient and remainder as `Nat` equations; `hw_div` and `hw_mod`
restate them as `BitVec` division and remainder. The sign fixup is then a case split on the two
operands' sign bits against `BitVec.sdiv_eq` and `BitVec.srem_eq`, and the zero divisor a case
of its own, since the loop's answer is not read there. -/

/-- What the design should answer, in `BitVec`'s own operations. -/
def spec (i : Inputs) : BitVec 64 :=
  if i.remSel = 1#1 then (if i.sgn = 1#1 then i.a.srem i.b else i.a.umod i.b)
  else if i.b = 0 then -1 else (if i.sgn = 1#1 then i.a.sdiv i.b else i.a.udiv i.b)

theorem msb_slice (x : BitVec 64) : BitVec.extractLsb 63 63 x = BitVec.ofBool x.msb := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [BitVec.extractLsb_toNat, BitVec.msb_eq_decide]
  simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofBool]
  by_cases h : 2 ^ 63 ≤ x.toNat
  · simp [h]; omega
  · simp [h]; omega

theorem neg_ne_zero_64 (x : BitVec 64) (h : x ≠ 0#64) : -x ≠ 0 := by
  intro hn; exact h (by simpa using congrArg (fun y => -y) hn)

/-- `hw_divides`, as `BitVec` operations. -/
theorem hw_udiv_umod (ua ub : BitVec 64) (hub : ub ≠ 0#64) :
    (hwIter (0#1 ++ ub) 64 (ua, 0#65)).1 = ua / ub ∧
    BitVec.extractLsb 63 0 (hwIter (0#1 ++ ub) 64 (ua, 0#65)).2 = ua % ub := by
  have hpos : 0 < ub.toNat := by
    rcases Nat.eq_zero_or_pos ub.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hub
    · exact h
  obtain ⟨hq, hr⟩ := hw_divides ua ub hpos
  change (hwIter (0#1 ++ ub) 64 (ua, 0#65)).1.toNat = _ at hq
  change (hwIter (0#1 ++ ub) 64 (ua, 0#65)).2.toNat = _ at hr
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [hq]; rw [BitVec.toNat_udiv]
  · rw [BitVec.extractLsb_toNat]; rw [BitVec.toNat_umod]
    simp only [Nat.shiftRight_zero]
    rw [hr, Nat.mod_eq_of_lt (by have := ua.isLt; have := Nat.mod_lt ua.toNat hpos; omega)]

theorem hw_div (ua ub : BitVec 64) (hub : ub ≠ 0#64) :
    (hwIter (0#1 ++ ub) 64 (ua, 0#65)).1 = ua / ub := (hw_udiv_umod ua ub hub).1

theorem hw_mod (ua ub : BitVec 64) (hub : ub ≠ 0#64) :
    BitVec.extractLsb 63 0 (hwIter (0#1 ++ ub) 64 (ua, 0#65)).2 = ua % ub :=
  (hw_udiv_umod ua ub hub).2

theorem final_y (i : Inputs) : (comb i (final i)).y = spec i := by
  obtain ⟨rst, req, take, sgn, remSel, a, b⟩ := i
  simp only [final, loaded, comb, spec, reset, msb_slice]
  by_cases hb0 : b = 0#64
  · subst hb0
    rcases bv1_cases sgn with rfl | rfl <;> rcases bv1_cases remSel with rfl | rfl <;> simp
  · have hbz : (b == 0#64) = false := by simpa using hb0
    have hnb : -b ≠ 0#64 := neg_ne_zero_64 b hb0
    rcases bv1_cases sgn with rfl | rfl <;> rcases bv1_cases remSel with rfl | rfl <;>
      cases ha : a.msb <;> cases hm : b.msb <;>
      simp [hbz, hb0, hnb, hw_div, hw_mod, BitVec.sdiv_eq, BitVec.srem_eq, ha, hm]


/-- `spec` is veir's RISC-V: `div`, `divu`, `rem` and `remu`, chosen by `sgn` and `remSel`. -/
theorem spec_eq_riscv (i : Inputs) : spec i =
    if i.remSel = 1#1 then
      (if i.sgn = 1#1 then (Veir.Data.RISCV.rem ⟨i.b⟩ ⟨i.a⟩).val
       else (Veir.Data.RISCV.remu ⟨i.b⟩ ⟨i.a⟩).val)
    else
      (if i.sgn = 1#1 then (Veir.Data.RISCV.div ⟨i.b⟩ ⟨i.a⟩).val
       else (Veir.Data.RISCV.divu ⟨i.b⟩ ⟨i.a⟩).val) := by
  simp only [spec, Veir.Data.RISCV.rem, Veir.Data.RISCV.remu, Veir.Data.RISCV.div,
    Veir.Data.RISCV.divu]
  by_cases hb : i.b = 0#64 <;> by_cases hs : i.sgn = 1#1 <;> simp [hb, hs] <;> rfl

/-! ### The design

`runSem` drives `riscvDiv` itself, and `runSem_toState` says it follows `run`, by `tick`. -/

/-- `n` ticks of `riscvDiv` under `Module.stepClock`, the inputs held at `i`. -/
def runSem (i : Inputs) : Nat → State → Except EvalError State
  | 0, σ => .ok σ
  | n + 1, σ => do runSem i n (← riscvDiv.stepClock `clk σ (inputsOf i))

theorem runSem_toState (i : Inputs) :
    ∀ n c i0 r w, runSem i (n + 1) (toState c i0 r w) =
      .ok (toState c i (run i (n + 1) r) (comb i (run i (n + 1) r))) := by
  intro n
  induction n with
  | zero => intro c i0 r w; simp only [runSem, tick, bind, Except.bind]; rfl
  | succ n ih =>
      intro c i0 r w
      simp only [runSem, tick, bind, Except.bind] at ih ⊢
      rw [ih c i0 (next i r) w]; rfl

theorem query_done (c : BitVec 1) (i : Inputs) (r : Regs) (w : Wires) :
    State.query (toState c i r w) `done = some (.sig ⟨1, w.done⟩) := by kernel_rfl

theorem query_y (c : BitVec 1) (i : Inputs) (r : Regs) (w : Wires) :
    State.query (toState c i r w) `y = some (.sig ⟨64, w.y⟩) := by kernel_rfl

/-- Mid-division, `done` stays low and the count runs down. -/
theorem run_mid (i : Inputs) (hrst : i.rst = 0) :
    ∀ n k (r : Regs), r.busy = 1 → r.doneR = 0 → r.cnt.toNat = n + k + 1 →
      (run i n r).busy = 1 ∧ (run i n r).doneR = 0 ∧ (run i n r).cnt.toNat = k + 1 := by
  intro n
  induction n with
  | zero => intro k r hb hd hc; exact ⟨hb, hd, by simpa [run] using hc⟩
  | succ n ih =>
      intro k r hb hd hc
      have hne : r.cnt ≠ 1 := fun h => by rw [h] at hc; simp at hc
      rw [run, next_busy i r hrst hb hd hne]
      exact ih k _ hb hd (by
        show (r.cnt - 1).toNat = n + k + 1
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega)

theorem run_hold (i : Inputs) (hrst : i.rst = 0) (htake : i.take = 0) :
    ∀ n, run i n (final i) = final i := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [run, next_hold i _ hrst htake rfl rfl, ih]

theorem run_add (i : Inputs) : ∀ m n r, run i (m + n) r = run i n (run i m r) := by
  intro m
  induction m with
  | zero => intro n r; simp [run]
  | succ m ih => intro n r; rw [Nat.add_right_comm, run, ih, run]

/-- **`riscvDiv` divides.** From power-up, with `req` held and the operands and operation
held, `done` is low on ticks 1 to 64 and high from tick 65, where `y` is RISC-V's answer -- and
stays so until `take`. -/
theorem riscvDiv_divides (i : Inputs) (hrst : i.rst = 0) (hreq : i.req = 1) :
    (∀ n, 1 ≤ n → n ≤ 64 → ∃ σ, runSem i n riscvDiv.initState = .ok σ ∧
        State.query σ `done = some (.sig ⟨1, 0⟩)) ∧
    (i.take = 0 → ∀ n, 65 ≤ n → ∃ σ, runSem i n riscvDiv.initState = .ok σ ∧
        State.query σ `done = some (.sig ⟨1, 1⟩) ∧
        State.query σ `y = some (.sig ⟨64, spec i⟩)) := by
  rw [initState_eq]
  refine ⟨fun n h1 h64 => ?_, fun htake n h65 => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨_, runSem_toState i m _ _ _ _, ?_⟩
    rw [query_done]
    rw [run, next_start i _ hrst hreq rfl rfl]
    have := (run_mid i hrst m (63 - m) (loaded i) rfl rfl (by simp [loaded]; omega)).2.1
    simp only [comb, this]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 64 + m + 1 := ⟨n - 65, by omega⟩
    refine ⟨_, runSem_toState i (64 + m) _ _ _ _, ?_, ?_⟩
    · rw [query_done, show 64 + m + 1 = 65 + m by omega, run_add,
        run_65 i _ hrst hreq rfl rfl, run_hold i hrst htake]
      rfl
    · rw [query_y, show 64 + m + 1 = 65 + m by omega, run_add,
        run_65 i _ hrst hreq rfl rfl, run_hold i hrst htake, final_y]

/-! ### The contract a parent can rely on

`riscvDiv_divides` holds the inputs still. A core does not: once a division starts, EX goes on
presenting whatever reaches it, and `req`, `a`, `b` and the operation are free to change. The
lemmas below run the model over an arbitrary list of input vectors instead, and `contract`
says only the starting vector reaches the answer. -/

/-- The model driven by one input vector per tick. -/
def runL : List Inputs → Regs → Regs
  | [], r => r
  | i :: is, r => runL is (next i r)

theorem runL_append (xs ys : List Inputs) (r : Regs) :
    runL (xs ++ ys) r = runL ys (runL xs r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons i xs ih => exact ih _

/-- Mid-division, inputs other than `rst` are ignored and `done` stays low. -/
theorem runL_mid : ∀ (is : List Inputs) (r : Regs), (∀ i ∈ is, i.rst = 0) →
    r.busy = 1 → r.doneR = 0 → is.length < r.cnt.toNat →
    (runL is r).busy = 1 ∧ (runL is r).doneR = 0 ∧
      (runL is r).cnt.toNat = r.cnt.toNat - is.length := by
  intro is
  induction is with
  | nil => intro r _ hb hd _; exact ⟨hb, hd, by simp [runL]⟩
  | cons i is ih =>
      intro r hr hb hd hc
      simp only [List.length_cons] at hc
      have hne : r.cnt ≠ 1 := fun h => by rw [h] at hc; simp at hc
      have hsub : (r.cnt - 1).toNat = r.cnt.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp
      have hn := next_busy i r (hr i (by simp)) hb hd hne
      have := ih (next i r) (fun j hj => hr j (by simp [hj])) (by rw [hn]; exact hb)
        (by rw [hn]; exact hd)
        (by rw [hn]; show is.length < (r.cnt - 1).toNat; rw [hsub]; omega)
      rw [runL]
      refine ⟨this.1, this.2.1, ?_⟩
      rw [this.2.2, hn]; show (r.cnt - 1).toNat - is.length = _; rw [hsub]
      simp only [List.length_cons]; omega

/-- From `cnt = n`, `n` ticks finish the division, whatever else is driven. -/
theorem runL_busy : ∀ (is : List Inputs) (r : Regs), (∀ i ∈ is, i.rst = 0) →
    r.busy = 1 → r.doneR = 0 → r.cnt.toNat = is.length → is ≠ [] →
    runL is r =
      { r with num := (hwIter r.dvsr is.length (r.num, r.rem)).1,
               rem := (hwIter r.dvsr is.length (r.num, r.rem)).2, cnt := 0, busy := 0,
               doneR := 1 } := by
  intro is
  induction is with
  | nil => intro _ _ _ _ _ h; exact absurd rfl h
  | cons i is ih =>
      intro r hr hb hd hc _
      cases is with
      | nil =>
          have : r.cnt = 1 := BitVec.eq_of_toNat_eq (by simpa using hc)
          simp only [runL, next_last i r (hr i (by simp)) hb hd this]
          rfl
      | cons j js =>
          have hne : r.cnt ≠ 1 := fun h => by rw [h] at hc; simp at hc
          rw [runL, next_busy i r (hr i (by simp)) hb hd hne,
            ih _ (fun k hk => hr k (by simp [hk])) (by exact hb) (by exact hd) (by
              show (r.cnt - 1).toNat = _
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp at hc ⊢; omega)]
              simp at hc ⊢; omega) (by simp)]
          simp only [List.length_cons, hwIter_succ' r.dvsr (r.num, r.rem) (js.length + 1)]

/-- A finished division holds while `take` is low, whatever else is driven. -/
theorem runL_hold (i0 : Inputs) : ∀ (is : List Inputs), (∀ i ∈ is, i.rst = 0 ∧ i.take = 0) →
    runL is (final i0) = final i0 := by
  intro is
  induction is with
  | nil => intro _; rfl
  | cons i is ih =>
      intro h
      rw [runL, next_hold i _ (h i (by simp)).1 (h i (by simp)).2 rfl rfl,
        ih (fun j hj => h j (by simp [hj]))]

/-- Taking a finished answer leaves the unit idle, which is a start's precondition. -/
theorem next_take (i : Inputs) (r : Regs) (hrst : i.rst = 0) (htake : i.take = 1)
    (hb : r.busy = 0) (hd : r.doneR = 1) :
    (next i r).busy = 0 ∧ (next i r).doneR = 0 := by
  obtain ⟨rst, req, take, sgn, remSel, a, b⟩ := i
  obtain ⟨num, rem, dvsr, cnt, busy, doneR, negQ, negR, byZero, dvnd, wantRem⟩ := r
  simp only at hrst htake hb hd
  subst hrst htake hb hd
  simp [next, comb]

/-- `y` reads registers only. -/
theorem comb_y (i i' : Inputs) (r : Regs) : (comb i r).y = (comb i' r).y := rfl

/-- **The divider's contract**, on the model. Start an idle unit with `i0`; drive anything with
`rst` low. Then for the first sixty-four ticks `done` is low; from tick sixty-five, for as long
as `take` has been low since, `done` is high and `y` is `spec i0`; and the tick that takes the
answer leaves the unit idle. Only `i0` enters the answer. -/
theorem contract (r : Regs) (hb : r.busy = 0) (hd : r.doneR = 0) (i0 : Inputs)
    (hreq : i0.req = 1) (rest : List Inputs) (hrst : ∀ i ∈ i0 :: rest, i.rst = 0) :
    (∀ t, t < 64 → (runL (i0 :: rest.take t) r).doneR = 0) ∧
    (∀ t, 64 ≤ t → t ≤ rest.length → (∀ i ∈ (rest.take t).drop 64, i.take = 0) →
      runL (i0 :: rest.take t) r = final i0 ∧
      (runL (i0 :: rest.take t) r).doneR = 1 ∧
      ∀ i, (comb i (runL (i0 :: rest.take t) r)).y = spec i0) := by
  have h0 : i0.rst = 0 := hrst i0 (by simp)
  have hr : ∀ i ∈ rest, i.rst = 0 := fun i hi => hrst i (by simp [hi])
  have hrt : ∀ t, ∀ i ∈ rest.take t, i.rst = 0 := fun t i hi => hr i (List.mem_of_mem_take hi)
  refine ⟨fun t ht => ?_, fun t h64 hlen hhold => ?_⟩
  · rw [runL, next_start i0 r h0 hreq hb hd]
    have hl : (rest.take t).length ≤ t := List.length_take_le _ _
    exact (runL_mid _ _ (hrt t) rfl rfl (by simp [loaded]; omega)).2.1
  · have hfin : runL (i0 :: rest.take t) r = final i0 := by
      have hsplit : rest.take t = rest.take 64 ++ (rest.take t).drop 64 := by
        have := List.take_append_drop 64 (rest.take t)
        rw [List.take_take, Nat.min_eq_left h64] at this
        exact this.symm
      rw [runL, next_start i0 r h0 hreq hb hd, hsplit, runL_append,
        runL_busy (rest.take 64) _ (hrt 64) rfl rfl
          (by simp [loaded]; omega)
          (by intro h; have := congrArg List.length h
              simp only [List.length_take, List.length_nil] at this; omega)]
      have hl : (rest.take 64).length = 64 := by simp; omega
      rw [hl]
      exact runL_hold i0 _ (fun i hi => ⟨hrt t i (List.mem_of_mem_drop hi), hhold i hi⟩)
    refine ⟨hfin, by rw [hfin]; rfl, fun i => ?_⟩
    rw [hfin, comb_y i i0, final_y]

/-- info: 'DivTick.contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contract

/-- info: 'DivTick.riscvDiv_divides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms riscvDiv_divides

/-- info: 'DivTick.spec_eq_riscv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spec_eq_riscv

end DivTick
