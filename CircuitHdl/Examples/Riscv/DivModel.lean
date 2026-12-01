-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

/-!
What `CircuitHdl/Examples/Riscv/Div.lean`'s loop computes, proved rather than run.

Every other result about that divider is bounded: `CircuitHdlTest/Riscv/Div.lean` sweeps 212
divisions against `Veir.Data.RISCV` and the core's programs run three more. This file says what
the recurrence does at **every** width and every non-zero divisor, by induction, with nothing
compiled on the path.

### The direct route was measured and abandoned

`bv_decide` will prove an unrolled restoring divider equal to `BitVec.udiv`, and the cost is
exponential in the width:

| width | 10 | 12 | 14 | 16 |
|---|---|---|---|---|
| wall | 16 s | 30 s | 64 s | 110 s |

About 1.9x per two bits, which extrapolates to decades at 64. So the quotient of a 64-bit
divider is not a SAT problem, and the loop invariant below is not a stylistic preference.

Two things about running that experiment are worth keeping. `bv_decide`'s solver budget
defaults to ten seconds, so a width that is merely slow reports as a failure unless
`timeout` is raised -- the first sweep read "error" at 12 bits and the proof was fine. And the
first attempt returned a **spurious counterexample** because the step function returned a
*pair*: a projection cannot be pushed through an `ite` on a product, so the whole conditional
was abstracted. That is the trap `AGENTS.md` records for `Value`, reached by another route, and
the fix is to branch at the scalars.

### The invariant is the design's own trick, written down

`riscvDiv` keeps one 64-bit register for the dividend and the quotient at once, because a
quotient bit is produced exactly as a dividend bit is consumed. That sentence is the invariant:
after `k` of `w` steps,

```
num = (a % 2 ^ (w - k)) * 2 ^ k + (a / 2 ^ (w - k)) / d
rem = (a / 2 ^ (w - k)) % d
```

-- the dividend's remaining `w - k` bits sit above the `k` quotient bits produced so far, and
the remainder is the consumed prefix modulo the divisor. At `k = w` the prefix is the whole
dividend, `a % 2 ^ 0` is zero, and `num` is the quotient.

### This is a theorem about a model, not about the design

`CircuitHdl/SelectChain.lean`'s register, and the same caveat applies with the same force:
nothing here derives `DivModel.step` from `riscvDiv`. The two are written to agree and
`CircuitHdlTest/Riscv/DivModel.lean` is what notices when they stop. Deriving it is the open
half -- see that file's header for what it would take and why the divider is the one design in
the package where it looks tractable.

**The arithmetic alone is proved.** The sign fixup, the zero-divisor answers and the sequencer
that runs the loop exactly sixty-four times are not; each is a wrapper around this recurrence
and is checked by running it.

### Without Mathlib

`ring`, `split_ifs`, `conv_lhs` and `Dvd.intro` are all Mathlib and none is available, so the
proofs below use `conv => lhs`, `by_cases`, anonymous constructors and hand associativity. The
two division facts a restoring step needs -- that below twice the divisor a quotient digit is
one bit -- are stated here because core carries them only in the `Nat.div_eq_sub_div` form.
-/

namespace CircuitHdl

/-- The state a restoring divider carries between steps: the dividend on the way in and the
quotient on the way out share `num`, and `rem` is the running remainder. -/
structure DivModel where
  num : Nat
  rem : Nat
  deriving DecidableEq, Repr

namespace DivModel

/-- One restoring step at width `w` by divisor `d`, mirroring `riscvDiv`'s datapath: the
remainder shifts up and takes the dividend's next bit, the divisor is subtracted where it fits,
and the comparison's answer is the quotient bit shifted into the place the dividend vacated. -/
def step (d w : Nat) (s : DivModel) : DivModel :=
  let t := 2 * s.rem + (s.num / 2 ^ (w - 1)) % 2
  if d ≤ t then { num := (2 * s.num) % 2 ^ w + 1, rem := t - d }
           else { num := (2 * s.num) % 2 ^ w, rem := t }

/-- `k` steps. The design runs `w` of them. -/
def iterate (d w : Nat) : Nat → DivModel → DivModel
  | 0, s => s
  | k + 1, s => step d w (iterate d w k s)

/-- The state a division starts from. -/
def start (a : Nat) : DivModel := { num := a, rem := 0 }

end DivModel

/-! ### The two facts a restoring step rests on

Below twice the divisor a quotient digit is one bit, which is the whole reason a step is a
comparison and a subtraction rather than a division. -/

theorem Nat.div_of_lt_two (t d : Nat) (hd : 0 < d) (h : t < 2 * d) :
    t / d = if d ≤ t then 1 else 0 := by
  by_cases hle : d ≤ t
  · simp only [hle, if_pos]
    rw [Nat.div_eq_sub_div hd hle, Nat.div_eq_of_lt (by omega)]
  · simp only [hle, if_neg, not_false_eq_true]
    exact Nat.div_eq_of_lt (by omega)

theorem Nat.mod_of_lt_two (t d : Nat) (h : t < 2 * d) :
    t % d = if d ≤ t then t - d else t := by
  by_cases hle : d ≤ t
  · simp only [hle, if_pos]
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
  · simp only [hle, if_neg, not_false_eq_true]
    exact Nat.mod_eq_of_lt (by omega)

/-- The bit a step consumes: the top bit of the dividend still to come. -/
theorem Nat.bit_of (a m : Nat) (hm : 1 ≤ m) :
    (a % 2 ^ m) / 2 ^ (m - 1) = (a / 2 ^ (m - 1)) % 2 := by
  have hpow : 2 ^ m = 2 ^ (m - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  rw [hpow, Nat.mod_mul_right_div_self]

/-- Consuming one dividend bit, stated once and used for both halves of the state: the prefix
already divided gains a bit at the bottom, and the suffix still to come loses one at the top. -/
theorem Nat.split_bit (a m : Nat) (hm : 1 ≤ m) :
    a / 2 ^ (m - 1) = 2 * (a / 2 ^ m) + (a / 2 ^ (m - 1)) % 2
    ∧ a % 2 ^ m = ((a / 2 ^ (m - 1)) % 2) * 2 ^ (m - 1) + a % 2 ^ (m - 1) := by
  have hpow : 2 ^ m = 2 ^ (m - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  constructor
  · rw [hpow, ← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod _ 2).symm
  · have hlow : (a % 2 ^ m) % 2 ^ (m - 1) = a % 2 ^ (m - 1) :=
      Nat.mod_mod_of_dvd _ ⟨2, hpow⟩
    have h := Nat.div_add_mod (a % 2 ^ m) (2 ^ (m - 1))
    rw [Nat.bit_of a m hm, hlow, Nat.mul_comm] at h
    exact h.symm

namespace DivModel

/-- The loop invariant: after `k` of `w` steps the state holds the division of the dividend's
top `k` bits, with the bits still to come stacked above the quotient bits already produced.

This is the statement that one register can serve as dividend and quotient at once, which is
the only thing about the design that is not obvious from reading it. -/
theorem iterate_spec (d w : Nat) (hd : 0 < d) (a : Nat) (ha : a < 2 ^ w) :
    ∀ k, k ≤ w →
      iterate d w k (start a) =
        { num := (a % 2 ^ (w - k)) * 2 ^ k + (a / 2 ^ (w - k)) / d,
          rem := (a / 2 ^ (w - k)) % d } := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [iterate, start, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha]
  | succ k ih =>
      intro hk
      have hm : 1 ≤ w - k := by omega
      have hsub : w - (k + 1) = w - k - 1 := by omega
      obtain ⟨hpre, hpost⟩ := Nat.split_bit a (w - k) hm
      have hLlt : a % 2 ^ (w - k - 1) < 2 ^ (w - k - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hrlt : (a / 2 ^ (w - k)) % d < d := Nat.mod_lt _ hd
      have hblt : (a / 2 ^ (w - k - 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hpowW : (2:Nat) ^ (w - k - 1) * 2 ^ (k + 1) = 2 ^ w := by
        rw [← Nat.pow_add]; congr 1; omega
      have hAlt : a / 2 ^ (w - k) < 2 ^ k := by
        apply Nat.div_lt_of_lt_mul
        have : (2:Nat) ^ (w - k) * 2 ^ k = 2 ^ w := by rw [← Nat.pow_add]; congr 1; omega
        omega
      have hqlt : (a / 2 ^ (w - k)) / d < 2 ^ k :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hAlt
      -- the running remainder stays below the divisor, so one step yields one quotient bit
      have htlt : 2 * ((a / 2 ^ (w - k)) % d) + (a / 2 ^ (w - k - 1)) % 2 < 2 * d := by omega
      have hA' : a / 2 ^ (w - k - 1)
               = d * (2 * ((a / 2 ^ (w - k)) / d))
                 + (2 * ((a / 2 ^ (w - k)) % d) + (a / 2 ^ (w - k - 1)) % 2) := by
        have hcomm : d * (2 * ((a / 2 ^ (w - k)) / d)) = 2 * (d * ((a / 2 ^ (w - k)) / d)) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm d 2]
        rw [hpre, hcomm]
        have := Nat.div_add_mod (a / 2 ^ (w - k)) d
        omega
      -- the bit the step consumes, read out of `num`'s top end
      have hbitnum : ((a % 2 ^ (w-k)) * 2 ^ k + (a / 2 ^ (w-k)) / d) / 2 ^ (w-1)
                   = (a / 2 ^ (w-k-1)) % 2 := by
        have e1 : ((a % 2 ^ (w-k)) * 2 ^ k + (a / 2 ^ (w-k)) / d) / 2 ^ k = a % 2 ^ (w-k) := by
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
              Nat.div_eq_of_lt hqlt, Nat.zero_add]
        have e2 : (2:Nat) ^ (w-1) = 2 ^ k * 2 ^ (w-k-1) := by rw [← Nat.pow_add]; congr 1; omega
        rw [e2, ← Nat.div_div_eq_div_mul, e1, Nat.bit_of a (w-k) hm]
      -- the quotient bit and the new remainder, from the recurrence on the consumed prefix
      have hAq : (a / 2 ^ (w-k-1)) / d
               = 2 * ((a / 2 ^ (w-k)) / d)
                 + (if d ≤ 2 * ((a / 2 ^ (w-k)) % d) + (a / 2 ^ (w-k-1)) % 2 then 1 else 0) := by
        conv => lhs; rw [hA']
        rw [Nat.mul_add_div hd, Nat.div_of_lt_two _ _ hd htlt]
      have hAr : (a / 2 ^ (w-k-1)) % d
               = (if d ≤ 2 * ((a / 2 ^ (w-k)) % d) + (a / 2 ^ (w-k-1)) % 2
                  then 2 * ((a / 2 ^ (w-k)) % d) + (a / 2 ^ (w-k-1)) % 2 - d
                  else 2 * ((a / 2 ^ (w-k)) % d) + (a / 2 ^ (w-k-1)) % 2) := by
        conv => lhs; rw [hA']
        rw [Nat.mul_add_mod, Nat.mod_of_lt_two _ _ htlt]
      -- shifting `num` up drops the consumed bit off the top, which is the mask doing its work
      have hXlt : (a % 2 ^ (w-k-1)) * 2 ^ (k+1) + 2 * ((a / 2 ^ (w-k)) / d) < 2 ^ w := by
        have h1 : (a % 2 ^ (w-k-1) + 1) * 2 ^ (k+1) ≤ 2 ^ (w-k-1) * 2 ^ (k+1) :=
          Nat.mul_le_mul_right _ hLlt
        rw [hpowW, Nat.add_mul, Nat.one_mul] at h1
        have h2 : 2 * ((a / 2 ^ (w-k)) / d) < 2 ^ (k+1) := by rw [Nat.pow_succ]; omega
        omega
      have hnum : (2 * ((a % 2 ^ (w-k)) * 2 ^ k + (a / 2 ^ (w-k)) / d)) % 2 ^ w
                = (a % 2 ^ (w-k-1)) * 2 ^ (k+1) + 2 * ((a / 2 ^ (w-k)) / d) := by
        have hsplit : 2 * ((a % 2 ^ (w-k)) * 2 ^ k + (a / 2 ^ (w-k)) / d)
                    = 2 ^ w * ((a / 2 ^ (w-k-1)) % 2)
                      + ((a % 2 ^ (w-k-1)) * 2 ^ (k+1) + 2 * ((a / 2 ^ (w-k)) / d)) := by
          conv => lhs; rw [hpost]
          rw [← hpowW]
          simp [Nat.mul_add, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
          omega
        rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hXlt]
      have hmm : ∀ x : Nat, x % 2 % 2 = x % 2 := fun x => Nat.mod_mod_of_dvd x (Nat.dvd_refl 2)
      rw [iterate, ih (by omega), hsub]
      by_cases hc : d ≤ 2 * ((a / 2 ^ (w-k)) % d) + (a / 2 ^ (w-k-1)) % 2
      · simp only [step, hbitnum, hnum, hAq, hAr, hc, hmm, DivModel.mk.injEq, reduceIte, and_true]
        omega
      · simp only [step, hbitnum, hnum, hAq, hAr, hc, hmm, DivModel.mk.injEq, reduceIte, and_true]
        omega

/-- Running the loop to completion divides, at **every** width and every non-zero divisor.

This is the headline: `num` holds the quotient and `rem` the remainder, with no bound on `w`
and no enumeration of anything. -/
theorem iterate_divides (d w a : Nat) (hd : 0 < d) (ha : a < 2 ^ w) :
    iterate d w w (start a) = { num := a / d, rem := a % d } := by
  have h := iterate_spec d w hd a ha w (Nat.le_refl w)
  simpa [Nat.mod_one] using h


/-! ### The step restores, which is what lets the loop be re-entered

A restoring divider is named for this: the subtraction happens only where the divisor fits, so
the remainder comes back below the divisor and the next step may assume what this one did.
`iterate_spec` establishes it implicitly by computing `rem` as a modulus; stated separately it
is what an induction *over the hardware* needs as its carried hypothesis, since there the
remainder is a register rather than an expression. -/

theorem step_rem_lt (d w : Nat) (hd : 0 < d) (s : DivModel) (h : s.rem < d) :
    (step d w s).rem < d := by
  rw [step]
  have hb : (s.num / 2 ^ (w - 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases hc : d ≤ 2 * s.rem + (s.num / 2 ^ (w - 1)) % 2 <;> simp [hc] <;> omega

theorem iterate_rem_lt (d w : Nat) (hd : 0 < d) (s : DivModel) (h : s.rem < d) :
    ∀ k, (iterate d w k s).rem < d := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih => exact step_rem_lt d w hd _ ih

end DivModel
end CircuitHdl
