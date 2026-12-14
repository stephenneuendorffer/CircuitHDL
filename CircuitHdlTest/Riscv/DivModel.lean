-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Plan
import CircuitHdl.Examples.Riscv.Div
import CircuitHdl.Examples.Riscv.DivModel

/-!
That the recurrence `CircuitHdl/Examples/Riscv/DivModel.lean` proves things about is the one
`riscvDiv` runs.

`DivModel.iterate_divides` is a theorem at every width and every non-zero divisor, and it is
worth exactly as much as this file: nothing derives `DivModel.step` from the design, the two
are written to agree, and the check below is what notices when they stop. That is
`CircuitHdl/SelectChain.lean`'s arrangement, and the gap it leaves is the same one.

### What closes it

`CircuitHdlTest/Riscv/DivCorrect.lean` does, and the paragraphs below are kept as the record of
the route it did not take. What it needed was one step of the design equal to one
`DivModel.step`, and then induction over the sixty-five ticks. This file reduces `Stmt.execBlockingList` over the design's own statements with `simp`,
with a `#guard` pinning `settleOrder.steps`, exactly as `CircuitHdlTest/Riscv/Alu.lean` does.
`CircuitHdlTest/Riscv/DivTick.lean` reduces `Module.stepClock` itself in the kernel instead, over
a literal state, and is the shorter route to the step.

**The divider is the one design here where that looks affordable.** `AGENTS.md` calls an
induction over `Sim.stepClock` implausible, and the reason it gives is scale -- "settle-edge-
settle over 92 statements plus two flattened ALUs". `riscvDiv` is **13 combinational statements
and eleven registers** -- the register count is pinned in `CircuitHdlTest/Riscv/Div.lean`, since
`Module.regs` is the whole declaration table and holds the wires too -- so the step case is a
fraction of what the ALU already reduces.

Three further pieces remained after that: the sign fixup, the zero-divisor answers, and that
the sequencer runs the loop exactly sixty-four times and then holds. `DivCorrect.lean` proves
all three.

### What the vectors are chosen for

The corners that distinguish a correct divider from a plausible one, and they are not the
corners `CircuitHdlTest/Riscv/Div.lean` needs: that file checks the design against RISC-V, so
its set is about signedness and zero. This file checks the *model* against the design on the
unsigned core alone, so its set is about the recurrence -- above all **divisors above `2 ^ 63`**,
which is where the running remainder needs its sixty-fifth bit and where a 64-bit remainder
would be the only thing wrong.
-/

namespace CircuitHdl

open Lean

/-! ### Driving the design

The unsigned core only: `sgn` low, so the sign fixup is out of the comparison, and the zero
divisor is excluded because the design answers it from an explicit case rather than from the
loop. Both are the design's wrappers and `CircuitHdlTest/Riscv/Div.lean` covers them. -/

/-- Run one unsigned division on `riscvDiv` and read the result, or `none` if `done` never
arrives. `remSel` picks the remainder over the quotient. -/
private def hwDiv (s : Sim) (a b : BitVec 64) (remSel : Nat) : Option Nat := Id.run do
  let vec (rst req : Nat) : State :=
    [ (`rst, Value.ofNat 1 rst), (`req, Value.ofNat 1 req), (`take, Value.ofNat 1 0),
      (`sgn, Value.ofNat 1 0), (`remSel, Value.ofNat 1 remSel),
      (`a, Value.ofNat 64 a.toNat), (`b, Value.ofNat 64 b.toNat) ]
  let mut st := s.stepClock `clk s.init (vec 1 0)
  for _ in [0:120] do
    st := s.stepClock `clk st (vec 0 1)
    if !s.ok st then return none
    if (s.query st).valueOf? `done == some 1 then return (s.query st).valueOf? `y
  return none

private def minInt : BitVec 64 := (1#64) <<< 63

/-- Operand pairs chosen for the recurrence rather than for the instruction set. The last four
carry divisors above `2 ^ 63`, which is the class that needs the sixty-fifth remainder bit. -/
private def pairs : List (BitVec 64 × BitVec 64) :=
  [ (7, 2), (100, 7), (1, 1), (0, 5), (14, 7), (2, 3), (12345678901234, 98765),
    (minInt, 1), (minInt, 3), ((2:BitVec 64) ^ 63 - 1, 3),
    (minInt, minInt), (-1, minInt), (-1, -2), (-2, -1) ]

/-! ### The design is well formed, and small

The statement count is the number this file's header rests on: it is what makes an induction
over the step case a different proposition here than for a core. -/

#guard (Module.check riscvDiv).isOk
#guard riscvDiv.settleOrder.unresolved = []
#guard ((riscvDiv.body.filter (!Process.isSequential ·)).flatMap Process.body).length = 13

/-! ### The cheap half of the machinery for closing the gap

The statement lists a symbolic proof would reduce through, derived from the design rather than
transcribed, with the `#guard` that fires if the design's source order stops being its
dependency order. This is `aluSteps` in `CircuitHdlTest/Riscv/Alu.lean` and `riscvSteps` in
`CircuitHdlTest/Riscv.lean`; as there, **nothing uses these yet**.

A tick is `settle`, then the edge, then `settle`, so a divider needs both lists where the ALU
needed one -- there is no machinery anywhere in the package for reducing a clocked edge
symbolically, and that is the first thing closing the gap would have to write.

**The two layers are coupled, which is the finding worth having before attempting it.** The
design computes `t` from `rem[63:0]`, dropping the sixty-fifth bit, where `DivModel.step` has
an unbounded `2 * rem`. Those agree exactly when `rem < 2 ^ 64`, which holds because
`rem < d` -- the loop invariant. So one tick equals one `DivModel.step` only on *reachable*
states, and the step equality cannot be stated as a standalone lemma: the induction has to
carry the invariant alongside it. That is ordinary for hardware, and it means the work is one
induction rather than two results composed. -/

def divSteps : List Stmt :=
  ((riscvDiv.body.filter (!Process.isSequential ·)).map Process.body).flatten

def divEdge : List Stmt :=
  ((riscvDiv.body.filter Process.isSequential).map Process.body).flatten

-- The sort leaves the divider's source order alone, as it does the ALU's, so a proof may
-- reduce `Stmt.execBlockingList` over `divSteps` rather than through `Module.settle` -- which
-- is stuck in the kernel on the `Std.HashMap` in `SettleOrder.of`.
#guard toString (repr riscvDiv.settleOrder.steps) = toString (repr divSteps)

-- The list is what a theorem reduces; `Module.settle` is what the design *means* -- every wire ⊥
-- when a settle starts, the blocks run to a fixed point. `Module.settlesAs` checks the two agree
-- under arbitrary inputs, from two seeds of the wires so that a statement missing from the list
-- is visible whatever it computes, and `Module.check` is what makes one pass in dependency order
-- reach the fixed point in general. Without this the theorems would be about a list and not about
-- the design.
#guard
  let σ := riscvDiv.initState.apply [(`req, .sig (Value.ofNat 1 1)), (`sgn, .sig (Value.ofNat 1 1)),
    (`a, .sig (Value.ofNat 64 1000)), (`b, .sig (Value.ofNat 64 7))]
  riscvDiv.settlesAs σ divSteps
#guard divSteps.length = 13
#guard divEdge.length = 11

/-! ### One tick of the design, reduced symbolically

**This is the first clocked edge reduced in the package.** `CircuitHdlTest/Riscv/Alu.lean`
reduces a combinational settle and stops there, because an ALU has no edge; a divider is
nothing but one. The two theorems below give `num` and `rem` after `settle` and the edge, in
terms of their values before, for an *arbitrary* state satisfying `DivOn` -- so they are the
design's transition function, derived rather than transcribed.

Two things made it work and neither is obvious from the ALU's version. `divSteps` is a
`List.filter` where `aluSteps` is a plain `map`, so `List.filter_cons`, `List.filter_nil` and
`Process.isSequential` have to join the first `simp only` or the statement list never becomes
literal. And the same three have to join the *second* one as well, since the recursion through
`Stmt.execBlockingList` ends on a `filter` of `[]` that the first pass leaves untouched.

Measured serially under `taskset -c 12`: **47.2 s** for this module and 8.6 s for the model,
against the ~12.2 s import floor, so the two reductions are about 35 s between them. Inside the
per-module budget with room, which is the thing a symbolic proof here was never going to have
on a core.

What remains between these and `DivModel.step` is the bridge from `BitVec` to `Nat` --
`(num[62:0] ++ ofBool g).toNat = (2 * num.toNat) % 2 ^ 64 + g`, and a subtraction that does not
wrap because `rem < dvsr`. That last is the coupling this file's header describes: the bridge
needs the invariant, so it belongs to the induction rather than in front of it. -/

/-- The value a restoring step compares and subtracts: the remainder shifted up, taking the
dividend's next bit. `riscvDiv` spells it `{rem[63:0], num[63]}`. -/
def divT (numv : BitVec 64) (remv : BitVec 65) : BitVec 65 :=
  BitVec.extractLsb 63 0 remv ++ BitVec.extractLsb 63 63 numv

/-- Every signal `riscvDiv`'s combinational block reads, and the width of every wire it writes.
`AluOn`'s shape: a read gets its value, a written wire gets only its width. -/
structure DivOn (σ : State) (rstv reqv takev sgnv remSelv : BitVec 1) (av bv : BitVec 64)
    (numv : BitVec 64) (remv dvsrv : BitVec 65) (cntv : BitVec 7)
    (busyv donev negQv negRv byZv wantRv : BitVec 1) (dvndv : BitVec 64) : Prop where
  rst : σ.get? `rst = .ok (Value.mk 1 rstv)
  req : σ.get? `req = .ok (Value.mk 1 reqv)
  take : σ.get? `take = .ok (Value.mk 1 takev)
  sgn : σ.get? `sgn = .ok (Value.mk 1 sgnv)
  remSel : σ.get? `remSel = .ok (Value.mk 1 remSelv)
  a : σ.get? `a = .ok (Value.mk 64 av)
  b : σ.get? `b = .ok (Value.mk 64 bv)
  num : σ.get? `num = .ok (Value.mk 64 numv)
  rem : σ.get? `rem = .ok (Value.mk 65 remv)
  dvsr : σ.get? `dvsr = .ok (Value.mk 65 dvsrv)
  cnt : σ.get? `cnt = .ok (Value.mk 7 cntv)
  busy : σ.get? `busy = .ok (Value.mk 1 busyv)
  doneR : σ.get? `doneR = .ok (Value.mk 1 donev)
  negQ : σ.get? `negQ = .ok (Value.mk 1 negQv)
  negR : σ.get? `negR = .ok (Value.mk 1 negRv)
  byZero : σ.get? `byZero = .ok (Value.mk 1 byZv)
  wantRem : σ.get? `wantRem = .ok (Value.mk 1 wantRv)
  dvnd : σ.get? `dvnd = .ok (Value.mk 64 dvndv)
  hAneg : σ.Holds `aNeg 1
  hBneg : σ.Holds `bNeg 1
  hUa : σ.Holds `ua 64
  hUb : σ.Holds `ub 64
  hStart : σ.Holds `start 1
  hLast : σ.Holds `last 1
  hT : σ.Holds `t 65
  hGe : σ.Holds `ge 1
  hQbit : σ.Holds `qbit 1
  hQuo : σ.Holds `quo 64
  hRmd : σ.Holds `rmd 64
  hDone : σ.Holds `done 1
  hY : σ.Holds `y 64

/-- Settle, then take the edge, then read one register. The two theorems below differ only in
which register, so the reduction is written once. -/
private abbrev afterTick (σ : State) (x : Name) : Except EvalError Value :=
  (Stmt.execBlockingList σ divSteps)
    >>= (fun s => (Stmt.execNonBlockingList s [] divEdge) >>= (·.get? x))

set_option maxHeartbeats 1000000 in
/-- `num` after one tick: the dividend's magnitude on a start, otherwise the shift that brings
in the quotient bit, otherwise held. -/
theorem div_num_next (σ : State) (rstv reqv takev sgnv remSelv : BitVec 1) (av bv : BitVec 64)
    (numv : BitVec 64) (remv dvsrv : BitVec 65) (cntv : BitVec 7)
    (busyv donev negQv negRv byZv wantRv : BitVec 1) (dvndv : BitVec 64)
    (h : DivOn σ rstv reqv takev sgnv remSelv av bv numv remv dvsrv cntv
           busyv donev negQv negRv byZv wantRv dvndv) :
    afterTick σ `num = .ok (Value.mk 64
      (if reqv &&& busyv.not &&& donev.not = 1#1 then
         (if sgnv &&& BitVec.extractLsb 63 63 av = 1#1 then 0#64 - av else av)
       else if busyv = 1#1 then
         BitVec.extractLsb 62 0 numv ++ BitVec.ofBool (dvsrv.ule (divT numv remv))
       else numv)) := by
  obtain ⟨hrst, hreq, htake, hsgn, hremSel, ha, hb, hnum, hrem, hdvsr, hcnt, hbusy, hdone,
          hnegQ, hnegR, hbyZ, hwantR, hdvnd, g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := h
  simp only [afterTick, divSteps, divEdge, riscvDiv, Module.ofItems, Item.processes,
             Item.processes.comb, List.map_cons, List.map_nil, List.flatten_cons,
             List.flatten_nil, List.nil_append, List.cons_append, List.append_nil,
             List.isEmpty_cons, Bool.false_eq_true, ite_false,
             List.filter_cons, List.filter_nil, Process.isSequential,
             Bool.not_true, Bool.not_false, decide_true, decide_false, ite_true]
  simp +decide only [Stmt.execBlockingList, Stmt.execBlocking, Stmt.execNonBlockingList,
             Stmt.execNonBlocking, Expr.eval, Except.bind_ok, Value.atWidth_mk, Value.ite_mk,
             operands, BinOp.apply, CmpOp.apply, ShiftOp.apply, Value.ofNat,
             State.get?_set_self, State.get?_set_ne, State.setChecked_of_holds,
             State.Holds_set_ne, ne_eq, ite_true, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
             List.filter_nil, List.map_nil, List.flatten_nil, divT,
             hrst, hreq, htake, hsgn, hremSel, ha, hb, hnum, hrem, hdvsr, hcnt, hbusy, hdone,
             hnegQ, hnegR, hbyZ, hwantR, hdvnd, g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13]

set_option maxHeartbeats 1000000 in
/-- `rem` after one tick: cleared on a start, otherwise the restoring subtraction, otherwise
held. This is the half the model's unbounded `2 * rem` has to be reconciled with. -/
theorem div_rem_next (σ : State) (rstv reqv takev sgnv remSelv : BitVec 1) (av bv : BitVec 64)
    (numv : BitVec 64) (remv dvsrv : BitVec 65) (cntv : BitVec 7)
    (busyv donev negQv negRv byZv wantRv : BitVec 1) (dvndv : BitVec 64)
    (h : DivOn σ rstv reqv takev sgnv remSelv av bv numv remv dvsrv cntv
           busyv donev negQv negRv byZv wantRv dvndv) :
    afterTick σ `rem = .ok (Value.mk 65
      (if reqv &&& busyv.not &&& donev.not = 1#1 then 0#65
       else if busyv = 1#1 then
         (if BitVec.ofBool (dvsrv.ule (divT numv remv)) = 1#1
          then divT numv remv - dvsrv else divT numv remv)
       else remv)) := by
  obtain ⟨hrst, hreq, htake, hsgn, hremSel, ha, hb, hnum, hrem, hdvsr, hcnt, hbusy, hdone,
          hnegQ, hnegR, hbyZ, hwantR, hdvnd, g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := h
  simp only [afterTick, divSteps, divEdge, riscvDiv, Module.ofItems, Item.processes,
             Item.processes.comb, List.map_cons, List.map_nil, List.flatten_cons,
             List.flatten_nil, List.nil_append, List.cons_append, List.append_nil,
             List.isEmpty_cons, Bool.false_eq_true, ite_false,
             List.filter_cons, List.filter_nil, Process.isSequential,
             Bool.not_true, Bool.not_false, decide_true, decide_false, ite_true]
  simp +decide only [Stmt.execBlockingList, Stmt.execBlocking, Stmt.execNonBlockingList,
             Stmt.execNonBlocking, Expr.eval, Except.bind_ok, Value.atWidth_mk, Value.ite_mk,
             operands, BinOp.apply, CmpOp.apply, ShiftOp.apply, Value.ofNat,
             State.get?_set_self, State.get?_set_ne, State.setChecked_of_holds,
             State.Holds_set_ne, ne_eq, ite_true, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
             List.filter_nil, List.map_nil, List.flatten_nil, divT,
             hrst, hreq, htake, hsgn, hremSel, ha, hb, hnum, hrem, hdvsr, hcnt, hbusy, hdone,
             hnegQ, hnegR, hbyZ, hwantR, hdvnd, g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13]
  rfl


set_option maxHeartbeats 1000000 in
/-- The hypotheses are inhabited, so the two theorems above are not vacuously true. This is
`aluOn_initState`'s role, and the design's own power-up state is the witness.

**The version an induction would want does not elaborate.** `aluOn_initState` drives its three
reads with arbitrary values through `initState.apply`, and the same shape here -- eighteen
reads, of which eleven are registers -- **exceeds 2,000,000 heartbeats**, ten times the
default. The cost is `State.apply` folding eighteen entries over a twenty-two entry state and
then thirty-one field proofs each reducing that fold by `whnf`. An induction has to re-enter
the step lemma at whatever state the previous tick left, so it needs the arbitrary version;
getting one will mean giving the state as a literal rather than computing it from the module. -/
theorem divOn_initState :
    DivOn riscvDiv.initState 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 :=
  { rst := rfl, req := rfl, take := rfl, sgn := rfl, remSel := rfl, a := rfl, b := rfl, num := rfl, rem := rfl, dvsr := rfl, cnt := rfl, busy := rfl, doneR := rfl, negQ := rfl, negR := rfl, byZero := rfl, wantRem := rfl, dvnd := rfl
    hAneg := ⟨_, rfl⟩, hBneg := ⟨_, rfl⟩, hUa := ⟨_, rfl⟩, hUb := ⟨_, rfl⟩, hStart := ⟨_, rfl⟩, hLast := ⟨_, rfl⟩, hT := ⟨_, rfl⟩, hGe := ⟨_, rfl⟩, hQbit := ⟨_, rfl⟩, hQuo := ⟨_, rfl⟩, hRmd := ⟨_, rfl⟩, hDone := ⟨_, rfl⟩, hY := ⟨_, rfl⟩ }

/-! ### The bridge from the design's `BitVec` to the model's `Nat`

Four facts, none of them about division. `BitVec.toNat_append` gives `|||`, which `omega`
cannot read, so the first restates it as arithmetic -- sound because the low part is bounded by
construction, which is `Nat.two_pow_add_eq_or_of_lt`. The rest follow.

`toNat_sub_of_le` is where the coupling bites: the design subtracts unconditionally in one arm
of a multiplexer, and that subtraction is only the model's `t - d` because the arm is guarded
by the comparison. A wrapping subtraction would be a different function. -/

theorem toNat_append_eq {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm x.toNat (2 ^ n),
      Nat.two_pow_add_eq_or_of_lt y.isLt]

theorem toNat_sub_of_le {n : Nat} (x y : BitVec n) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have hx := x.isLt
  have : 2 ^ n - y.toNat + x.toNat = 2 ^ n + (x.toNat - y.toNat) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- The design's `t`, in arithmetic. The `% 2 ^ 64` is the sixty-fifth bit the design drops by
slicing, and is what the invariant later discharges. -/
theorem toNat_divT (numv : BitVec 64) (remv : BitVec 65) :
    (divT numv remv).toNat = 2 * (remv.toNat % 2 ^ 64) + (numv.toNat / 2 ^ 63) % 2 := by
  rw [divT, toNat_append_eq, BitVec.extractLsb_toNat, BitVec.extractLsb_toNat]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  omega

/-- The design's shift-in of a quotient bit, in arithmetic. -/
theorem toNat_numNext (numv : BitVec 64) (g : Bool) :
    (BitVec.extractLsb 62 0 numv ++ BitVec.ofBool g).toNat
      = (2 * numv.toNat) % 2 ^ 64 + (if g then 1 else 0) := by
  have hpow : (2:Nat) ^ 64 = 2 * 2 ^ 63 := by omega
  rw [toNat_append_eq, BitVec.extractLsb_toNat, BitVec.toNat_ofBool, hpow,
      Nat.mul_mod_mul_left]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, Nat.reduceSub,
             Nat.reduceAdd, Nat.pow_one]
  cases g <;> simp <;> omega

/-! ### One tick is one `DivModel.step`

**On states the invariant admits**, which is the coupling stated as a hypothesis rather than
argued around: `m.rem < dvsrv.toNat` is what makes the design's sliced `rem[63:0]` the model's
unbounded `2 * rem`, and the divisor being below `2 ^ 64` is what the design's own
`dvsr = {0, ub}` guarantees. Neither can be dropped. -/

section
variable (numv : BitVec 64) (remv dvsrv : BitVec 65) (m : DivModel)

theorem t_matches (hnum : numv.toNat = m.num) (hrem : remv.toNat = m.rem)
    (hinv : m.rem < dvsrv.toNat) (hd : dvsrv.toNat < 2 ^ 64) :
    (divT numv remv).toNat = 2 * m.rem + (m.num / 2 ^ 63) % 2 := by
  rw [toNat_divT, hnum, hrem, Nat.mod_eq_of_lt (by omega)]

/-- The quotient bit the design shifts in is the model's. -/
theorem num_step (hnum : numv.toNat = m.num) (hrem : remv.toNat = m.rem)
    (hinv : m.rem < dvsrv.toNat) (hd : dvsrv.toNat < 2 ^ 64) :
    (BitVec.extractLsb 62 0 numv ++ BitVec.ofBool (dvsrv.ule (divT numv remv))).toNat
      = (DivModel.step dvsrv.toNat 64 m).num := by
  have ht := t_matches numv remv dvsrv m hnum hrem hinv hd
  have hge : dvsrv.ule (divT numv remv)
           = decide (dvsrv.toNat ≤ 2 * m.rem + (m.num / 2 ^ 63) % 2) := by
    show decide _ = _
    rw [ht]
  rw [toNat_numNext, hge, hnum, DivModel.step]
  by_cases hc : dvsrv.toNat ≤ 2 * m.rem + (m.num / 2 ^ 63) % 2 <;> simp [hc]

/-- The restoring subtraction the design performs is the model's. -/
theorem rem_step (hnum : numv.toNat = m.num) (hrem : remv.toNat = m.rem)
    (hinv : m.rem < dvsrv.toNat) (hd : dvsrv.toNat < 2 ^ 64) :
    (if BitVec.ofBool (dvsrv.ule (divT numv remv)) = 1#1
     then divT numv remv - dvsrv else divT numv remv).toNat
      = (DivModel.step dvsrv.toNat 64 m).rem := by
  have ht := t_matches numv remv dvsrv m hnum hrem hinv hd
  have hge : dvsrv.ule (divT numv remv) = decide (dvsrv.toNat ≤ (divT numv remv).toNat) := rfl
  rw [DivModel.step]
  simp only [Nat.reduceSub]
  rw [← ht, hge]
  by_cases hc : dvsrv.toNat ≤ (divT numv remv).toNat
  · simp [hc, toNat_sub_of_le _ _ hc]
  · simp [hc]

end

/-! ### The two joined: one tick of `riscvDiv` is one `DivModel.step`

The transition theorems give the design's next register as a `BitVec`; the bridge says what
that `BitVec` is as a number. Composing them is a rewrite, and the result is the statement the
induction will step with -- **for the iterating phase only**, which is the hypothesis pair
`hns` and `hbusy`: the design also has a load phase and a hold phase, and the model's
`iterate` describes neither.

What stands between this and `DivModel.iterate_divides` applied to `riscvDiv` is the induction
itself, which needs two things this file does not have: the arbitrary-value witness
`divOn_initState` cannot afford, and the preservation of `m.rem < dvsrv.toNat` across a step,
so the hypothesis is available again at the next one. -/

theorem div_tick_num (σ : State) (rstv reqv takev sgnv remSelv : BitVec 1) (av bv : BitVec 64)
    (numv : BitVec 64) (remv dvsrv : BitVec 65) (cntv : BitVec 7)
    (busyv donev negQv negRv byZv wantRv : BitVec 1) (dvndv : BitVec 64) (m : DivModel)
    (h : DivOn σ rstv reqv takev sgnv remSelv av bv numv remv dvsrv cntv
           busyv donev negQv negRv byZv wantRv dvndv)
    (hns : ¬ (reqv &&& busyv.not &&& donev.not = 1#1)) (hbusy : busyv = 1#1)
    (hnum : numv.toNat = m.num) (hrem : remv.toNat = m.rem)
    (hinv : m.rem < dvsrv.toNat) (hd : dvsrv.toNat < 2 ^ 64) :
    ∃ v : BitVec 64, afterTick σ `num = .ok (Value.mk 64 v)
                   ∧ v.toNat = (DivModel.step dvsrv.toNat 64 m).num := by
  refine ⟨_, div_num_next σ rstv reqv takev sgnv remSelv av bv numv remv dvsrv cntv
            busyv donev negQv negRv byZv wantRv dvndv h, ?_⟩
  rw [if_neg hns, if_pos hbusy]
  exact num_step numv remv dvsrv m hnum hrem hinv hd

theorem div_tick_rem (σ : State) (rstv reqv takev sgnv remSelv : BitVec 1) (av bv : BitVec 64)
    (numv : BitVec 64) (remv dvsrv : BitVec 65) (cntv : BitVec 7)
    (busyv donev negQv negRv byZv wantRv : BitVec 1) (dvndv : BitVec 64) (m : DivModel)
    (h : DivOn σ rstv reqv takev sgnv remSelv av bv numv remv dvsrv cntv
           busyv donev negQv negRv byZv wantRv dvndv)
    (hns : ¬ (reqv &&& busyv.not &&& donev.not = 1#1)) (hbusy : busyv = 1#1)
    (hnum : numv.toNat = m.num) (hrem : remv.toNat = m.rem)
    (hinv : m.rem < dvsrv.toNat) (hd : dvsrv.toNat < 2 ^ 64) :
    ∃ v : BitVec 65, afterTick σ `rem = .ok (Value.mk 65 v)
                   ∧ v.toNat = (DivModel.step dvsrv.toNat 64 m).rem := by
  refine ⟨_, div_rem_next σ rstv reqv takev sgnv remSelv av bv numv remv dvsrv cntv
            busyv donev negQv negRv byZv wantRv dvndv h, ?_⟩
  rw [if_neg hns, if_pos hbusy]
  exact rem_step numv remv dvsrv m hnum hrem hinv hd

/-! ### The induction, over the hardware's own recurrence

`hwStep` is the pair of expressions `div_num_next` and `div_rem_next` say the design computes
each tick, lifted out of `State` so that sixty-four of them can be composed. `hw_divides` is
the result: run from the state `start` loads, the design's recurrence yields the quotient and
the remainder, for every dividend and every non-zero divisor.

**The induction is over `hwStep` rather than over `Sim.stepClock`, and that is the whole
trick.** Threading `State` through sixty-four ticks needs a lemma saying the post-tick state
satisfies `DivOn` again -- and `divOn_initState`'s note records what that costs. Lifting the
recurrence out first leaves the `State` reasoning at one tick, where it is already done.

What separated this from `riscvDiv` itself, on this route, was **one named lemma**: that a
state satisfying `DivOn` still satisfies it after a tick, with the registers advanced by
`hwStep`. `CircuitHdlTest/Riscv/DivCorrect.lean` goes around it, through
`CircuitHdlTest/Riscv/DivTick.lean`, and uses `hw_divides` unchanged.

### What that lemma costs, measured rather than guessed

Three attempts, and the useful one was the diagnostic rather than any of them.

A tick reduced as `settle`, edge, `settle` exceeds **4,000,000 heartbeats**. A settle writes
only wires, so `DivOn` -- which wants *values* for registers and only *widths* for wires --
already holds of the post-**edge** state, and the trailing settle of one tick is the leading
settle of the next. Taking the step as `edge` after `settle` is an equality rather than a
weakening, and it clears that wall: with the thirty-one `DivOn` fields stubbed out, the
reduction completes in **32 s with no errors**, so it is both affordable and right.

**The fields are the whole cost, and `State.apply` is why.** The post-tick state is
`(settle chain).apply (pending chain)`: thirteen wire `set`s on `σ`, then `apply` of eleven
register `set`s rooted at `[]`. `get?` cannot pass the `apply`, so every field stalls there.

That diagnosis was made, then retracted on a misreading, then confirmed. The retraction came
from a goal dump truncated before the `.apply`, which made the term look like a plain `set`
chain; the text claiming so was committed. **Read the whole goal, or grep it for the
constructor you believe is absent** -- a `grep -c` for `.apply` would have settled it in
seconds either time.

`apply_set` is the right lemma and is proved: `σ.apply (p.set x v) = (σ.apply p).set x v`, by
`List.foldl_append`, since `setCell` appends a fresh name. **Its side condition is what
blocks.** It asks `p.any (·.1 == x) = false`, and `p` is a nest of `State.set` on `[]` rather
than a literal list, so nothing can decide it.

Unfolding `State.setCell` to force that list out is the attempt that ground for 3 m 49 s, and
the reason is worth keeping: unfolding `setCell` also hits the `σ`-rooted chain, where it
becomes a stuck `if σ.any ..` -- and once unfolded, `lookup_setCell_self` and
`lookup_setCell_ne` no longer match, so the reads that *were* working stop working too.

### How far the `apply` route got

Two lemmas let the pending reduce without touching the `σ`-rooted chain, and both are proved
kernel-only: `State.set_nil`, that `set` on `[]` is a one-element list, and
`State.set_cons_ne`, that `set` on a cons with a fresh name pushes under the head. They fire
only on a `[]`- or cons-rooted state, so `lookup_setCell_self` and `_ne` keep working on the
chain rooted at `σ` -- which is the thing unfolding `setCell` destroyed.

With those plus `State.apply`, `List.foldl_cons` and `List.foldl_nil`, **the `apply`
disappears** and the innermost pending `set` becomes a literal. The field still does not close:
exactly one `State.set` survives, the second of the eleven, applied to the literal `set_nil`
produced.

**And `set_cons_ne` fires on precisely that shape in isolation** -- `State.set [(`busy, c)]
`cnt v`, by `simp +decide only` with just the two lemmas, and by an explicit `rw` discharging
both side conditions with `decide`. In context it does not, with `+decide`, with a 4,000,000
step budget, and with `List.any_nil`, `List.any_cons` and `beq_iff_eq` added for the
discharger. That is the open question, and it is a question about simp's discharger rather
than about the divider.

**A trap met on the way.** `State` is an abbreviation for `List (Name × Cell)`, so `σ.set x v`
resolves to `List.set` -- the index-based one -- and the error arrives as "expected Nat". Write
`State.set σ x v`. -/

/-- One tick of the design's datapath, on the register pair alone. -/
def hwStep (dvsrv : BitVec 65) (p : BitVec 64 × BitVec 65) : BitVec 64 × BitVec 65 :=
  (BitVec.extractLsb 62 0 p.1 ++ BitVec.ofBool (dvsrv.ule (divT p.1 p.2)),
   if BitVec.ofBool (dvsrv.ule (divT p.1 p.2)) = 1#1
   then divT p.1 p.2 - dvsrv else divT p.1 p.2)

def hwIter (dvsrv : BitVec 65) : Nat → (BitVec 64 × BitVec 65) → BitVec 64 × BitVec 65
  | 0, p => p
  | k + 1, p => hwStep dvsrv (hwIter dvsrv k p)

/-- The hardware's recurrence tracks the model's, carrying `rem < dvsr` as the induction
hypothesis -- the one fact the bridge needs and the design does not state. -/
theorem hwIter_matches (dvsrv : BitVec 65) (hd : dvsrv.toNat < 2 ^ 64) (hd0 : 0 < dvsrv.toNat)
    (numv : BitVec 64) (remv : BitVec 65) (m : DivModel)
    (hnum : numv.toNat = m.num) (hrem : remv.toNat = m.rem) (hinv : m.rem < dvsrv.toNat) :
    ∀ k, (hwIter dvsrv k (numv, remv)).1.toNat = (DivModel.iterate dvsrv.toNat 64 k m).num
       ∧ (hwIter dvsrv k (numv, remv)).2.toNat = (DivModel.iterate dvsrv.toNat 64 k m).rem := by
  intro k
  induction k with
  | zero => exact ⟨hnum, hrem⟩
  | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hpres : (DivModel.iterate dvsrv.toNat 64 k m).rem < dvsrv.toNat :=
        DivModel.iterate_rem_lt dvsrv.toNat 64 hd0 m hinv k
      exact ⟨num_step _ _ _ _ ih1 ih2 hpres hd, rem_step _ _ _ _ ih1 ih2 hpres hd⟩

/-- **The divider's datapath divides.** Sixty-four iterations of the design's own recurrence,
from the state a start loads -- `num` the dividend, `rem` cleared, `dvsr` the divisor widened
to sixty-five bits -- give the quotient and the remainder, for every 64-bit dividend and every
non-zero divisor. -/
theorem hw_divides (ua ub : BitVec 64) (hub : 0 < ub.toNat) :
    (hwIter ((0#1) ++ ub) 64 (ua, 0)).1.toNat = ua.toNat / ub.toNat
  ∧ (hwIter ((0#1) ++ ub) 64 (ua, 0)).2.toNat = ua.toNat % ub.toNat := by
  have hdv : ((0#1) ++ ub).toNat = ub.toNat := by
    rw [toNat_append_eq]; simp
  have h := hwIter_matches ((0#1) ++ ub) (by rw [hdv]; exact ub.isLt) (by rw [hdv]; exact hub)
              ua 0 (DivModel.start ua.toNat) rfl (by simp [DivModel.start])
              (by simp [DivModel.start]; rw [hdv]; exact hub) 64
  rw [hdv] at h
  rw [DivModel.iterate_divides ub.toNat 64 ua.toNat hub ua.isLt] at h
  exact h

/-! ### The model against the design -/

private def report : String :=
  let s := Module.fastSim riscvDiv
  let bad := pairs.countP fun (a, b) =>
    let m := DivModel.iterate b.toNat 64 64 (DivModel.start a.toNat)
    !(hwDiv s a b 0 == some m.num && hwDiv s a b 1 == some m.rem)
  -- The model's own answer is the specification, so agreeing with it *and* being a theorem
  -- about division is what makes the pair worth more than either alone.
  let spec := pairs.countP fun (a, b) =>
    let m := DivModel.iterate b.toNat 64 64 (DivModel.start a.toNat)
    !(m.num == a.toNat / b.toNat && m.rem == a.toNat % b.toNat)
  s!"model vs riscvDiv: {if bad == 0 then "ok" else toString bad ++ " wrong"} \
({pairs.length} unsigned pairs)\n\
model vs Nat division: {if spec == 0 then "ok" else toString spec ++ " wrong"} \
({pairs.length} pairs)"

/--
info: model vs riscvDiv: ok (14 unsigned pairs)
model vs Nat division: ok (14 pairs)
-/
#guard_msgs in
#eval IO.println report

/-! ### Trust

Kernel-only, pinned rather than asserted. `Classical.choice` arrives through `by_cases` on the
restoring comparison and nothing here is compiled, so there is no `_native.*` -- which puts
these two with the mesh deadlock theorem and `SelectChain.lean` rather than with the refinement
results. -/

/-- info: 'CircuitHdl.DivModel.iterate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DivModel.iterate_spec

/-- info: 'CircuitHdl.DivModel.iterate_divides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DivModel.iterate_divides

-- The design-side chain carries the same three and nothing compiled, so the whole result --
-- model, bridge, transition and induction -- sits with the mesh deadlock theorem rather than
-- with the refinement results.
/-- info: 'CircuitHdl.hw_divides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hw_divides

/-! ### The control

A proof that holds of a model nothing runs is worth nothing, and a conformance check that
cannot fail is worth less. Perturbing the model one way -- comparing with `<` where the design
compares with `≤`, which is `strictCmp` in `CircuitHdlTest/Riscv/Div.lean`'s mutation list --
has to disagree with both the design and with division. -/

private def bentStep (d w : Nat) (s : DivModel) : DivModel :=
  let t := 2 * s.rem + (s.num / 2 ^ (w - 1)) % 2
  if d < t then { num := (2 * s.num) % 2 ^ w + 1, rem := t - d }
           else { num := (2 * s.num) % 2 ^ w, rem := t }

private def bentIter (d w : Nat) : Nat → DivModel → DivModel
  | 0, s => s
  | k + 1, s => bentStep d w (bentIter d w k s)

/--
info: bent model vs riscvDiv: 5 of 14 disagree
-/
#guard_msgs in
#eval IO.println <|
  let s := Module.fastSim riscvDiv
  let bad := pairs.countP fun (a, b) =>
    let m := bentIter b.toNat 64 64 (DivModel.start a.toNat)
    !(hwDiv s a b 0 == some m.num && hwDiv s a b 1 == some m.rem)
  s!"bent model vs riscvDiv: {bad} of {pairs.length} disagree"

end CircuitHdl
