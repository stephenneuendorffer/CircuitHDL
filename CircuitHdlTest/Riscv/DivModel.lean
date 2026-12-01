-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import Veir

/-!
That the recurrence `CircuitHdl/Examples/Riscv/DivModel.lean` proves things about is the one
`riscvDiv` runs.

`DivModel.iterate_divides` is a theorem at every width and every non-zero divisor, and it is
worth exactly as much as this file: nothing derives `DivModel.step` from the design, the two
are written to agree, and the check below is what notices when they stop. That is
`CircuitHdl/SelectChain.lean`'s arrangement, and the gap it leaves is the same one.

### What would close it

One step of the design equal to one `DivModel.step`, and then induction over the sixty-five
ticks. The machinery exists: `Module.settle` cannot be reduced in the kernel -- `SettleOrder.of`
builds a `Std.HashMap` and `USize.size` is stuck on an `opaque` -- so a theorem reduces
`Stmt.execBlockingList` over the design's own statements with a `#guard` pinning
`settleOrder.steps`, exactly as `CircuitHdlTest/Riscv/Alu.lean` does today.

**The divider is the one design here where that looks affordable.** `AGENTS.md` calls an
induction over `Sim.stepClock` implausible, and the reason it gives is scale -- "settle-edge-
settle over 92 statements plus two flattened ALUs". `riscvDiv` is **13 combinational statements
and eleven registers** -- the register count is pinned in `CircuitHdlTest/Riscv/Div.lean`, since
`Module.regs` is the whole declaration table and holds the wires too -- so the step case is a
fraction of what the ALU already reduces.

Three further pieces would remain after that: the sign fixup, the zero-divisor answers, and
that the sequencer runs the loop exactly sixty-four times and then holds. Each is a wrapper
around the recurrence rather than part of it.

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
             Item.processes.flushPending, List.map_cons, List.map_nil, List.flatten_cons,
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
             Item.processes.flushPending, List.map_cons, List.map_nil, List.flatten_cons,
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
