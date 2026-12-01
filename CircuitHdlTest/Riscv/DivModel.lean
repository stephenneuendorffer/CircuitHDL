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
