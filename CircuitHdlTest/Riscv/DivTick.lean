-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.KernelRfl
import CircuitHdl.Semantics
import CircuitHdl.Examples.Riscv.Div

/-!
One clock tick of `riscvDiv`, under `Module.stepClock` and the fixed-point settle, is proved
equal to one step of a typed model, for every input and every register value, by the kernel.

The model is plain Lean over `BitVec`: `Inputs`, `Regs` and `Wires` hold one field per signal,
`comb` computes the wires as a `let` chain and `next` the registers after an edge.
`scripts/RenderModel.lean` rendered it from the design and the text below is its output, unedited.
Nothing here trusts the renderer: `tick` compares the model with the design by reduction, so a
rendering error fails the build.

`toState` lays the three structures out as the design's own `State` -- a literal list of
`(name, cell)` pairs in `initState`'s order with symbolic leaves. Over that shape every name
comparison and every width check in `Expr.eval` is between constants, so the kernel evaluates
`Module.stepClock` to the end, leaving only `BitVec` terms. `initState_eq` says the power-up state
has the shape, so `tick` applies from reset onwards.

The wires in `toState` are arbitrary on the left of `tick`: a settle reads only inputs and
registers, and `tick` holds whatever the wires held before it.

### Trust

`propext`, `Classical.choice` and `Quot.sound` alone, pinned below. `Module.settle` builds its
plan from association lists, structural sorts and bounded loops so that the kernel reduces it;
`CircuitHdl/Semantics.lean` says which structures that excludes.
-/

namespace DivTick

open CircuitHdl

structure Inputs where
  rst : BitVec 1
  req : BitVec 1
  take : BitVec 1
  sgn : BitVec 1
  remSel : BitVec 1
  a : BitVec 64
  b : BitVec 64

structure Regs where
  num : BitVec 64
  rem : BitVec 65
  dvsr : BitVec 65
  cnt : BitVec 7
  busy : BitVec 1
  doneR : BitVec 1
  negQ : BitVec 1
  negR : BitVec 1
  byZero : BitVec 1
  dvnd : BitVec 64
  wantRem : BitVec 1

structure Wires where
  done : BitVec 1
  y : BitVec 64
  aNeg : BitVec 1
  bNeg : BitVec 1
  ua : BitVec 64
  ub : BitVec 64
  start : BitVec 1
  last : BitVec 1
  t : BitVec 65
  ge : BitVec 1
  qbit : BitVec 1
  quo : BitVec 64
  rmd : BitVec 64

def comb (i : Inputs) (r : Regs) : Wires :=
  let aNeg := (i.sgn &&& (BitVec.extractLsb 63 63 i.a))
  let bNeg := (i.sgn &&& (BitVec.extractLsb 63 63 i.b))
  let ua := (if aNeg = 1#1 then ((BitVec.ofNat 64 0) - i.a) else i.a)
  let ub := (if bNeg = 1#1 then ((BitVec.ofNat 64 0) - i.b) else i.b)
  let start := ((i.req &&& (BitVec.not r.busy)) &&& (BitVec.not r.doneR))
  let last := (r.busy &&& (BitVec.ofBool (r.cnt == (BitVec.ofNat 7 1))))
  let t := ((BitVec.extractLsb 63 0 r.rem) ++ (BitVec.extractLsb 63 63 r.num))
  let ge := (BitVec.ofBool (BitVec.ule r.dvsr t))
  let qbit := ge
  let quo := (if r.negQ = 1#1 then ((BitVec.ofNat 64 0) - r.num) else r.num)
  let rmd := (if r.negR = 1#1 then ((BitVec.ofNat 64 0) - (BitVec.extractLsb 63 0 r.rem)) else (BitVec.extractLsb 63 0 r.rem))
  let done := r.doneR
  let y := (if r.wantRem = 1#1 then (if r.byZero = 1#1 then r.dvnd else rmd) else (if r.byZero = 1#1 then (BitVec.ofNat 64 18446744073709551615) else quo))
  { done := done, y := y, aNeg := aNeg, bNeg := bNeg, ua := ua, ub := ub, start := start, last := last, t := t, ge := ge, qbit := qbit, quo := quo, rmd := rmd }

def next (i : Inputs) (r : Regs) : Regs :=
  let w := comb i r
  {
    busy := (if i.rst = 1#1 then (BitVec.ofNat 1 0) else (if w.start = 1#1 then (BitVec.ofNat 1 1) else (if w.last = 1#1 then (BitVec.ofNat 1 0) else r.busy))),
    cnt := (if i.rst = 1#1 then (BitVec.ofNat 7 0) else (if w.start = 1#1 then (BitVec.ofNat 7 64) else (if r.busy = 1#1 then (r.cnt - (BitVec.ofNat 7 1)) else r.cnt))),
    doneR := (if i.rst = 1#1 then (BitVec.ofNat 1 0) else (if w.last = 1#1 then (BitVec.ofNat 1 1) else (if (i.take &&& r.doneR) = 1#1 then (BitVec.ofNat 1 0) else r.doneR))),
    num := (if w.start = 1#1 then w.ua else (if r.busy = 1#1 then ((BitVec.extractLsb 62 0 r.num) ++ w.qbit) else r.num)),
    rem := (if w.start = 1#1 then (BitVec.ofNat 65 0) else (if r.busy = 1#1 then (if w.ge = 1#1 then (w.t - r.dvsr) else w.t) else r.rem)),
    dvsr := (if w.start = 1#1 then ((BitVec.ofNat 1 0) ++ w.ub) else r.dvsr),
    negQ := (if w.start = 1#1 then (w.aNeg ^^^ w.bNeg) else r.negQ),
    negR := (if w.start = 1#1 then w.aNeg else r.negR),
    byZero := (if w.start = 1#1 then (BitVec.ofBool (i.b == (BitVec.ofNat 64 0))) else r.byZero),
    dvnd := (if w.start = 1#1 then i.a else r.dvnd),
    wantRem := (if w.start = 1#1 then i.remSel else r.wantRem) }

def toState (c : BitVec 1) (i : Inputs) (r : Regs) (w : Wires) : State :=
  [(`clk, .sig ⟨1, c⟩),
   (`rst, .sig ⟨1, i.rst⟩),
   (`req, .sig ⟨1, i.req⟩),
   (`take, .sig ⟨1, i.take⟩),
   (`sgn, .sig ⟨1, i.sgn⟩),
   (`remSel, .sig ⟨1, i.remSel⟩),
   (`a, .sig ⟨64, i.a⟩),
   (`b, .sig ⟨64, i.b⟩),
   (`done, .sig ⟨1, w.done⟩),
   (`y, .sig ⟨64, w.y⟩),
   (`num, .sig ⟨64, r.num⟩),
   (`rem, .sig ⟨65, r.rem⟩),
   (`dvsr, .sig ⟨65, r.dvsr⟩),
   (`cnt, .sig ⟨7, r.cnt⟩),
   (`busy, .sig ⟨1, r.busy⟩),
   (`doneR, .sig ⟨1, r.doneR⟩),
   (`negQ, .sig ⟨1, r.negQ⟩),
   (`negR, .sig ⟨1, r.negR⟩),
   (`byZero, .sig ⟨1, r.byZero⟩),
   (`dvnd, .sig ⟨64, r.dvnd⟩),
   (`wantRem, .sig ⟨1, r.wantRem⟩),
   (`aNeg, .sig ⟨1, w.aNeg⟩),
   (`bNeg, .sig ⟨1, w.bNeg⟩),
   (`ua, .sig ⟨64, w.ua⟩),
   (`ub, .sig ⟨64, w.ub⟩),
   (`start, .sig ⟨1, w.start⟩),
   (`last, .sig ⟨1, w.last⟩),
   (`t, .sig ⟨65, w.t⟩),
   (`ge, .sig ⟨1, w.ge⟩),
   (`qbit, .sig ⟨1, w.qbit⟩),
   (`quo, .sig ⟨64, w.quo⟩),
   (`rmd, .sig ⟨64, w.rmd⟩)]

def inputsOf (i : Inputs) : State :=
  [(`rst, .sig ⟨1, i.rst⟩),
   (`req, .sig ⟨1, i.req⟩),
   (`take, .sig ⟨1, i.take⟩),
   (`sgn, .sig ⟨1, i.sgn⟩),
   (`remSel, .sig ⟨1, i.remSel⟩),
   (`a, .sig ⟨64, i.a⟩),
   (`b, .sig ⟨64, i.b⟩)]

/-- **One tick of `riscvDiv` is one step of the model**: from any state of the design's shape,
with any inputs driven, the settle, the edge and the second settle land on the model's next
registers and the wires those registers produce. -/
theorem tick (c : BitVec 1) (i0 i : Inputs) (r : Regs) (w : Wires) :
    riscvDiv.stepClock `clk (toState c i0 r w) (inputsOf i) =
      .ok (toState c i (next i r) (comb i (next i r))) := by
  kernel_rfl

/-- The power-up state has the model's shape, with every field zero. -/
theorem initState_eq : riscvDiv.initState =
    toState 0 ⟨0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  kernel_rfl

/-- info: 'DivTick.tick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tick

/-- info: 'DivTick.initState_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms initState_eq

/-! ### The model runs a division

`tick` makes the model's behaviour the design's, so the model answers questions about the design
at the cost of evaluating `BitVec` arithmetic. Each line below drives one division from reset
with `req` held high, and reports the tick `done` rises on and the answer on `y`.
-/

/-- The reset registers, which `initState_eq` says are the design's. -/
def reset : Regs := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The tick on which `done` rises with the inputs held at `i`, and `y` on that tick. -/
def divide (i : Inputs) : Option (Nat × Int) := Id.run do
  let mut r := reset
  for k in [0 : 200] do
    let w := comb i r
    if w.done = 1#1 then return some (k, if i.sgn = 1#1 then w.y.toInt else w.y.toNat)
    r := next i r
  return none

/--
info: divu 1000 / 7: (some (65, 142))
rem -1000 % 7: (some (65, -6))
div by zero: (some (65, -1))
-/
#guard_msgs in #eval do
  IO.println s!"divu 1000 / 7: {divide ⟨0, 1, 0, 0, 0, 1000, 7⟩}"
  IO.println s!"rem -1000 % 7: {divide ⟨0, 1, 0, 1, 1, -1000, 7⟩}"
  IO.println s!"div by zero: {divide ⟨0, 1, 0, 1, 0, 1000, 0⟩}"

end DivTick
