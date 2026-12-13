-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Semantics
import CircuitHdl.SettleOrder
import CircuitHdl.Examples.Riscv.Div
open CircuitHdl

/-!
Render a single-clock design as a typed Lean model: an `Inputs`, a `Regs` and a `Wires` structure
of `BitVec` fields, `comb` computing the wires from the inputs and the registers, `next` computing
the registers after an edge, and `toState` laying the three out as the design's own `State`.

    lake env lean scripts/RenderModel.lean > model.txt

renders `riscvDiv`; change `m` below for another design. The output is pasted into a test module,
where `kernel_rfl` proves one `Module.stepClock` equal to one `next`, as in
`CircuitHdlTest/Riscv/DivTick.lean`.

Each operator is spelled the way `Expr.eval` reduces it -- `cmp` as `BitVec.ofBool`, `mux` as an
`if` on `= 1#1`, `slice` as `BitVec.extractLsb` -- because the kernel compares the two by
reduction, and a spelling that is equal only by a lemma is a mismatch. A rendering error is
therefore a kernel error in the test module rather than a wrong model.

Supported: scalar signals and the operators below, one clock, combinational blocks that are
straight-line assignments. An array, a memory or a combinational `if` renders as `UNSUPPORTED`.
-/

partial def render (ref : Lean.Name → String) : Expr → String
  | .var x => ref x
  | .lit w n => s!"(BitVec.ofNat {w} {n})"
  | .bin op _ a b =>
      let o := match op with
        | .add => "+" | .sub => "-" | .mul => "*" | .and => "&&&" | .or => "|||"
        | .xor => "^^^" | .divu => "/" | .modu => "%"
      s!"({render ref a} {o} {render ref b})"
  | .cmp op _ a b =>
      match op with
      | .eq => s!"(BitVec.ofBool ({render ref a} == {render ref b}))"
      | .lt => s!"(BitVec.ofBool (BitVec.ult {render ref a} {render ref b}))"
      | .le => s!"(BitVec.ofBool (BitVec.ule {render ref a} {render ref b}))"
  | .not _ a => s!"(BitVec.not {render ref a})"
  | .shift .shl _ a s => s!"(BitVec.shiftLeft {render ref a} {s})"
  | .shift .shr _ a s => s!"(BitVec.ushiftRight {render ref a} {s})"
  | .mux c t f => s!"(if {render ref c} = 1#1 then {render ref t} else {render ref f})"
  | .concat a b => s!"({render ref a} ++ {render ref b})"
  | .slice e hi lo => s!"(BitVec.extractLsb {hi} {lo} {render ref e})"
  | _ => "UNSUPPORTED"

def m := riscvDiv
def inputs : List (Lean.Name × Nat) :=
  (Module.scalarPorts m.inputs).filter (·.1 != `clk)
def isReg (x : Lean.Name) : Bool :=
  (m.body.filter (!Process.isCombinational ·)).any (·.body.any fun
    | .assign y _ => y == x | _ => false)
def decls : List (Lean.Name × Nat) :=
  m.initState.filterMap fun | (x, .sig v) => some (x, v.width) | _ => none
def regs := decls.filter (isReg ·.1)
def wires := decls.filter fun (x, _) => !isReg x && !(inputs.any (·.1 == x)) && x != `clk

def ref (x : Lean.Name) : String :=
  if inputs.any (·.1 == x) then s!"i.{x}"
  else if isReg x then s!"r.{x}"
  else s!"{x}"

def fields (xs : List (Lean.Name × Nat)) : String :=
  String.intercalate "\n" (xs.map fun (x, w) => s!"  {x} : BitVec {w}")

def cell (x : Lean.Name) (w : Nat) (src : String) : String :=
  s!"(`{x}, .sig ⟨{w}, {src}⟩)"

def model : String := Id.run do
  let comb := m.settleOrder.steps.filterMap fun
    | .assign x e => some s!"  let {x} := {render ref e}"
    | _ => none
  let wref (x : Lean.Name) : String :=
    if inputs.any (·.1 == x) then s!"i.{x}" else if isReg x then s!"r.{x}" else s!"w.{x}"
  let edge := (m.body.filter (!Process.isCombinational ·)).flatMap (·.body) |>.filterMap fun
    | .assign x e => some s!"    {x} := {render wref e}"
    | _ => none
  let st := decls.map fun (x, w) =>
    if x == `clk then cell x w "c"
    else if inputs.any (·.1 == x) then cell x w s!"i.{x}"
    else if isReg x then cell x w s!"r.{x}" else cell x w s!"w.{x}"
  let ins := inputs.map fun (x, w) => cell x w s!"i.{x}"
  return s!"structure Inputs where\n{fields inputs}\n\nstructure Regs where\n{fields regs}\n\n" ++
    s!"structure Wires where\n{fields wires}\n\n" ++
    s!"def comb (i : Inputs) (r : Regs) : Wires :=\n{String.intercalate "\n" comb}\n" ++
    s!"  \{ {String.intercalate ", " (wires.map fun (x, _) => s!"{x} := {x}")} }\n\n" ++
    s!"def next (i : Inputs) (r : Regs) : Regs :=\n  let w := comb i r\n  \{\n" ++
    s!"{String.intercalate ",\n" edge} }\n\n" ++
    s!"def toState (c : BitVec 1) (i : Inputs) (r : Regs) (w : Wires) : State :=\n  [" ++
    s!"{String.intercalate ",\n   " st}]\n\n" ++
    s!"def inputsOf (i : Inputs) : State :=\n  [{String.intercalate ",\n   " ins}]\n"

#eval IO.println model
