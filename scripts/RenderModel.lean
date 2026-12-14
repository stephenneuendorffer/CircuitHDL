-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Semantics
import CircuitHdl.SettleOrder
import CircuitHdl.Examples.Riscv.Div
import CircuitHdl.Examples.Fifo.Shift
import CircuitHdl.Examples.Riscv.Pipelined
open CircuitHdl

/-!
Render a single-clock design as a typed Lean model: an `Inputs`, a `Regs` and a `Wires` structure
of `BitVec` fields, `comb` computing the wires from the inputs and the registers, `next` computing
the registers after an edge, and `toState` laying the three out as the design's own `State`.

    DESIGN=shiftFifo4x8 lake env lean scripts/RenderModel.lean > model.txt

renders the design `designs` names, `riscvDiv` by default. The output is pasted into a test module,
where `kernel_rfl` proves one `Module.stepClock` equal to one `next`, as in
`CircuitHdlTest/Riscv/DivTick.lean`.

Each operator is spelled the way `Expr.eval` reduces it -- `cmp` as `BitVec.ofBool`, `mux` as an
`if` on `= 1#1`, `slice` as `BitVec.extractLsb` -- because the kernel compares the two by
reduction, and a spelling that is equal only by a lemma is a mismatch. A rendering error is
therefore a kernel error in the test module rather than a wrong model.

Supported: scalar signals and the operators below, one clock, combinational blocks that are
straight-line assignments, and an array read and written at static indices, which becomes one
field per element. A dynamic read renders as `Expr.eval` takes it when the index's width confines
it to the array. A dynamic write, a memory or a combinational `if` renders as `UNSUPPORTED`.
-/

/-- A Lean identifier for a signal: `s.valid` is `s_valid`, element `k` of `r` is `r_k`. -/
def ident (x : Lean.Name) : String := (toString x).replace "." "_"
def elemIdent (a : Lean.Name) (k : Nat) : String := s!"{ident a}_{k}"

structure Shape where
  inputs : List (Lean.Name × Nat)
  /-- Every declaration in `initState` order, an array as its elements in order. -/
  decls : List (Lean.Name × Option Nat × Nat)
  regNames : List Lean.Name

def Shape.of (m : Module) : Shape :=
  let clocked := (m.body.filter (!Process.isCombinational ·)).flatMap (·.body)
  { inputs := (Module.scalarPorts m.inputs).filter (·.1 != `clk)
    decls := m.initState.flatMap fun
      | (x, .sig v) => [(x, none, v.width)]
      | (x, .mem ws) => ws.zipIdx.map fun (v, k) => (x, some k, v.width)
    regNames := clocked.filterMap fun
      | .assign y _ => some y | .setElem a .. => some a | .setDyn a .. => some a | _ => none }

def Shape.isInput (s : Shape) (x : Lean.Name) : Bool := s.inputs.any (·.1 == x)
def Shape.isReg (s : Shape) (x : Lean.Name) : Bool := s.regNames.contains x

def fieldName : Lean.Name × Option Nat × Nat → String
  | (x, none, _) => ident x
  | (a, some k, _) => elemIdent a k

/-- The model's spelling of a read, given how a wire is spelled at the use site. -/
def Shape.ref (s : Shape) (wireRef : String → String) (x : Lean.Name) : String :=
  if s.isInput x then s!"i.{ident x}"
  else if s.isReg x then s!"r.{ident x}"
  else wireRef (ident x)

partial def render (ref : Lean.Name → String) (elemRef : Lean.Name → Nat → String) :
    Expr → String
  | .var x => ref x
  | .lit w n => s!"(BitVec.ofNat {w} {n})"
  | .elem a _ ds idx => elemRef a (rowMajorOffset ds idx)
  -- An index whose width confines it to the array: the words, chosen among at the offset.
  | .select a _ ds idx =>
      let ws := (List.range (ds.foldl (· * ·) 1)).map (elemRef a)
      let is := idx.map fun e => s!"BitVec.toNat {render ref elemRef e}"
      s!"(List.getD [{String.intercalate ", " ws}] (rowMajorOffset {ds} [{String.intercalate ", " is}]) 0)"
  | .bin op _ a b =>
      let o := match op with
        | .add => "+" | .sub => "-" | .mul => "*" | .and => "&&&" | .or => "|||"
        | .xor => "^^^" | .divu => "/" | .modu => "%"
      s!"({render ref elemRef a} {o} {render ref elemRef b})"
  | .cmp op _ a b =>
      match op with
      | .eq => s!"(BitVec.ofBool ({render ref elemRef a} == {render ref elemRef b}))"
      | .lt => s!"(BitVec.ofBool (BitVec.ult {render ref elemRef a} {render ref elemRef b}))"
      | .le => s!"(BitVec.ofBool (BitVec.ule {render ref elemRef a} {render ref elemRef b}))"
  | .not _ a => s!"(BitVec.not {render ref elemRef a})"
  | .shift .shl _ a s => s!"(BitVec.shiftLeft {render ref elemRef a} {s})"
  | .shift .shr _ a s => s!"(BitVec.ushiftRight {render ref elemRef a} {s})"
  | .mux c t f =>
      s!"(if {render ref elemRef c} = 1#1 then {render ref elemRef t} else {render ref elemRef f})"
  | .concat a b => s!"({render ref elemRef a} ++ {render ref elemRef b})"
  | .slice e hi lo => s!"(BitVec.extractLsb {hi} {lo} {render ref elemRef e})"
  | _ => "UNSUPPORTED"

def fields (xs : List (String × Nat)) : String :=
  String.intercalate "\n" (xs.map fun (x, w) => s!"  {x} : BitVec {w}")

def model (m : Module) : String := Id.run do
  let s := Shape.of m
  let regs := s.decls.filter (s.isReg ·.1)
  let wires := s.decls.filter fun (x, _, _) => !s.isReg x && !s.isInput x && x != `clk
  -- Inside `comb` a wire is the local `let`; inside `next` it is a field of `w`.
  let elemRef (a : Lean.Name) (k : Nat) : String :=
    if s.isReg a then s!"r.{elemIdent a k}" else elemIdent a k
  let comb := m.settleOrder.steps.filterMap fun
    | .assign x e => some s!"  let {ident x} := {render (s.ref id) elemRef e}"
    | _ => some "  UNSUPPORTED"
  let wref := s.ref (s!"w.{·}")
  let welem (a : Lean.Name) (k : Nat) : String :=
    if s.isReg a then s!"r.{elemIdent a k}" else s!"w.{elemIdent a k}"
  let writes := (m.body.filter (!Process.isCombinational ·)).flatMap (·.body) |>.filterMap fun
    | .assign x e => some (ident x, render wref welem e)
    | .setElem a _ ds idx e => some (elemIdent a (rowMajorOffset ds idx), render wref welem e)
    | _ => some ("UNSUPPORTED", "")
  -- A register the edge leaves alone keeps its value, which the structure has to say.
  let edge := regs.map fun d =>
    let f := fieldName d
    match writes.reverse.find? (·.1 == f) with
    | some (_, e) => s!"    {f} := {e}"
    | none => s!"    {f} := r.{f}"
  let src (pre : String) (d : Lean.Name × Option Nat × Nat) : String :=
    s!"⟨{d.2.2}, {pre}.{fieldName d}⟩"
  let cellOf (d : Lean.Name × Option Nat × Nat) : String :=
    if d.1 == `clk then "c"
    else if s.isInput d.1 then src "i" d
    else if s.isReg d.1 then src "r" d else src "w" d
  -- One cell per declaration: a scalar is a `.sig`, an array a `.mem` of its elements.
  let groups := s.decls.foldl (init := ([] : List (Lean.Name × List (Lean.Name × Option Nat × Nat))))
    fun acc d => match acc with
      | (x, ds) :: rest => if x == d.1 && d.2.1.isSome then (x, ds ++ [d]) :: rest
                           else (d.1, [d]) :: acc
      | [] => [(d.1, [d])]
  let st := groups.reverse.map fun (x, ds) =>
    match ds with
    | [d@(_, none, w)] =>
        if x == `clk then s!"(`{x}, .sig ⟨{w}, c⟩)" else s!"(`{x}, .sig {cellOf d})"
    | _ => s!"(`{x}, .mem [{String.intercalate ", " (ds.map cellOf)}])"
  let ins := s.inputs.map fun (x, w) => s!"(`{x}, .sig ⟨{w}, i.{ident x}⟩)"
  let f (ds : List (Lean.Name × Option Nat × Nat)) := fields (ds.map fun d => (fieldName d, d.2.2))
  return s!"structure Inputs where\n{fields (s.inputs.map fun (x, w) => (ident x, w))}\n\n" ++
    s!"structure Regs where\n{f regs}\n\n" ++
    s!"structure Wires where\n{f wires}\n\n" ++
    s!"def comb (i : Inputs) (r : Regs) : Wires :=\n{String.intercalate "\n" comb}\n" ++
    s!"  \{ {String.intercalate ", " (wires.map fun d => s!"{fieldName d} := {fieldName d}")} }\n\n" ++
    s!"def next (i : Inputs) (r : Regs) : Regs :=\n  let w := comb i r\n  \{\n" ++
    s!"{String.intercalate ",\n" edge} }\n\n" ++
    s!"def toState (c : BitVec 1) (i : Inputs) (r : Regs) (w : Wires) : State :=\n  [" ++
    s!"{String.intercalate ",\n   " st}]\n\n" ++
    s!"def inputsOf (i : Inputs) : State :=\n  [{String.intercalate ",\n   " ins}]\n"

/-- The designs the script knows, selected by the `DESIGN` environment variable. -/
def designs : List (String × Module) := [("riscvDiv", riscvDiv), ("shiftFifo4x8", shiftFifo 4 8),
  ("riscvPipelined", riscvPipelined)]

#eval show IO Unit from do
  let d := (← IO.getEnv "DESIGN").getD "riscvDiv"
  match designs.lookup d with
  | some m => IO.println (model m)
  | none => throw (.userError s!"unknown design {d}; known: {designs.map (·.1)}")
