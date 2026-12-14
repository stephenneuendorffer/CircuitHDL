-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Core
import CircuitHdl.Clocks
import CircuitHdl.CombGraph

/-!
Width analysis for the circuit HDL.

This file states the width rules as ordinary Lean functions over the AST, so that a module built by
hand -- as the reference modules in `CircuitHdl.CircuitHdlSyntaxTest` are -- can be
validated. The
`module!` surface syntax runs the same rules at macro-expansion time to infer widths and report
errors against the source; `CheckError` and its `ToString` instance are shared between the two paths
so the messages agree.
-/

namespace CircuitHdl

open Lean

/-- A width environment: each declared name mapped to its bit width. -/
abbrev Env := List (Name × Nat)

/-- Memory declarations: each name mapped to its depth and element width. -/
abbrev MemEnv := List (Name × Nat × Nat)

/-- Array declarations: each name mapped to its *shape* and element width. Separate from `MemEnv`
because a memory has one linear address where an array has dimensions. -/
abbrev ArrEnv := List (Name × List Nat × Nat)

/-- Everything checking needs. `inputs` is tracked separately from `env` because assigning to an
input port is an error even though the port has a perfectly good width, and memories are tracked
separately from signals because they are indexed rather than read whole. -/
structure Ctx where
  env : Env
  inputs : List Name := []
  /-- Arrays, as `(name, shape, element width)`. Kept apart from `mems` for the same reason
  memories are kept apart from signals: what a name means when it is indexed is decided by which
  list declares it. -/
  arrays : ArrEnv := []
  mems : MemEnv := []
  /-- Which declarations are `reg` and which `wire`. -/
  kinds : List (Name × DeclKind) := []
  deriving Repr

/-- So that a bare environment can stand in for a context where no memories or inputs matter --
`Expr.width? [(`q, 8)] e` keeps working. -/
instance : Coe Env Ctx := ⟨fun env => { env := env }⟩

/-- A failure the static analysis -- or the macro, which runs the same rules -- can report.

The constructors are grouped by what kind of mistake they describe, not all by width: a name that
does not resolve and an assignment to an input port are both things this analysis catches, and
neither is about widths. -/
inductive CheckError where
  -- Scope and declarations
  /-- A name that is not a declared input, output, reg or wire. -/
  | unbound : Name → CheckError
  /-- A name used as a memory that is not a declared memory. -/
  | unboundMem : Name → CheckError
  /-- A scalar signal indexed as though it were a memory, or the reverse. -/
  | notAMemory : Name → CheckError
  /-- A name used as an array that is not a declared array. -/
  | unboundArray : Name → CheckError
  /-- Something that is not an array -- a scalar, or a memory -- indexed as though it were one. -/
  | notAnArray : Name → CheckError
  /-- An element index past the end of its dimension. Unlike a memory address, which is a value
  and so can only be checked when it is evaluated, this one is fixed before the design runs.

  The dimension's *position* is carried as well as its extent, because on a multi-dimensional
  array "7 is out of range" is not enough to find the fault: `r[0][7]` on a 5x5 is in range for
  the twenty-five elements and wrong in dimension 1, and catching that is the whole reason the
  shape sits on the declaration. -/
  | elemRange : Name → (dim idx extent : Nat) → CheckError
  /-- An access whose recorded shape is not the declared one. Only reachable from an AST built by
  hand: the macro reads the shape off the declaration. -/
  | shapeMismatch : Name → (declared actual : List Nat) → CheckError
  /-- An access naming the wrong number of dimensions -- `r[1]` on a 2-D array, or `r[1][2]` on a
  1-D one. A partial index is not an element. -/
  | rank : Name → (declared actual : Nat) → CheckError
  /-- A name declared twice with disagreeing widths. -/
  | conflictingDecl : Name → (w₁ w₂ : Nat) → CheckError
  /-- An instance binding naming a port the submodule does not have. -/
  | noSuchPort : (inst port : Name) → CheckError
  /-- An expression bound to an *output* port. The port would keep its wire, the submodule would
  drive it, and the expression would drive it too -- two drivers and no complaint. -/
  | exprBoundOutput : (inst port : Name) → CheckError
  -- Shape
  /-- Two widths that were required to agree did not. The `String` says where. -/
  | widthMismatch : String → (expected actual : Nat) → CheckError
  /-- A literal too large for the width it was given, e.g. `5` at width 1. -/
  | litOverflow : (w n : Nat) → CheckError
  /-- A slice whose bounds do not fit the operand's width. -/
  | sliceRange : (hi lo w : Nat) → CheckError
  -- Legality
  /-- An assignment whose target is an input port. -/
  | assignToInput : Name → CheckError
  /-- A signal two processes both drive. Every signal has exactly one driving process: a
  continuous assignment, an `always_comb` block, an `always` block, or one of an instance's
  connections. Assigning a signal more than once is legal *within* a block -- blocking in
  `always_comb`, last write wins in `always` -- and nowhere else. The strings say which two
  processes, since processes have no names to give. -/
  | multipleDrivers : Signal → (first second : String) → CheckError
  /-- A signal assigned in a process of the wrong kind for its declaration: a `reg` outside an
  `always` block, or a `wire` inside one. The string says which process. -/
  | wrongRegion : Signal → DeclKind → (proc : String) → CheckError
  /-- An instance output bound to a `reg`. A port connection drives what it is bound to, and a
  connection is not an assignment in a clocked block, so what it drives has to be a `wire`. -/
  | regBoundToOutput : (inst : Name) → (port : String) → (target : Name) → CheckError
  /-- An instance output bound to one of this module's own inputs. An input is driven from
  outside and by nothing inside, so a connection writing one is a second driver on a wire the
  parent already drives. `Stmt.check` would refuse the flattened connection anyway, as
  `assignToInput`; this reports it at the binding, naming the instance and port responsible. -/
  | outputBoundToInput : (inst : Name) → (port : String) → (target : Name) → CheckError
  -- Combinational definedness. At the start of a tick every wire is ⊥ and the combinational
  -- blocks run to a fixed point; each of these leaves some wire ⊥ at that fixed point.
  /-- A signal whose value depends, within one tick, on itself. The path runs from the signal
  through what each step depends on back to the signal. Two blocks reading each other's outputs
  are not a loop by themselves -- a handshake drives `valid` one way and `ready` the other -- and
  are reported only when some signal is on the path. -/
  | combinationalLoop : List Signal → CheckError
  /-- A signal a combinational block assigns on some paths through the block and not others. On
  the others it keeps no value, since a wire holds nothing from one tick to the next: in hardware
  that is a latch. The string says which block. -/
  | unassignedOnSomePath : Signal → (proc : String) → CheckError
  /-- A wire, or a wire element, that nothing drives. -/
  | undriven : Signal → CheckError
  /-- A read, in a combinational block, of a signal an earlier statement in the block assigns on
  some paths and not others. The value read then depends on the path, which no single order of
  the block's statements reproduces. The string says which block. -/
  | readAfterSomePaths : Signal → (proc : String) → CheckError
  /-- A memory written outside an `always` block. A memory is state, and a write outside a clocked
  block persists past the settle that made it; a `seq.firmem` write port also needs a clock. -/
  | combinationalMemoryWrite : Name → CheckError
  -- Inference
  /-- A width the surface syntax cannot pin down, such as a bare literal in a concatenation.
  Only the macro raises this; every node in the AST already carries its width. -/
  | indeterminate : String → CheckError
  /-- Something the macro has to compute *before* the design runs -- a port index, an instance
  index, a bit select -- written as an expression that reads a signal.

  Separate from `indeterminate` because the advice differs and the old shared message was
  actively misleading: an ascription fixes a width that could not be inferred, and fixes nothing
  about an index that names one of several ports rather than selecting one. -/
  | notStatic : String → CheckError
  deriving Repr, DecidableEq

/-- A signal as the source spells it: `x`, `r[1][2]`, or `r` for a whole array. -/
def Signal.source : Signal → String
  | .sig x => toString x
  | .elem a idx => toString a ++ String.join (idx.map fun i => s!"[{i}]")

namespace CheckError

/-- `3` renders as `3 bits`, but `1` as `1 bit`. -/
private def bits (n : Nat) : String := if n = 1 then "1 bit" else s!"{n} bits"


def render : CheckError → String
  | unbound x => s!"unknown signal '{x}'; it is not a declared input, output, reg or wire"
  | unboundMem x => s!"unknown memory '{x}'; it is not a declared memory"
  | notAMemory x => s!"'{x}' is a scalar signal, not a memory"
  | unboundArray x => s!"unknown array '{x}'; it is not a declared array"
  | notAnArray x => s!"'{x}' is not an array"
  | elemRange a d i c =>
      s!"index {i} is out of range for dimension {d} of array '{a}', which has {c} elements"
  | shapeMismatch a declared actual =>
      s!"array '{a}' is declared {declared} but this access records {actual}"
  | rank a declared actual =>
      s!"array '{a}' has {declared} dimension(s) and this access gives {actual}"
  | conflictingDecl x w₁ w₂ => s!"'{x}' is declared both {w₁} bits and {w₂} bits wide"
  | noSuchPort inst port =>
      s!"instance '{inst}' binds '{port}', which is not a port of the module it instantiates"
  | exprBoundOutput inst port =>
      s!"instance '{inst}' drives '{port}' with an expression, but '{port}' is an output: it \
         would have two drivers. Bind an output to a signal or an array element"
  | widthMismatch where_ expected actual =>
      s!"width mismatch in {where_}: expected {bits expected}, got {bits actual}"
  | litOverflow w n => s!"literal {n} does not fit in {bits w}"
  | sliceRange hi lo w => s!"slice [{hi}:{lo}] is out of range for a {w}-bit value"
  | assignToInput x => s!"cannot assign to '{x}': it is an input port"
  | wrongRegion x .reg proc =>
      s!"'{x.source}' is declared reg but assigned in {proc}. A reg is assigned only inside an \
         `always` block; declare it wire, or move the assignment"
  | wrongRegion x .wire proc =>
      s!"'{x.source}' is declared wire but assigned in {proc}. A wire is assigned only by \
         `assign` or inside `always_comb`; declare it reg, or move the assignment"
  | regBoundToOutput inst port target =>
      s!"instance '{inst}' drives '{target}' from its output '{port}', but '{target}' is declared \
         reg. A port connection drives a wire: declare '{target}' wire"
  | outputBoundToInput inst port target =>
      s!"instance '{inst}' drives '{target}' from its output '{port}', but '{target}' is an \
         input port, which only this module's parent may drive"
  | multipleDrivers x first second =>
      s!"'{x.source}' is driven by two processes, {first} and {second}. A signal is assigned \
         in exactly one process: put repeated combinational assignments inside one \
         `always_comb` block"
  | combinationalLoop path =>
      s!"combinational loop: {" -> ".intercalate (path.map Signal.source)}. A wire's value \
         cannot depend on itself within one tick; break the loop with a register"
  | unassignedOnSomePath x proc =>
      s!"'{x.source}' is assigned on some paths through {proc} and not others, which makes it a \
         latch. Assign it a default before the branch"
  | undriven x => s!"'{x.source}' is a wire that nothing drives"
  | readAfterSomePaths x proc =>
      s!"'{x.source}' is read in {proc} after a write that assigns it on some paths and not \
         others, so the value read depends on the path. Assign it on every path before the read"
  | combinationalMemoryWrite m =>
      s!"memory '{m}' is written outside an 'always' block; a seq.firmem write port needs a clock"
  | indeterminate what =>
      s!"cannot infer a width for {what}; give it one with an ascription, as in (3 : 8)"
  | notStatic what => s!"this has to be fixed before the design runs, and it is not: {what}"

instance : ToString CheckError := ⟨render⟩

end CheckError

/-- A failure the simulator can report.

Everything the static analysis catches can also surface at run time, because an AST built by hand
need not have been checked first -- hence the `check` case. `indexOutOfRange` is the one failure
that is genuinely dynamic: whether an address is in range depends on the value it evaluates to. -/
inductive EvalError where
  | check : CheckError → EvalError
  /-- A memory or an array indexed past the last value it holds. -/
  | indexOutOfRange : Name → (index depth : Nat) → EvalError
  /-- An index outside its *dimension*, on an array that has more than one.

  Separate from `indexOutOfRange` because the number means something different: there it is how
  much the whole thing holds, here it is one dimension's extent, and on a 4x4 "out of range for
  'g', which holds 4 values" would be saying the array has four elements when it has sixteen. A
  one-dimensional array keeps the older error, where its only index *is* its offset and the
  sentence is already the whole truth. -/
  | dimOutOfRange : Name → (dim index extent : Nat) → EvalError
  /-- A zero divisor. The `String` is the operator, `/` or `%`. CIRCT makes this *poison*; this
  evaluator has none, so it refuses, which is the same choice `indexOutOfRange` makes. -/
  | divideByZero : String → EvalError
  /-- A testbench driving a name that is not one of the design's inputs. A design is reached only
  through its inputs: driving a register or a wire would set state no circuit could be put in from
  outside, and a test that does so tests a circuit that cannot be built. -/
  | notAnInput : Name → EvalError
  /-- A wire that had a value earlier in a settle and a different value, or none, after a block
  ran again. Strict operators over a flat lattice cannot do that, so this is a fault in the
  evaluator rather than in a design; it is checked because the fixed point's correctness rests on
  it. -/
  | nonMonotone : Signal → EvalError
  /-- Wires still ⊥ when a settle reaches its fixed point. `Module.check` refuses every design
  that can reach this -- a loop, a latch, an undriven wire -- so it is reported only for a module
  that was not checked, or built by hand. -/
  | undefinedAfterSettle : List Signal → EvalError
  deriving Repr, DecidableEq

namespace EvalError

def render : EvalError → String
  | check e => e.render
  -- Neutral about which kind of declaration it was: an array raises this too, and the one message
  -- has to read correctly for both.
  | indexOutOfRange m i d => s!"index {i} is out of range for '{m}', which holds {d} values"
  | dimOutOfRange m k i d =>
      s!"index {i} is out of range for dimension {k} of '{m}', which has {d} elements"
  | divideByZero sym => s!"the right operand of {sym} is zero"
  | notAnInput x =>
      s!"the testbench drives '{x}', which is not an input; a design is reached only through its \
         inputs"
  | nonMonotone x => s!"'{x.source}' changed after it had a value in this tick"
  | undefinedAfterSettle xs =>
      s!"no value for {", ".intercalate (xs.map fun x => s!"'{x.source}'")} after the \
         combinational logic settled"

instance : ToString EvalError := ⟨render⟩

end EvalError

/-- Require two widths to agree, naming the context for the error message.

Public, and with the `simp` lemma below, because proving a parameterized module well-formed means
unfolding `Module.check` in another file -- and nearly every comparison in such a proof is a width
against itself. -/
def expectWidth (where_ : String) (expected actual : Nat) : Except CheckError Unit :=
  if expected = actual then .ok () else .error (.widthMismatch where_ expected actual)

@[simp] theorem expectWidth_self (s : String) (w : Nat) : expectWidth s w w = .ok () := by
  simp [expectWidth]

@[simp] theorem expectWidth_eq_ok (s : String) (a b : Nat) :
    expectWidth s a b = .ok () ↔ a = b := by
  unfold expectWidth; split <;> simp_all

/-- Resolve a name to its declared width. -/
def Env.widthOf (env : Env) (x : Name) : Except CheckError Nat :=
  match env.lookup x with
  | some w => .ok w
  | none => .error (.unbound x)

/-- Resolve a memory to its depth and element width, distinguishing "no such name" from "that name
is a scalar". -/
def Ctx.memOf (ctx : Ctx) (x : Name) : Except CheckError (Nat × Nat) :=
  match ctx.mems.lookup x with
  | some dw => .ok dw
  | none => if (ctx.env.lookup x).isSome then .error (.notAMemory x) else .error (.unboundMem x)

/-- Resolve an array to its element count and element width, the counterpart of `memOf`. A name
that is declared as something else -- a signal, or a memory -- is `notAnArray` rather than
unbound, so an array access to a memory says what is actually wrong. -/
def Ctx.arrayOf (ctx : Ctx) (x : Name) : Except CheckError (List Nat × Nat) :=
  match ctx.arrays.lookup x with
  | some cw => .ok cw
  | none =>
      if (ctx.env.lookup x).isSome || (ctx.mems.lookup x).isSome then .error (.notAnArray x)
      else .error (.unboundArray x)

/-- Every dimension, not just the flat total. `r[0][7]` on a 5x5 is offset 7, which is in range
for the twenty-five elements and is element `[1][2]` -- a wrong value, silently, which is the
failure this whole shape exists to make reportable.

A *shorter* index list than `dims` is a prefix and simply stops early, which is what makes it
serve a partial index as well as a full one. -/
def indicesInRange (a : Name) (d : Nat) : List Nat → List Nat → Except CheckError Unit
  | _, [] => .ok ()
  | [], _ => .ok ()
  | ext :: ds, v :: vs =>
      if v < ext then indicesInRange a (d + 1) ds vs else .error (.elemRange a d v ext)

/-- Check an array *place* against its declaration: it names a real array, with the shape it
records, narrowed by a prefix that is in range and no longer than the shape. -/
def Ctx.refShape (ctx : Ctx) (r : ArrRef) : Except CheckError (List Nat) := do
  let (declaredDims, declaredW) ← ctx.arrayOf r.name
  expectWidth s!"element of array '{r.name}'" declaredW r.elemW
  if r.dims ≠ declaredDims then .error (.shapeMismatch r.name declaredDims r.dims)
  -- A prefix, so longer than the rank is not a narrowing of anything.
  if r.idx.length > r.dims.length then
    .error (.rank r.name r.dims.length r.idx.length)
  let _ ← indicesInRange r.name 0 r.dims r.idx
  .ok r.shape

/-- The element width an array access must have, that the access agrees with the declaration
about the array's *shape*, and that a static index is in range in every dimension. Shared by the
expression and statement rules so the two cannot drift.

The shape check is the counterpart of the width check beside it: a node carries `dims` so that
renaming stays context-free, and carrying it means it can disagree with the declaration, so it is
compared rather than believed. -/
def Ctx.elemWidth (ctx : Ctx) (a : Name) (elemW : Nat) (dims : List Nat) (idx : Option (List Nat)) :
    Except CheckError Nat := do
  let (declaredDims, declaredW) ← ctx.arrayOf a
  expectWidth s!"element of array '{a}'" declaredW elemW
  if dims ≠ declaredDims then .error (.shapeMismatch a declaredDims dims)
  match idx with
  | none => .ok elemW
  | some i =>
      if i.length ≠ dims.length then .error (.rank a dims.length i.length)
      else do
        let _ ← indicesInRange a 0 dims i
        .ok elemW

mutual

/-- The width of an expression, checking that the widths recorded on each node are consistent.

This synthesises rather than checks: every node already carries its width, so there is nothing to
push down. The surface syntax does the pushing-down, in `CircuitHdl.Syntax`. -/
def Expr.width? (ctx : Ctx) : Expr → Except CheckError Nat
  | .var x => ctx.env.widthOf x
  | .lit w n => if n < 2 ^ w then .ok w else .error (.litOverflow w n)
  | .bin op w a b => do
      expectWidth s!"left operand of {op.symbol}" w (← Expr.width? ctx a)
      expectWidth s!"right operand of {op.symbol}" w (← Expr.width? ctx b)
      .ok w
  | .cmp op w a b => do
      expectWidth s!"left operand of {op.symbol}" w (← Expr.width? ctx a)
      expectWidth s!"right operand of {op.symbol}" w (← Expr.width? ctx b)
      .ok 1
  | .not w a => do
      expectWidth "operand of ~" w (← Expr.width? ctx a)
      .ok w
  | .shift op w a _ => do
      expectWidth s!"operand of {op.symbol}" w (← Expr.width? ctx a)
      .ok w
  | .mux c t f => do
      expectWidth "mux condition" 1 (← Expr.width? ctx c)
      let wt ← Expr.width? ctx t
      expectWidth "mux branches" wt (← Expr.width? ctx f)
      .ok wt
  | .concat a b => do
      let wa ← Expr.width? ctx a
      let wb ← Expr.width? ctx b
      .ok (wa + wb)
  | .slice e hi lo => do
      let we ← Expr.width? ctx e
      if lo ≤ hi && hi < we then .ok (hi - lo + 1)
      else .error (.sliceRange hi lo we)
  | .index m elemW addr => do
      let (_, declaredW) ← ctx.memOf m
      expectWidth s!"element of memory '{m}'" declaredW elemW
      -- The address may be any width; whether it is in range is a runtime property, checked by the
      -- evaluator against the memory's actual depth.
      let _ ← Expr.width? ctx addr
      .ok elemW
  | .elem a elemW ds i => ctx.elemWidth a elemW ds (some i)
  | .select a elemW ds idx => do
      let w ← ctx.elemWidth a elemW ds none
      -- One index per dimension. Each may be any width; which values are in range is a fact
      -- about the run, and `dynOffset` is what decides it there.
      if idx.length ≠ ds.length then .error (.rank a ds.length idx.length)
      let _ ← Expr.widthList? ctx idx
      .ok w
termination_by structural e => e

/-- The widths of a dynamic access's indices, spelled out rather than `List.mapM`.

`Expr.select` nests `List Expr`, and `mapM` over a nested inductive makes the recursion
**well-founded** -- which no longer reduces under `rfl`. `CircuitHdlTest/Fifo/Async.lean` proves
`(asyncFifo 4 8).check = .ok ()` by kernel computation, and it stops being provable the moment
this is a `mapM`: measured, not guessed. The same shape `Stmt.checkList` already has, for the
same reason one level up. -/
def Expr.widthList? (ctx : Ctx) : List Expr → Except CheckError (List Nat)
  | [] => .ok []
  | e :: es => do return (← Expr.width? ctx e) :: (← Expr.widthList? ctx es)
termination_by structural es => es

end

-- **Structural, and asserted rather than hoped for.** Left to itself Lean compiles this pair by
-- well-founded recursion, which does not reduce far enough for `rfl`: `check_4_8` in
-- `CircuitHdlTest/Fifo/Async.lean` stops being provable, while small expressions still reduce, so
-- the failure looks like a size limit rather than a recursion-kind change. Measured both ways.

mutual

/-- Check a single statement. -/
def Stmt.check (ctx : Ctx) : Stmt → Except CheckError Unit
  | .assign x e => do
      if ctx.inputs.contains x then .error (.assignToInput x)
      else
        let wx ← ctx.env.widthOf x
        expectWidth s!"assignment to '{x}'" wx (← Expr.width? ctx e)
  | .store m elemW addr data => do
      let (_, declaredW) ← ctx.memOf m
      expectWidth s!"element of memory '{m}'" declaredW elemW
      let _ ← Expr.width? ctx addr
      expectWidth s!"write to memory '{m}'" elemW (← Expr.width? ctx data)
  -- An array may now be an input *port*, which a plain array never was -- so a write to an
  -- element has to ask the same question `.assign` has always asked. Until array ports carried
  -- their arity this was unreachable and only the macro caught it, by name.
  | .setElem a elemW ds i data => do
      if ctx.inputs.contains a then .error (.assignToInput a)
      let _ ← ctx.elemWidth a elemW ds (some i)
      expectWidth s!"write to array '{a}'" elemW (← Expr.width? ctx data)
  | .setDyn a elemW ds idx data => do
      if ctx.inputs.contains a then .error (.assignToInput a)
      let _ ← ctx.elemWidth a elemW ds none
      if idx.length ≠ ds.length then .error (.rank a ds.length idx.length)
      let _ ← Expr.widthList? ctx idx
      expectWidth s!"write to array '{a}'" elemW (← Expr.width? ctx data)
  -- An array copied into an array. Both sides are places, so there is no width to synthesise:
  -- what has to agree is the **shape of what is left after the prefix**, and the element width.
  | .assignArr dst src => do
      if ctx.inputs.contains dst.name then .error (.assignToInput dst.name)
      let _ ← ctx.refShape dst
      let _ ← ctx.refShape src
      expectWidth s!"array assignment to '{dst.name}'" dst.elemW src.elemW
      if dst.shape ≠ src.shape then
        .error (.shapeMismatch dst.name dst.shape src.shape)
  | .if_ c t f => do
      expectWidth "if condition" 1 (← Expr.width? ctx c)
      Stmt.checkList ctx t
      Stmt.checkList ctx f
termination_by structural s => s

/-- Check a block of statements. Spelled out rather than using `List.forM` because `Stmt.if_` nests
`List Stmt`, so the recursion has to be mutual for Lean to see it as structural.

**The annotation is load-bearing, not decoration.** Left to infer, Lean compiles this pair by
well-founded recursion, which stopped reducing the moment `Expr` gained a nested `List Expr` --
`check_4_8` in `CircuitHdlTest/Fifo/Async.lean` is `rfl` over a whole module and simply failed,
while every small expression still reduced, so it read as a size limit rather than a change of
recursion kind. -/
def Stmt.checkList (ctx : Ctx) : List Stmt → Except CheckError Unit
  | [] => .ok ()
  | s :: rest => do
      Stmt.check ctx s
      Stmt.checkList ctx rest
termination_by structural ss => ss

end

/-- A clock must name a declared 1-bit signal. -/
def Event.check (ctx : Ctx) (ev : Event) : Except CheckError Unit := do
  expectWidth s!"clock '{ev.signal}'" 1 (← ctx.env.widthOf ev.signal)

/-- Check a process: its sensitivity list, then its body. -/
def Process.check (ctx : Ctx) (p : Process) : Except CheckError Unit := do
  p.sensitivity.forM (Event.check ctx)
  Stmt.checkList ctx p.body

/-- Merge one declaration into an environment, rejecting a disagreeing redeclaration.

A name may legitimately appear more than once -- a register that is also an output port is declared
in both lists -- but every occurrence has to agree on the width. -/
def addDecl (env : Env) : Name × Nat → Except CheckError Env
  | (x, w) =>
      match env.lookup x with
      | some w' => if w = w' then .ok env else .error (.conflictingDecl x w' w)
      | none => .ok ((x, w) :: env)

/-- The width environment of a module: its inputs, outputs and regs, checked for consistency. -/
def Module.declEnv (m : Module) : Except CheckError Env :=
  (Module.scalarPorts m.inputs ++ Module.scalarPorts m.outputs ++ m.regs).foldlM addDecl []

/-- Check one instance's bindings: every bound name must be a real port, and the signal it is tied
to must be the port's width.

Flattening has already inlined the logic, so without this a mistyped port name would simply leave
the real port unbound -- silently disconnecting a signal -- and a width mismatch would be reported
against an inlined operand rather than against the port. -/
def InstInfo.check (ctx : Ctx) (i : InstInfo) : Except CheckError Unit :=
  i.bindings.forM fun (port, target) => do
    -- An output bound to an input or to a `reg`: the connection drives it, an input is driven
    -- only from outside, and a connection is not a clocked assignment. Asked before anything
    -- else, since every later question is about widths.
    if !(i.inputs.contains port.name) then
      if let some x := boundName? target then
        if ctx.inputs.contains x then .error (.outputBoundToInput i.name port.render x)
        if ctx.kinds.lookup x == some .reg then .error (.regBoundToOutput i.name port.render x)
    -- An array binding is checked against the port's *declaration* rather than against a width:
    -- what has to agree is the shape, and only `Port.count` knows it.
    if let BindTarget.arr r := target then
      let _ ← ctx.refShape r
      match i.ports.find? (·.name == port.name) with
      | some { count := some n, width := w, .. } =>
          expectWidth s!"port '{port.render}' of instance '{i.name}'" w r.elemW
          if r.shape ≠ [n] then .error (.shapeMismatch port.name [n] r.shape)
          return
      | some _ => .error (.notAnArray port.name)
      | none => .error (.noSuchPort i.name port.name)
    let pw ← portWidth port
    let where_ := s!"port '{port.render}' of instance '{i.name}'"
    -- A port tied to an array element is checked against that array's declaration, including
    -- that the element exists: the index is fixed before the design runs, as every element
    -- index is.
    match target with
    | BindTarget.sig parent => do
        let w ← ctx.env.widthOf parent
        expectWidth where_ pw w
    | BindTarget.elem a elemW ds idx => do
        let _ ← ctx.elemWidth a elemW ds (some idx)
        expectWidth where_ pw elemW
    | BindTarget.expr e => do
        if !(i.inputs.contains port.name) then .error (.exprBoundOutput i.name port.name)
        let w ← Expr.width? ctx e
        expectWidth where_ pw w
    -- Handled above, before a width is asked for.
    | BindTarget.arr _ => .ok ()
where
  /-- The declaration a binding writes into, if it writes into one. -/
  boundName? : BindTarget → Option Name
    | .sig x => some x
    | .elem a .. => some a
    | .arr r => some r.name
    | .expr _ => none
  /-- The width of the port a binding names, against the submodule's own declarations.

  An element binding is range-checked here, which the flat port list could not do: `.i[9].valid`
  on a five-element port used to be the name `i.9.valid`, which is simply not a port, so it came
  out as `noSuchPort` -- true, but naming a wire the design never wrote rather than the index that
  is out of range. -/
  portWidth : PortRef → Except CheckError Nat
    | .sig x =>
        match i.ports.find? (fun p => p.name == x && p.count.isNone) with
        | some p => .ok p.width
        | none => .error (.noSuchPort i.name x)
    | .elem a k =>
        match i.ports.find? (fun p => p.name == a) with
        | some { count := some n, width := w, .. } =>
            if k < n then .ok w else .error (.elemRange a 0 k n)
        | _ => .error (.noSuchPort i.name a)

/-- A module's declarations, as the context every rule in this file reads.

Fails exactly where `Module.declEnv` does, so a name declared twice at disagreeing widths is
reported here rather than by whichever rule reaches it first. -/
def Module.ctx? (m : Module) : Except CheckError Ctx := do
  let env ← m.declEnv
  .ok { env := env, inputs := (m.inputs.map Port.name), arrays := m.allArrays, mems := m.mems,
        kinds := m.kinds }

/-- What a process is, for an error message: processes have no names. -/
def Process.describe (p : Process) : String :=
  match p.kind, p.sensitivity with
  | .sequential, ev :: _ => s!"the `always` block on '{ev.signal}'"
  | .sequential, [] => "an `always` block"
  | .combinational, _ => "a combinational process"

/-- Every signal is driven by exactly one process.

Two writes *overlap* by `Signal.overlaps`, so the rule is per element where the index is static --
SystemVerilog's longest-static-prefix rule. That granularity is not a nicety: a mesh is sixteen
instances each driving its own slice of one link array, and a write with a dynamic index claims
the whole array because it may touch any element of it.

Pairwise over processes, which is quadratic in the number of targets. A `Std.HashMap` keyed by
name would not be, and is not used because a hash map does not reduce in the kernel at all --
see `AGENTS.md` -- and `Module.check` is the function the "provable for all sizes" ambition is
aimed at. -/
def Module.checkDrivers (m : Module) : Except CheckError Unit :=
  go (m.body.map fun p => (p, p.targets))
where
  go : List (Process × List Signal) → Except CheckError Unit
    | [] => .ok ()
    | (p, ts) :: rest => do
        for (q, us) in rest do
          for t in ts do
            if us.any (·.overlaps t) then throw (.multipleDrivers t p.describe q.describe)
        go rest

/-- Every process assigns only what its own module declared to be of its kind: a `reg` inside an
`always` block, a `wire` outside one.

Read off `Process.declared` rather than `m.kinds`, because the stamp was taken by the module that
wrote the process. That is what checks a submodule's statements against the submodule's
declarations from inside the parent, and what leaves a parent's `wire` bound to an instance's
registered output alone. -/
def Module.checkKinds (m : Module) : Except CheckError Unit :=
  m.body.forM fun p =>
    p.declared.forM fun (s, k) =>
      match k, p.kind with
      | .reg, .combinational | .wire, .sequential => .error (.wrongRegion s k p.describe)
      | _, _ => .ok ()

/-- Every wire has a value at the end of a settle: something drives it, its block assigns it on
every path, and it does not depend on itself.

The three are reported in that order because each later one also catches the earlier: a wire
assigned on one path only depends on its own previous value on the other, which `combLoop?`
would report as a loop through itself, and a latch is the clearer message. -/
def Module.checkComb (m : Module) : Except CheckError Unit := do
  let held := m.heldNames
  let mems := m.mems.map (·.1)
  for p in m.body.filter (!·.isSequential) do
    if let some t := (Stmt.targetsList p.body).find? (mems.contains ·.name) then
      throw (.combinationalMemoryWrite t.name)
  if let some x := undriven? m.allArrays held m.wireSignals m.body then throw (.undriven x)
  if let some (x, p) := latch? m.allArrays held m.body then
    throw (.unassignedOnSomePath x p.describe)
  if let some path := combLoop? m.allArrays held m.body then throw (.combinationalLoop path)
  if let some (x, p) := partialRead? m.allArrays m.body then
    throw (.readAfterSomePaths x p.describe)

/-- Check every process in a module against its declarations, every instance's bindings, that no
signal has two driving processes, that each is assigned in a process of its declared kind, and
that every wire is defined at the end of a settle. -/
def Module.check (m : Module) : Except CheckError Unit := do
  let ctx ← m.ctx?
  m.insts.forM (InstInfo.check ctx)
  m.body.forM (Process.check ctx)
  m.checkDrivers
  m.checkKinds
  m.checkComb

end CircuitHdl
