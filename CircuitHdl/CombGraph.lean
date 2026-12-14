-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Core
import CircuitHdl.SettleOrder

/-!
The static half of the combinational semantics: what each combinational block's outputs depend
on, and the three rules `Module.check` derives from that.

**The semantics this protects.** At the start of a tick every wire is ⊥. The combinational blocks
are evaluated, each as a unit with blocking assignment inside, repeatedly until their outputs stop
changing. The lattice is flat -- ⊥ below every value -- and the operators are strict, so a value
once computed in a tick never changes, and a wire still ⊥ at the fixed point is an error.
`Module.settle` in `CircuitHdl/Semantics.lean` is that evaluation.

A wire can be left ⊥ in three ways, and each has a static rule here:

- it sits on a **combinational loop** -- it depends, within one tick, on itself;
- it is **assigned on some paths through its block and not others** -- a latch;
- **nothing drives it**.

With all three refused, the fixed point defines every wire. A fourth rule keeps a single pass in
dependency order able to reach it: a **read after a write on some paths only** -- `if c { s = 1;
} y = s;` -- sees the block's write on one path and the settle's final value on the other, and no
one order of the statements gives both. That is what lets the compiled evaluator and the lowering, which each make one
pass in `SettleOrder` and track no ⊥, agree with the reference.

**The dependency relation is per block, not per process graph.** Two blocks that read each other's
outputs form a cycle between blocks, and that is legal: a handshake drives `valid` one way and
`ready` the other, and neither depends on itself. What is a loop is a *signal* reaching itself,
and the relation below says, for each output of a block, which signals its value depends on --
following the block's blocking assignments, so a read after a local write depends on that write's
inputs rather than on the signal.

Lists and arrays only, no `Std.HashMap`: `Module.check` calls this, and `AGENTS.md` keeps a hash
map out of `check` because one does not reduce in the kernel.
-/

namespace CircuitHdl

open Lean

/-- Dedup, preserving first occurrence. -/
def Signal.nub (xs : List Signal) : List Signal :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-! ### Dependencies through a block -/

/-- What each signal a block has written so far depends on: its value at this point in the block,
as a function of signals read from outside the block. -/
abbrev DepEnv := List (Signal × List Signal)

namespace DepEnv

/-- The dependencies of reading `u` here. The local writes `u` overlaps contribute theirs, and `u`
itself is read from outside unless the local writes cover it -- one of them, or, for an array,
together. A read of the block's own output before the block writes it is such an outside read: it
is the value the block produced on the previous pass of the same tick, which is a dependency of
the block on itself. -/
def read (arrays : List (Name × List Nat × Nat)) (env : DepEnv) (u : Signal) : List Signal :=
  let hits := env.filter (·.1.overlaps u)
  let fromLocal := hits.flatMap (·.2)
  if coveredBy arrays (hits.map (·.1)) u then fromLocal else u :: fromLocal

def readAll (arrays : List (Name × List Nat × Nat)) (env : DepEnv) (us : List Signal) :
    List Signal :=
  Signal.nub (us.flatMap (read arrays env))

/-- Bind `t` to `deps`, dropping the writes it covers. -/
def write (env : DepEnv) (t : Signal) (deps : List Signal) : DepEnv :=
  (t, Signal.nub deps) :: env.filter (fun b => !t.covers b.1)

end DepEnv

mutual

/-- The dependency environment after one statement.

An `if` merges its two arms per target: whatever the condition reads, plus what either arm left
the target depending on. An arm that does not assign a target leaves it as it was before the
`if`, so a target assigned on one path only keeps its earlier dependencies -- and, with no earlier
write in the block, a dependency on itself. That is the latch, seen from here.

A dynamic write `a[i] = x` holds every element it does not address, so the new binding depends on
the array's previous value as well as on `i` and `x`. -/
def Stmt.depStep (arrays : List (Name × List Nat × Nat)) (env : DepEnv) : Stmt → DepEnv
  | .assign x e => env.write (.sig x) (env.readAll arrays e.uses)
  | .store m _ addr data =>
      env.write (.sig m) (env.readAll arrays (addr.uses ++ data.uses) ++ env.read arrays (.sig m))
  | .setElem a _ _ i data => env.write (.elem a i) (env.readAll arrays data.uses)
  | .setDyn a _ _ idx data =>
      env.write (.elem a [])
        (env.readAll arrays (idx.flatMap Expr.uses ++ data.uses) ++ env.read arrays (.elem a []))
  | .assignArr dst src => env.write dst.signal (env.read arrays src.signal)
  | .if_ c t f =>
      let dc := env.readAll arrays c.uses
      let et := Stmt.depStepList arrays env t
      let ef := Stmt.depStepList arrays env f
      (Stmt.targetsList t ++ Stmt.targetsList f).foldl
        (fun acc s => acc.write s (dc ++ et.read arrays s ++ ef.read arrays s)) env
termination_by structural s => s

def Stmt.depStepList (arrays : List (Name × List Nat × Nat)) (env : DepEnv) :
    List Stmt → DepEnv
  | [] => env
  | s :: rest => Stmt.depStepList arrays (Stmt.depStep arrays env s) rest
termination_by structural ss => ss

end

/-- Each output of a block, with the signals its final value depends on. -/
def Process.depSummary (arrays : List (Name × List Nat × Nat)) (p : Process) :
    List (Signal × List Signal) :=
  let env := Stmt.depStepList arrays [] p.body
  (Signal.nub (Stmt.targetsList p.body)).map fun t => (t, env.read arrays t)

mutual

/-- Every signal a statement reads from outside its block, given the block's writes so far in
`env`, whether or not the value it computes survives a later write. -/
def Stmt.readsStep (arrays : List (Name × List Nat × Nat)) (env : DepEnv) : Stmt → List Signal
  | .assign _ e => env.readAll arrays e.uses
  | .store m _ addr data =>
      env.readAll arrays (addr.uses ++ data.uses) ++ env.read arrays (.sig m)
  | .setElem _ _ _ _ data => env.readAll arrays data.uses
  | .setDyn a _ _ idx data =>
      env.readAll arrays (idx.flatMap Expr.uses ++ data.uses) ++ env.read arrays (.elem a [])
  | .assignArr _ src => env.read arrays src.signal
  | .if_ c t f =>
      env.readAll arrays c.uses ++ Stmt.readsList arrays env t ++ Stmt.readsList arrays env f
termination_by structural s => s

def Stmt.readsList (arrays : List (Name × List Nat × Nat)) (env : DepEnv) :
    List Stmt → List Signal
  | [] => []
  | s :: rest =>
      Stmt.readsStep arrays env s ++ Stmt.readsList arrays (Stmt.depStep arrays env s) rest
termination_by structural ss => ss

end

/-- The signals a block reads from outside itself: its own outputs read before it writes them,
and everything it does not write at all.

Every read counts, including one whose result a later statement overwrites. `depSummary` says
what each output's *final value* depends on and drops such a read, which is right for a loop and
wrong for an order: the settle runs the overwritten statement all the same, and a statement that
fails -- a division by zero, an index out of range -- fails whether or not its result survives.
Ordering by the summary alone ran `y = x / z; y = 0;` before `z` was defined, and the settle
reported success or `divideByZero` according to source order. -/
def Process.externalUses (arrays : List (Name × List Nat × Nat)) (p : Process) : List Signal :=
  Signal.nub ((p.depSummary arrays).flatMap (·.2) ++ Stmt.readsList arrays [] p.body)

/-! ### Loops -/

-- `Array.get!` wants one. Never reached: every index comes from `[0 : n]` over an array of size
-- `n`.
private instance : Inhabited Signal := ⟨.sig .anonymous⟩

/-- The positions in `xs` of each declaration name.

A `NameMap` is a balanced tree, not the `Std.HashMap` `AGENTS.md` keeps out of `Module.check`.
Without an index the analysis is quadratic in the module's statement count, which on `mesh 4 13`
is most of a second. -/
def groupByName (xs : Array Signal) : NameMap (Array Nat) := Id.run do
  let mut m : NameMap (Array Nat) := {}
  for h : i in [0 : xs.size] do
    let k := xs[i].name
    m := m.insert k (((m.find? k).getD #[]).push i)
  return m

/-- A combinational loop, as a path `[s₀, s₁, .., s₀]` in which each signal's value depends on
the one before it, or `none`.

One node per (block, output), leaving out outputs that are state rather than wires -- a
combinational memory write is a port, which the lowering refuses separately, and holds the
memory's other words, which is not a dependency within the tick. There is an edge from node `m` to node `n` when `m`'s output
overlaps a signal `n` depends on. A loop is a cycle in that graph: Kahn's algorithm removes every
node not on or behind one, and the path is recovered by walking predecessors among what is left,
which always has one. -/
def combLoop? (arrays : List (Name × List Nat × Nat)) (held : NameSet) (procs : List Process) :
    Option (List Signal) := Id.run do
  let nodes : Array (Signal × List Signal) :=
    (procs.filter (!·.isSequential)).toArray.flatMap fun p =>
      ((p.depSummary arrays).filter (!held.contains ·.1.name)).toArray
  let n := nodes.size
  -- Outputs grouped by declaration name, so an edge is found by scanning one group rather than
  -- every node.
  let byName := groupByName (nodes.map (·.1))
  let mut preds : Array (Array Nat) := Array.replicate n #[]
  let mut succs : Array (Array Nat) := Array.replicate n #[]
  for j in [0 : n] do
    let mut ps : Array Nat := #[]
    for d in nodes[j]!.2 do
      for i in (byName.find? d.name).getD #[] do
        if nodes[i]!.1.overlaps d && !ps.contains i then ps := ps.push i
    preds := preds.set! j ps
    for i in ps do
      succs := succs.set! i ((succs[i]!).push j)
  let mut indeg : Array Nat := preds.map (·.size)
  let mut ready : List Nat := (List.range n).filter (indeg[·]! == 0)
  let mut gone : Array Bool := Array.replicate n false
  for _ in [0 : n] do
    match ready with
    | [] => break
    | i :: rest =>
      ready := rest
      gone := gone.set! i true
      for j in succs[i]! do
        indeg := indeg.set! j (indeg[j]! - 1)
        if indeg[j]! == 0 then ready := j :: ready
  let some start := (List.range n).find? (!gone[·]!) | return none
  -- Walk backwards: every node left has a predecessor left, so within `n` steps a node repeats.
  let mut path : List Nat := [start]
  let mut cur := start
  for _ in [0 : n + 1] do
    match preds[cur]!.toList.find? (!gone[·]!) with
    | none => break
    | some p =>
      if path.contains p then
        -- `path` is newest first, so `p .. cur` reversed is the loop in dependency order.
        let loop := p :: (path.takeWhile (· != p))
        return some ((loop ++ [p]).map (nodes[·]!.1))
      path := p :: path
      cur := p
  return none

/-! ### Latches -/


/-- The first output of a combinational block that some path through the block leaves
unassigned, with the block. Only wires are considered: a memory is state written through a port,
so a combinational memory write is not a latch, and the lowering refuses it separately. -/
def latch? (arrays : List (Name × List Nat × Nat)) (held : NameSet) (procs : List Process) :
    Option (Signal × Process) := Id.run do
  for p in procs.filter (!·.isSequential) do
    let always := Stmt.assignsAlwaysList p.body
    for t in Signal.nub (Stmt.targetsList p.body) do
      if !held.contains t.name && !coveredBy arrays always t then return some (t, p)
  return none

/-! ### Reads after a write on some paths -/

/-- The first of `us` that an earlier write in the block may assign and does not assign on every
path. `possible` is what earlier statements may write, `definite` what they write on every path. -/
def partialAmong (arrays : List (Name × List Nat × Nat)) (possible definite : List Signal)
    (us : List Signal) : Option Signal :=
  us.find? fun u => possible.any (·.overlaps u) && !coveredBy arrays definite u

mutual

/-- The first read in a statement whose value depends on which path the block took to reach it. -/
def Stmt.partialRead? (arrays : List (Name × List Nat × Nat)) (possible definite : List Signal) :
    Stmt → Option Signal
  | .if_ c t f =>
      (partialAmong arrays possible definite c.uses).or
        ((Stmt.partialReadList? arrays possible definite t).or
          (Stmt.partialReadList? arrays possible definite f))
  | s => partialAmong arrays possible definite s.uses
termination_by structural s => s

def Stmt.partialReadList? (arrays : List (Name × List Nat × Nat))
    (possible definite : List Signal) : List Stmt → Option Signal
  | [] => none
  | s :: rest =>
      (Stmt.partialRead? arrays possible definite s).or
        (Stmt.partialReadList? arrays (possible ++ s.targets) (definite ++ s.assignsAlways) rest)
termination_by structural ss => ss

end

/-- The first read in a combinational block of a signal that an earlier statement in the block
assigns on some paths and not others, with the block.

On a path that assigned it the read sees the block's own write; on the others it sees the value
the signal ends the settle with. The fixed point computes that mixture, but no single order of the
statements does -- the read has to come after the conditional write for one path and after the
signal's final write for the other -- so the compiled evaluator and the lowering cannot agree with
it. `if c { s = 1; } y = s; s = 2;` is the shape, and so is `a[0] = 0; y = a[i];`, where the
element written and the element read coincide only for some `i`. -/
def partialRead? (arrays : List (Name × List Nat × Nat)) (procs : List Process) :
    Option (Signal × Process) := Id.run do
  for p in procs.filter (!·.isSequential) do
    if let some u := Stmt.partialReadList? arrays [] [] p.body then return some (u, p)
  return none

/-! ### Undriven wires -/

/-- The first signal that nothing drives and something needs: a read with no driver, or a wire
that is never assigned. Names in `free` -- inputs, memories, registers -- hold a value without a
driver.

An array read through a dynamic index reads every element, so each element needs a driver. -/
def undriven? (arrays : List (Name × List Nat × Nat)) (free : NameSet) (wires : List Signal)
    (procs : List Process) : Option Signal := Id.run do
  let targets := (procs.flatMap Process.targets).toArray
  let byName := groupByName targets
  let driven (u : Signal) : Bool :=
    let group := ((byName.find? u.name).getD #[]).map (targets[·]!)
    group.any (·.covers u) ||
      match u, arrays.lookup u.name with
      | .elem a pre, some (dims, _) =>
          (elementsUnder dims pre).all fun i => group.any (·.overlaps (.elem a i))
      | .sig _, _ => group.any (·.overlaps u)
      | _, _ => false
  for u in (procs.flatMap fun p => Stmt.usesList p.body) ++ wires do
    if !free.contains u.name && !driven u then return some u
  return none

/-- The names that hold a value without a combinational driver: inputs, memories, and registers
-- anything an `always` block writes, and a declared `reg` that nothing assigns, which keeps its
power-up value. A `reg` a combinational process assigns is a wire whatever its declaration says;
`Module.checkKinds` reports the declaration, and a module built by hand may not have been
checked.

A list rather than a `NameSet`, since `Module.settle` reaches it through `Module.wireSignals` and
the kernel does not reduce a `NameSet` lookup. -/
def Module.heldList (m : Module) : List Name :=
  let seq := ((m.body.filter (·.isSequential)).flatMap Process.targets).map Signal.name
  let comb := ((m.body.filter (!·.isSequential)).flatMap Process.targets).map Signal.name
  let regs := (m.kinds.filter fun (x, k) => k == .reg && !comb.contains x).map (·.1)
  m.inputs.map Port.name ++ m.mems.map (·.1) ++ regs ++ seq

/-- `heldList` as a set, for the callers that test membership often. -/
def Module.heldNames (m : Module) : NameSet :=
  m.heldList.foldl NameSet.insert {}

/-- The signals a settle defines: everything a combinational process assigns, every declared
`wire`, and every output, less `heldNames`. An array is listed whole. Each is ⊥ at the start of a
tick and must have a value at the end of one, so each needs a driver whether or not anything reads
it.

Decided per declaration, as the lowering decides wire or register: an array an `always` block
writes any element of is state throughout. -/
def Module.wireSignals (m : Module) : List Signal :=
  let state := m.heldList
  let comb := ((m.body.filter (!·.isSequential)).flatMap Process.targets).map Signal.name
  let declared := (m.kinds.filter (·.2 == .wire)).map (·.1)
  let outs := m.outputs.map Port.name
  let names := (comb ++ declared ++ outs).eraseDups.filter (!state.contains ·)
  let arrays := m.allArrays.map (·.1)
  names.map fun x => if arrays.contains x then .elem x [] else .sig x

end CircuitHdl
