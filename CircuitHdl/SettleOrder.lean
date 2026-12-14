-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Core
import CircuitHdl.Clocks

/-!
Dependency order for combinational logic.

The compiled evaluator in `CircuitHdl.Plan` makes a **single ordered pass** over the combinational
statements, and the lowering in `CircuitHdl.Circt` walks them once in the same order. Both are
therefore only correct if a statement comes after everything that drives its inputs.
`Module.settle` is not one of them: it runs the combinational blocks to a fixed point, with every
wire ⊥ at the start, and visits them in an order of its own that is an optimisation only. This
order is what lets one pass reach that fixed point, and on a module `Module.check` accepts it
does.

Until the mesh, every design in this package satisfied the single-pass assumption by construction
-- `Item.processes` keeps source order, and a human writing a datapath writes it front to back --
so the assumption was recorded in a doc comment on `Item.processes` and nothing enforced it.

**The mesh is the first design for which no source order exists.** A switch's combinational logic
drives `oJ.valid` *downstream* and reads `oJ.ready` back *upstream*, so for any two adjacent
switches each must precede the other. The obstruction is not the designer's: it is that the unit
of ordering was the process, and a flattened instance is one process.

So ordering has to happen at the granularity of the individual statement, which is what this file
does. The graph is over signals: a statement that assigns `x` must run before every statement that
reads `x`. The two directions of a handshake use disjoint signals, so the graph is acyclic even
where the process graph is not, and one pass then suffices.

**Registering the switch's ports did not make this unnecessary**, which is worth saying because it
looks as though it should have. Registers removed the combinational *cycle*; the ordering problem
is separate and remains. `l000_ready` is still driven by switch `(1,0)` and read by switch `(0,0)`,
and `(0,0)`'s statements still come first. Reverting `SettleOrder.of` to the identity loses packets
in three of the scenarios in `CircuitHdlTest/Mesh.lean`.

### What the two failures looked like

Worth recording, because they are different and only one of them is loud. Both predate the fixed
point, under which the first is a ⊥ and an error:

- Under `Module.settle` an undriven read returned the signal's *previous* value, so the mesh worked
  but every `ready` arrived one tick late -- a performance bug wearing the clothes of a
  latency figure, and nothing in a delivery test would call it wrong.
- Under the lowering it is worse. `Circt.lean`'s `lookupVal` falls back to a constant zero for a
  signal nothing has bound yet, so a backward path became a **hard-wired zero**: the flit crossed
  the mesh and the source was never told it had been accepted.

The second is why this is a correctness fix and not a tidy-up. It is also exactly the disjointness
`AGENTS.md` claims for the three layers -- the netlist found a divergence the evaluator hid.

### Cycles

A genuine combinational cycle has no order. Rather than fail, `SettleOrder.of` emits the
statements it could not order last, in source order, and names the signals that forced it in
`SettleOrder.unresolved`. `Module.check` refuses every such design first, from each block's
dependencies in `CircuitHdl.CombGraph`, and `Module.compile` and `Module.toVeir` refuse a
non-empty `unresolved` as well, in case the two ever disagree about what a loop is.
-/

namespace CircuitHdl

open Lean

/-! ### What a statement reads -/

mutual

/-- Every signal an expression reads. Memories count: `mem[addr]` depends on the writes to `mem`
that precede it, the same way a wire depends on its driver. -/
def Expr.uses : Expr → List Signal
  | .var x => [.sig x]
  | .lit _ _ => []
  | .bin _ _ a b => a.uses ++ b.uses
  | .cmp _ _ a b => a.uses ++ b.uses
  | .not _ a => a.uses
  | .shift _ _ a _ => a.uses
  | .mux c t f => c.uses ++ t.uses ++ f.uses
  | .concat a b => a.uses ++ b.uses
  | .slice a _ _ => a.uses
  | .index m _ a => .sig m :: a.uses
  | .elem a _ _ i => [.elem a i]
  -- A dynamic read is a mux over every element, so it waits on all of them.
  | .select a _ _ idx => .elem a [] :: Expr.usesList idx
termination_by structural e => e

/-- `Expr.uses` over a list, spelled out rather than as `flatMap` so that the recursion is
structural: through `flatMap` Lean compiles it by well-founded recursion, which the kernel does
not unfold, and `Module.settle` reaches this. -/
def Expr.usesList : List Expr → List Signal
  | [] => []
  | e :: rest => e.uses ++ Expr.usesList rest
termination_by structural es => es

end

mutual

/-- Every signal a statement reads.

An `if` reads its condition and everything either arm reads, mirroring `Stmt.targets`, which
counts what either arm *writes*. Treating the whole `if` as one node is what keeps the two
consistent: scheduling an arm independently of its condition would be meaningless. -/
def Stmt.uses : Stmt → List Signal
  | .assign _ e => e.uses
  | .store _ _ addr data => addr.uses ++ data.uses
  | .setElem _ _ _ _ data => data.uses
  -- Only the address and the data. The *netlist's* decoder also reads each element, to hold the
  -- ones it does not write -- which is a latch, and why a combinational `setDyn` is refused by
  -- the lowering rather than ordered here.
  | .setDyn _ _ _ idx data => Expr.usesList idx ++ data.uses
  -- An array copy reads the whole source place and writes the whole destination one, both at
  -- prefix granularity, so neither has to be expanded element by element.
  | .assignArr _ src => [src.signal]
  | .if_ c t f => c.uses ++ Stmt.usesList t ++ Stmt.usesList f

def Stmt.usesList : List Stmt → List Signal
  | [] => []
  | s :: rest => s.uses ++ Stmt.usesList rest

end

/-! ### The schedule -/

/-- `d` names every element `t` names. `Signal.overlaps` asks whether they share one. -/
def Signal.covers : Signal → Signal → Bool
  | .sig x, .sig y => x == y
  | .elem a i, .elem b j => a == b && i.isPrefixOf j
  | _, _ => false

/-- Every element index under `prefix` of an array of shape `dims`, or `none` when the prefix
is not a prefix of the shape. -/
def elementsUnder (dims pre : List Nat) : List (List Nat) :=
  let rest := dims.drop pre.length
  (List.range (cellSize rest)).map fun k => pre ++ rowMajorIndex rest k

/-- `cover` names every element of `t`: one signal covers it, or, for an array, every element
under `t`'s prefix is covered by one. -/
def coveredBy (arrays : List (Name × List Nat × Nat)) (cover : List Signal) (t : Signal) : Bool :=
  cover.any (·.covers t) ||
    match t, arrays.lookup t.name with
    | .elem a pre, some (dims, _) =>
        (elementsUnder dims pre).all fun i => cover.any (·.covers (.elem a i))
    | _, _ => false

mutual

/-- The signals a statement assigns on **every** path. A dynamic write assigns no element for
certain, and a memory write is a port rather than an assignment, so neither counts. -/
def Stmt.assignsAlways : Stmt → List Signal
  | .if_ _ t f =>
      let onT := Stmt.assignsAlwaysList t
      let onF := Stmt.assignsAlwaysList f
      onT.filter (fun x => onF.any (·.covers x)) ++ onF.filter (fun x => onT.any (·.covers x))
  | .setDyn .. => []
  | .store .. => []
  | s => s.targets
termination_by structural s => s

def Stmt.assignsAlwaysList : List Stmt → List Signal
  | [] => []
  | s :: rest => Stmt.assignsAlways s ++ Stmt.assignsAlwaysList rest
termination_by structural ss => ss

end

mutual

/-- What a statement reads from outside itself: for an `if`, the condition and whatever each arm
reads before the arm has assigned it on every path. A read an arm covers by its own earlier write
is internal to the statement, and counting it makes an `if` that writes `a` and then reads it look
like a statement reading its own output -- a loop where there is none. -/
def Stmt.extUses (arrays : List (Name × List Nat × Nat)) : Stmt → List Signal
  | .if_ c t f => c.uses ++ Stmt.extUsesList arrays [] t ++ Stmt.extUsesList arrays [] f
  | s => s.uses
termination_by structural s => s

/-- `Stmt.extUses` over a sequence, given what the sequence has already assigned on every path. -/
def Stmt.extUsesList (arrays : List (Name × List Nat × Nat)) (written : List Signal) :
    List Stmt → List Signal
  | [] => []
  | s :: rest =>
      (Stmt.extUses arrays s).filter (!coveredBy arrays written ·) ++
        Stmt.extUsesList arrays (written ++ s.assignsAlways) rest
termination_by structural ss => ss

end

/-- Combinational statements in an order where each one's inputs are already driven.

`steps` is what the compiled evaluator and the lowering walk. `unresolved` is empty for every design that
has a valid order; when it is not, the statements naming those signals sit at the end of `steps`
in source order and read stale values, which is what happened everywhere before this existed. -/
structure SettleOrder where
  steps : List Stmt
  /-- Signals in a combinational cycle, so that no order drives them before they are read. -/
  unresolved : List Signal
  deriving Repr

namespace SettleOrder

-- `Array.get!` wants these, and the schedule indexes arrays of statements throughout. The
-- witnesses are never reached: every index comes from `[0 : n]` over an array of size `n`.
private instance : Inhabited Expr := ⟨.lit 0 0⟩
private instance : Inhabited Stmt := ⟨.assign .anonymous (.lit 0 0)⟩

/-- Dedup, preserving first occurrence. The lists here are short -- a statement's operands -- and
`Signal` has no `Ord` instance that would make sorting cheaper. -/
private def nub (xs : List Signal) : List Signal :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Order `stmts` so every statement follows the statements that drive it.

`blocks` are the combinational processes' bodies, in source order: whether a read sees an earlier
write or the final value depends on which block it is in.

Kahn's algorithm over the signal graph, taking the **lowest-numbered** ready statement at each
step. That tie-break is what makes the schedule stable: a statement list that is already in
dependency order comes back unchanged, so every design that worked before this function existed
produces exactly the IR and exactly the trace it produced before. -/
def of (arrays : List (Name × List Nat × Nat)) (blocks : List (List Stmt)) : SettleOrder :=
  Id.run do
  let stmts := blocks.flatten
  let n := stmts.length
  let arr := stmts.toArray
  -- Which block each statement came from. Blocking assignment is sequential *within* a block, so
  -- whether a read sees an earlier write or the block's final value depends on it.
  let blockOf : Array Nat :=
    (blocks.zipIdx.flatMap fun (b, k) => b.map fun _ => k).toArray
  let targets := arr.map (fun s => nub s.targets)
  let uses := arr.map (fun s => nub (s.extUses arrays))
  -- What each statement assigns on every path. A read is covered by the earlier writes in its
  -- block only if these cover it, together: a write on one path covers nothing, and two element
  -- writes cover an array read only between them.
  let definite := arr.map Stmt.assignsAlways

  -- How many statements assign each signal, and which statements read each *declaration*. The
  -- reader index is keyed by name rather than by signal because a write to `a[3]` has to find the
  -- statements that read `a` dynamically as well as those that read `a[3]`.
  -- Which statements *write* each declaration, for the write-after-write edges below. Keyed by
  -- name for the reader index's reason: a write to `a[3]` and a dynamic write to `a` collide, and
  -- only a scan within the name can tell.
  let mut writers : Std.HashMap Name (Array Nat) := {}
  for i in [0 : n] do
    let mut seenW : List Name := []
    for t in targets[i]! do
      let k := t.name
      if !seenW.contains k then
        seenW := k :: seenW
        writers := writers.insert k ((writers.getD k #[]).push i)
  -- **The graph, built once.** `preds` and `succs` are two views of one edge set, so the
  -- readiness count below is *derived* from the edges rather than restated beside them. That
  -- distinction is the whole reason this is shaped the way it is: Kahn's algorithm tests
  -- `indeg = 0`, and when the increment and the decrement each decide for themselves what an edge
  -- is, the two can disagree -- a count left too high is a cycle that is not there, and one left
  -- too low schedules a statement before its driver. This file carried exactly that bug once, in
  -- the reader index: a statement reading several elements of one array was listed once per
  -- element, its count reached zero after the *first* driver completed, and it ran early. That is
  -- not a cycle, so `unresolved` stayed empty and nothing noticed.
  --
  -- Two kinds of edge, and an edge is recorded **once** however many signals justify it.
  --
  -- *Read after write*, and its converse. Where a read lands depends on the writes to the same
  -- signal in the reader's own block:
  --
  -- - **Earlier writes in the block covering the read**: blocking assignment says the read sees
  --   them. It waits for each of them, and every *later* write in the block waits for it -- a
  --   write-after-read edge, without which the later write could run first and land under the
  --   read. `y = 1; o = y; y = 9;` gives `o = 1`.
  -- - **Otherwise** the read sees the value the signal has at the end of the settle, so it waits
  --   for every writer, in its block or not. A statement writing what it reads then waits for
  --   itself, which is a loop: `a = a | x` with nothing before it reads `a` before anything has
  --   defined it this tick.
  --
  -- *Write after write.* A signal driven more than once has only the sequential meaning blocking
  -- assignment gives it, so its drivers keep their source order. Nothing flows along such an edge;
  -- it exists so that last-write-wins means what it says. Without it the sort is free to run a
  -- later write first and let an earlier one land on top, which is a wrong answer rather than a
  -- reported cycle -- `lateWrite` in `CircuitHdlTest/SettleOrder.lean` is that case.
  let mut preds : Array (Array Nat) := Array.replicate n #[]
  let mut war : Array (Array Nat) := Array.replicate n #[]
  for i in [0 : n] do
    let mut ps : Array Nat := #[]
    for u in uses[i]! do
      let ws := (writers.getD u.name #[]).filter fun j => targets[j]!.any (·.overlaps u)
      let earlier := ws.filter fun j => j < i && blockOf[j]! == blockOf[i]!
      let covered := coveredBy arrays (earlier.toList.flatMap (definite[·]!)) u
      for j in ws do
        let later := j > i && blockOf[j]! == blockOf[i]!
        if covered then
          if j < i && blockOf[j]! == blockOf[i]! || blockOf[j]! != blockOf[i]! then
            if !ps.contains j then ps := ps.push j
          else if later && !war[i]!.contains j then war := war.modify i (·.push j)
        else if !ps.contains j then ps := ps.push j
    for t in targets[i]! do
      for j in writers.getD t.name #[] do
        if j < i && (targets[j]!.any (·.overlaps t)) && !ps.contains j then ps := ps.push j
    preds := preds.set! i ps
  for i in [0 : n] do
    for j in war[i]! do
      if !preds[j]!.contains i then preds := preds.modify j (·.push i)
  let mut succs : Array (Array Nat) := Array.replicate n #[]
  for i in [0 : n] do
    for j in preds[i]! do
      succs := succs.modify j (·.push i)

  let mut indeg : Array Nat := preds.map (·.size)

  let mut done : Array Bool := Array.replicate n false
  let mut out : Array Stmt := #[]
  let mut lo := 0
  for _ in [0 : n] do
    -- The lowest-numbered statement that is ready. `lo` only moves forward, so a list already in
    -- dependency order costs one scan overall rather than one per statement.
    while lo < n && done[lo]! do
      lo := lo + 1
    let mut pick : Option Nat := none
    for i in [lo : n] do
      if !done[i]! && indeg[i]! == 0 then
        pick := some i
        break
    match pick with
    | none => break                       -- everything left is in a cycle
    | some i =>
      done := done.set! i true
      out := out.push arr[i]!
      -- One decrement per edge out of this statement. There is nothing to get wrong here any
      -- more: the edges are the same ones the count was taken from.
      for j in succs[i]! do
        indeg := indeg.set! j (indeg[j]! - 1)

  if out.size == n then
    return { steps := out.toList, unresolved := [] }

  -- A cycle. Keep the stuck statements in source order after the ordered prefix, and report the
  -- signals holding them there: read by something unscheduled and written by something
  -- unscheduled. A signal that is merely read by the stuck set is not at fault -- its driver ran.
  let mut stillWritten : List Signal := []
  for i in [0 : n] do
    if !done[i]! then
      for t in targets[i]! do
        if !stillWritten.contains t then stillWritten := stillWritten ++ [t]
  let mut stuck : Array Stmt := #[]
  let mut bad : List Signal := []
  for i in [0 : n] do
    if !done[i]! then
      stuck := stuck.push arr[i]!
      for u in uses[i]! do
        if (stillWritten.any (·.overlaps u)) && !bad.contains u then bad := bad ++ [u]
  return { steps := out.toList ++ stuck.toList, unresolved := bad }

end SettleOrder

/-- The module's combinational statements, in dependency order.

Flattening every combinational process into one statement list is sound because a combinational
process has no sensitivity list and assigns with blocking semantics, so the process boundary
carried no meaning that statement order does not. It is also the point: the boundary is precisely
what could not be ordered. -/
def Module.settleOrder (m : Module) : SettleOrder :=
  SettleOrder.of m.allArrays ((m.body.filter (!Process.isSequential ·)).map Process.body)

end CircuitHdl
