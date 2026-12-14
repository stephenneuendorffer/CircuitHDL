-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Core
import CircuitHdl.Width
import CircuitHdl.SettleOrder

/-!
Denotational semantics for the circuit HDL, over core `BitVec`.

The AST is untyped -- widths are `Nat` fields rather than type indices -- so a runtime value carries
its own width, and evaluation returns `Except` for the cases the width analysis in
`CircuitHdl.Width` rules out statically. The error type is shared with that analysis: every
way evaluation can fail is already one of its constructors.

### Blocking versus non-blocking

This is where the `ProcKind` split in the AST becomes semantically real:

- A **combinational** process runs its statements in order, each assignment immediately visible to
  the statements after it.
- A **sequential** process uses Verilog's non-blocking semantics: every right-hand side -- and every
  `if` condition -- is evaluated against the state as it was at the clock edge, and all updates land
  together at the end.

So `a = b; b = a;` swaps `a` and `b` inside `always @posedge(clk)`, and in `always_comb` assigns
`b` its own value -- a loop, which `Module.check` refuses.

### Settling

A combinational block is not run once in a fixed order. Every wire is ⊥ when a settle starts and
the blocks run to a least fixed point; see the section on settling below.
-/

namespace CircuitHdl

open Lean

/-! ### Values -/

/-- A runtime value: some number of bits, together with how many. -/
structure Value where
  width : Nat
  bits : BitVec width

namespace Value

/-- Written by hand rather than derived: `bits`'s type depends on `width`. -/
instance : Repr Value := ⟨fun v _ => repr v.bits⟩

/-- Comparing `toNat` sidesteps dependent equality and is all the tests need. -/
instance : BEq Value := ⟨fun a b => a.width == b.width && a.bits.toNat == b.bits.toNat⟩

def ofNat (w n : Nat) : Value := ⟨w, BitVec.ofNat w n⟩

def toNat (v : Value) : Nat := v.bits.toNat

/-- View a value at an expected width, failing if it does not have that width. -/
def atWidth (v : Value) (w : Nat) (ctx : String) : Except EvalError (BitVec w) :=
  if h : v.width = w then .ok (BitVec.cast h v.bits)
  else .error (.check (.widthMismatch ctx w v.width))

/-- Viewing a value at the width it was built with always succeeds, and changes nothing.

Stated over the *constructor* rather than as `v.atWidth v.width`, so that it matches a goal where
the width is a literal: `simp` compares the second argument syntactically, and `1` is not
`(Value.mk 1 b).width` to it. -/
@[simp] theorem atWidth_mk (w : Nat) (x : BitVec w) (ctx : String) :
    (Value.mk w x).atWidth w ctx = .ok x := by
  simp [Value.atWidth]

/-- A conditional between two values of one width is that width holding a conditional.

`bits` is a *dependent* projection -- its type mentions `width` -- so `apply_ite Value.bits` does
not typecheck and `simp` cannot push a projection through the `ite` that `Expr.eval` builds for a
mux. Rewriting the `ite` at the `Value` level first is what gets a `BitVec` goal out of a design
with a mux in it, which is every design worth proving anything about. -/
@[simp] theorem ite_mk {c : Prop} [Decidable c] {w : Nat} {p q : BitVec w} :
    (if c then Value.mk w p else Value.mk w q) = Value.mk w (if c then p else q) := by
  split <;> rfl

end Value

/-! ### State -/

/-- What a name holds: either one value, or several.

A memory and an array share the second shape, and deliberately so -- a name holding `n` values is
all either of them is at run time. What distinguishes them is how they may be accessed and what
they are built as, both of which live in the declarations, exactly as the declarations are already
what tell `mem[addr]` from the bit select `x[3]`. -/
inductive Cell where
  | sig : Value → Cell
  | mem : List Value → Cell
  deriving Repr

/-- A scalar can stand in for a cell, so a state can still be written `[(`a, Value.ofNat 8 12)]`. -/
instance : Coe Value Cell := ⟨Cell.sig⟩

/-- What each name currently holds. Mirrors `Env` and `MemEnv`, which hold their shapes. -/
abbrev State := List (Name × Cell)

namespace State

def get? (σ : State) (x : Name) : Except EvalError Value :=
  match σ.lookup x with
  | some (.sig v) => .ok v
  | some (.mem _) => .error (.check (.notAMemory x))
  | none => .error (.check (.unbound x))

/-- Read one word of a memory. -/
def getMem? (σ : State) (x : Name) (i : Nat) : Except EvalError Value :=
  match σ.lookup x with
  | some (.mem ws) =>
      match ws[i]? with
      | some v => .ok v
      | none => .error (.indexOutOfRange x i ws.length)
  | some (.sig _) => .error (.check (.notAMemory x))
  | none => .error (.check (.unboundMem x))

/-- Every word of an array viewed at width `w`, for a read whose index cannot leave it. -/
def getMemAt? (σ : State) (x : Name) (w : Nat) : Except EvalError (List (BitVec w)) :=
  match σ.lookup x with
  | some (.mem ws) => go ws
  | some (.sig _) => .error (.check (.notAMemory x))
  | none => .error (.check (.unboundMem x))
where
  go : List Value → Except EvalError (List (BitVec w))
    | [] => .ok []
    | v :: vs => do return (← v.atWidth w s!"element of array '{x}'") :: (← go vs)

/-- Write one word of a memory, leaving the rest alone. -/
def setMem (σ : State) (x : Name) (i : Nat) (v : Value) : Except EvalError State :=
  match σ.lookup x with
  | some (.mem ws) =>
      if i < ws.length then
        .ok (σ.map fun (y, c) => if y == x then (y, .mem (ws.set i v)) else (y, c))
      else .error (.indexOutOfRange x i ws.length)
  | some (.sig _) => .error (.check (.notAMemory x))
  | none => .error (.check (.unboundMem x))

/-- Replace a cell in place, so repeated assignment does not grow the list, and declaration order
is preserved so test output stays readable. -/
def setCell (σ : State) (x : Name) (c : Cell) : State :=
  if σ.any (·.1 == x) then σ.map (fun (y, u) => if y == x then (y, c) else (y, u))
  else σ ++ [(x, c)]

/-- Update a scalar signal. -/
def set (σ : State) (x : Name) (v : Value) : State := σ.setCell x (.sig v)

/-- Update a signal, requiring the new value to have the width the signal already holds. This is
what keeps a state well-formed with respect to the module's declarations. -/
def setChecked (σ : State) (x : Name) (v : Value) : Except EvalError State := do
  let old ← σ.get? x
  if old.width = v.width then .ok (σ.set x v)
  else .error (.check (.widthMismatch s!"assignment to '{x}'" old.width v.width))

/-- Apply a batch of updates left to right. -/
def apply (σ : State) (updates : State) : State :=
  updates.foldl (fun s (x, c) => s.setCell x c) σ

/-! ### Reading a state back after writing it

A combinational process is a *sequence* of blocking assignments, so anything proved about one
has to say what the statements after an assignment read. `CircuitHdl.SelectChain` needed none of
this -- it reasons about a single `Expr.eval` -- and these lemmas are what take the same style of
proof from one expression to a whole process.

**They are the way in for `simp`.** `State.get?` is a `List.lookup` whose `BEq Name` lands in
a `match` scrutinee, and `simp` will not evaluate one there, which is the blocker `AGENTS.md`
already records for `Module.check`. A `simp` proof therefore reduces the statement list against
an abstract `σ` carrying hypotheses, exactly as `State.HoldsArray` does one module over, and a
`#guard` beside it checks the list against `Module.settle`.

The kernel has the evaluation `simp` lacks. Over a state given as a literal list with symbolic
`BitVec` leaves it reduces `Module.settle` and `Module.stepClock` themselves, by `kernel_rfl`;
`CircuitHdlTest/Riscv/DivTick.lean` is the instance. `Module.settleOrder` remains out of reach,
since `SettleOrder.of` builds a `Std.HashMap` -- see `AGENTS.md` for why. -/

/-- Everything here is `do` notation over `Except`, so a successful step has to get out of the
way before the next one is visible. -/
@[simp] theorem _root_.Except.bind_ok {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x : Except ε α) >>= f = f x := rfl

/-- A map that rewrites values and leaves keys alone commutes with a lookup. Both branches of
`setCell` are of that shape, which is why this is stated once rather than per branch. -/
private theorem lookup_map_key_preserving (σ : State) (g : Name → Cell → Cell) (y : Name) :
    (σ.map (fun p => (p.1, g p.1 p.2))).lookup y = (σ.lookup y).map (g y) := by
  induction σ with
  | nil => rfl
  | cons p t ih =>
    cases hb : y == p.1 with
    | true =>
      have : y = p.1 := by simpa using hb
      simp [List.lookup, this]
    | false => simp [List.lookup, hb, ih]

/-- The guard `setCell` branches on, as a statement about the lookup it is guarding. -/
private theorem any_iff_lookup (σ : State) (x : Name) :
    (σ.any (·.1 == x)) = true ↔ (σ.lookup x).isSome = true := by
  induction σ with
  | nil => simp [List.lookup]
  | cons p t ih =>
    cases hb : x == p.1 with
    | true =>
      have h1 : (p.1 == x) = true := by simpa [BEq.comm] using hb
      simp [List.lookup, hb, h1]
    | false =>
      have h1 : (p.1 == x) = false := by
        cases h2 : p.1 == x
        · rfl
        · simp_all [BEq.comm]
      simp [List.lookup, hb, h1, ih]

/-- `setCell`'s rewriting branch with the key factored out of the conditional, which is the shape
the lookup lemma above matches. The two sides differ only in where the `ite` sits. -/
private theorem setCell_map_eq (x : Name) (c : Cell) :
    (fun (p : Name × Cell) => if p.1 == x then (p.1, c) else (p.1, p.2))
      = (fun p => (p.1, if p.1 == x then c else p.2)) := by
  funext p; split <;> rfl

/-- Writing a cell and reading it back gives what was written, **whichever branch `setCell`
took**: present, every matching entry is rewritten; absent, it is appended to a list that did not
contain the name. -/
theorem lookup_setCell_self (σ : State) (x : Name) (c : Cell) :
    (σ.setCell x c).lookup x = some c := by
  unfold State.setCell
  split
  · rename_i h
    rw [setCell_map_eq, lookup_map_key_preserving σ (fun k v => if k == x then c else v) x]
    have hs : (σ.lookup x).isSome = true := (any_iff_lookup σ x).mp h
    cases hl : σ.lookup x with
    | none => simp [hl] at hs
    | some v => simp
  · rename_i h
    have hn : σ.lookup x = none := by
      cases hl : σ.lookup x with
      | none => rfl
      | some v => exact absurd ((any_iff_lookup σ x).mpr (by simp [hl])) (by simpa using h)
    simp [List.lookup_append, hn, List.lookup]

/-- Writing one cell leaves every other name alone. -/
theorem lookup_setCell_ne (σ : State) (x y : Name) (c : Cell) (hxy : y ≠ x) :
    (σ.setCell x c).lookup y = σ.lookup y := by
  unfold State.setCell
  split
  · rw [setCell_map_eq, lookup_map_key_preserving σ (fun k v => if k == x then c else v) y]
    cases hl : σ.lookup y <;> simp [hxy]
  · have hb : (y == x) = false := by simpa using hxy
    simp [List.lookup_append, List.lookup, hb]

@[simp] theorem get?_set_self (σ : State) (x : Name) (v : Value) :
    (σ.set x v).get? x = .ok v := by
  simp [State.get?, State.set, lookup_setCell_self]

@[simp] theorem get?_set_ne (σ : State) (x y : Name) (v : Value) (h : y ≠ x) :
    (σ.set x v).get? y = σ.get? y := by
  simp [State.get?, State.set, lookup_setCell_ne σ x y _ h]

/-- That `σ` holds `x` as a scalar of width `w` -- the one thing `setChecked` asks before it
writes, and so the one thing a proof has to carry from statement to statement.

The *value* is existential on purpose. A proof has the exact contents of the inputs it was handed
and of every wire it has already driven; for the rest, all that is needed to get past the width
check is that the declaration is present and is the right size, which is what
`Module.initState` arranges for every declared signal. -/
def Holds (σ : State) (x : Name) (w : Nat) : Prop :=
  ∃ v : BitVec w, σ.get? x = .ok (Value.mk w v)

@[simp] theorem Holds_set_self (σ : State) (x : Name) (w : Nat) (b : BitVec w) :
    (σ.set x (Value.mk w b)).Holds x w := ⟨b, by simp⟩

@[simp] theorem Holds_set_ne (σ : State) (x y : Name) (v : Value) (w : Nat) (h : y ≠ x) :
    (σ.set x v).Holds y w ↔ σ.Holds y w := by
  simp [State.Holds, h]


/-! ### Conformance: a state matching a module's declarations

`Holds` says one signal has one width; `Conforms` says a whole declaration list does. It is
what a proof about a design should carry instead of one `Holds` per wire -- the divider's step
lemma needed thirteen of them before this existed.

Structural rather than a quantifier over the list, so unfolding leaves one `Holds` per
declaration for `simp` to discharge rather than an instantiation to guess. -/


/-- `σ` conforms to a declaration list: every name present at its declared width. Structural,
so unfolding it leaves one `Holds` per declaration rather than a quantifier to instantiate. -/
def Conforms (σ : State) : List (Name × Nat) → Prop
  | [] => True
  | (x, w) :: rest => σ.Holds x w ∧ σ.Conforms rest

@[simp] theorem conforms_nil (σ : State) : σ.Conforms [] := trivial
@[simp] theorem conforms_cons (σ : State) (x : Name) (w : Nat) (rest : List (Name × Nat)) :
    σ.Conforms ((x, w) :: rest) ↔ σ.Holds x w ∧ σ.Conforms rest := Iff.rfl

/-- A signal has one width. Two `Holds` for the same name agree, which is what lets a write
of the declared width preserve every other declaration. -/
theorem Holds_unique (σ : State) (x : Name) (w₁ w₂ : Nat)
    (h₁ : σ.Holds x w₁) (h₂ : σ.Holds x w₂) : w₁ = w₂ := by
  obtain ⟨b₁, e₁⟩ := h₁
  obtain ⟨b₂, e₂⟩ := h₂
  rw [e₁] at e₂
  have e : Value.mk w₁ b₁ = Value.mk w₂ b₂ := by injection e₂
  exact congrArg Value.width e

/-- Writing a signal at the width it already holds preserves conformance -- which is exactly
the condition `setChecked` enforces, so a settle preserves it for free. -/
theorem Conforms_set (σ : State) (ds : List (Name × Nat)) (x : Name) (w : Nat) (b : BitVec w)
    (hx : σ.Holds x w) (h : σ.Conforms ds) : (σ.set x (Value.mk w b)).Conforms ds := by
  induction ds with
  | nil => trivial
  | cons d rest ih =>
      obtain ⟨y, wy⟩ := d
      obtain ⟨hy, hrest⟩ := h
      refine ⟨?_, ih hrest⟩
      by_cases hyx : y = x
      · subst hyx
        have : wy = w := Holds_unique σ y wy w hy hx
        subst this
        exact ⟨b, by simp⟩
      · exact (Holds_set_ne σ x y (Value.mk w b) wy hyx).mpr hy


/-- A successful `setChecked` writes at the width the signal already holds -- that is the whole
of what the check enforces -- so it preserves conformance. -/
theorem Conforms_setChecked (σ σ' : State) (ds : List (Name × Nat)) (x : Name) (v : Value)
    (h : σ.setChecked x v = .ok σ') (hc : σ.Conforms ds) : σ'.Conforms ds := by
  unfold State.setChecked at h
  cases hget : σ.get? x with
  | error e => rw [hget] at h; nomatch h
  | ok old =>
      rw [hget] at h
      simp only [Except.bind_ok] at h
      by_cases hw : old.width = v.width
      · rw [if_pos hw] at h
        injection h with h
        subst h
        have hx : σ.Holds x v.width := by
          refine ⟨hw ▸ old.bits, ?_⟩
          rw [hget]
          congr 1
          cases old
          cases hw
          rfl
        have hv : v = Value.mk v.width v.bits := rfl
        rw [hv]
        exact Conforms_set σ ds x v.width v.bits hx hc
      · rw [if_neg hw] at h
        simp at h

/-- A checked assignment at the declared width is an unchecked one. This is the rewrite that
turns a blocking block into a chain of `set`s. -/
@[simp] theorem setChecked_of_holds (σ : State) (x : Name) (w : Nat) (b : BitVec w)
    (h : σ.Holds x w) : σ.setChecked x (Value.mk w b) = .ok (σ.set x (Value.mk w b)) := by
  obtain ⟨old, hold⟩ := h
  simp [State.setChecked, hold]

end State

/-! ### Expressions -/

/-- Copy `count` values from one run of a cell to another, which is what an array assignment is:
row-major makes each place a contiguous run, so there is nothing cleverer to do than move them.

Both runs may be in the *same* cell -- `assign r[0] = r[1];` -- so every value is read before any
is written. -/
def State.copyRun (σ : State) (dst src : ArrRef) : Except EvalError State := do
  let vals ← (List.range src.count).mapM fun k => σ.getMem? src.name (src.base + k)
  (vals.zipIdx).foldlM (fun σ (v, k) => σ.setMem dst.name (dst.base + k) v) σ

/-- Fold a dynamic access's evaluated indices row-major, **checking each against its own
extent**.

Checking per dimension rather than once against `cellSize dims` is the whole reason `select`
carries the indices instead of a flat address the macro folded: `grid[0][7]` on a 4x4 is offset
7, which is in range for the sixteen elements and is element `[1][3]`. A flat bound hands back a
wrong value; this refuses.

It widens an already-pinned divergence, and knowingly: the netlist's mux chain has nowhere to put
an error and reads element 0 instead, so every index refused here is one the lowered design
answers. `CircuitHdlTest/Circt.lean` is where that is recorded. -/
def dynOffset (a : Name) (dims : List Nat) (idx : List Nat) : Except EvalError Nat :=
  go 0 dims idx
where
  go (k : Nat) : List Nat → List Nat → Except EvalError Nat
    | _, [] => .ok 0
    | [], _ => .ok 0
    | d :: ds, i :: is =>
        if i < d then do
          return i * (rowMajorStrides (d :: ds)).headD 1 + (← go (k + 1) ds is)
        -- A one-dimensional array's only index is its offset, so the older error already says
        -- everything; past that the *dimension* is what was exceeded and has to be named.
        else if dims.length = 1 then .error (.indexOutOfRange a i d)
        else .error (.dimOutOfRange a k i d)

/-- Whether each index's width confines it to its dimension, so that no value it can hold is out
of range: a five-bit index into thirty-two registers. Decided on widths alone. -/
def indicesFit : List Nat → List Nat → Bool
  | [], [] => true
  | d :: ds, w :: ws => decide (2 ^ w ≤ d) && indicesFit ds ws
  | _, _ => false

/-- View both operands of a binary operation at width `w`.

Public, unlike the other helpers here, because a proof about `.bin` or `.cmp` has to unfold it --
`CircuitHdl.SelectChain` reasons about what a comparison evaluates to. A `private` definition is
worse than inconvenient in that position: an unresolved identifier silently becomes an implicit
argument under `autoImplicit`, so the failure arrives as a confusing error about free variables
rather than as "unknown identifier". -/
def operands (sym : String) (w : Nat) (a b : Value) :
    Except EvalError (BitVec w × BitVec w) := do
  let a' ← a.atWidth w s!"left operand of {sym}"
  let b' ← b.atWidth w s!"right operand of {sym}"
  .ok (a', b')

mutual

/-- Evaluate an expression against the current state.

One case per rule in `Expr.width?`, using `Value.atWidth` wherever that rule demands an equality.
An oversized literal truncates rather than failing -- the checker rejects it statically, and
truncation is the sane total behaviour here. -/
def Expr.eval (σ : State) : Expr → Except EvalError Value
  | .var x => σ.get? x
  | .lit w n => .ok (Value.ofNat w n)
  | .bin op w a b => do
      let (a', b') ← operands op.symbol w (← Expr.eval σ a) (← Expr.eval σ b)
      match op.apply a' b' with
      | some v => .ok ⟨w, v⟩
      | none => .error (.divideByZero op.symbol)
  | .cmp op w a b => do
      let (a', b') ← operands op.symbol w (← Expr.eval σ a) (← Expr.eval σ b)
      .ok ⟨1, BitVec.ofBool (op.apply a' b')⟩
  | .not w a => do
      let a' ← (← Expr.eval σ a).atWidth w "operand of ~"
      .ok ⟨w, a'.not⟩
  | .shift op w a s => do
      let a' ← (← Expr.eval σ a).atWidth w s!"operand of {op.symbol}"
      .ok ⟨w, op.apply a' s⟩
  | .mux c t f => do
      let cv ← Expr.eval σ c
      let cb ← cv.atWidth 1 "mux condition"
      let tv ← Expr.eval σ t
      let fv ← Expr.eval σ f
      let fb ← fv.atWidth tv.width "mux branches"
      -- The choice is between the bits, beneath a width fixed by `tv`. Choosing between two
      -- `Value`s leaves the width of the result behind an `ite` on a symbolic condition, where
      -- every later width check stops the kernel.
      .ok ⟨tv.width, if cb = 1#1 then tv.bits else fb⟩
  | .concat a b => do
      let av ← Expr.eval σ a
      let bv ← Expr.eval σ b
      .ok ⟨av.width + bv.width, av.bits ++ bv.bits⟩
  | .slice e hi lo => do
      let ev ← Expr.eval σ e
      if lo ≤ hi && hi < ev.width then .ok ⟨hi - lo + 1, ev.bits.extractLsb hi lo⟩
      else .error (.check (.sliceRange hi lo ev.width))
  | .index m elemW addr => do
      let i ← Expr.eval σ addr
      let v ← σ.getMem? m i.toNat
      if v.width = elemW then .ok v
      else .error (.check (.widthMismatch s!"element of memory '{m}'" elemW v.width))
  | .elem a elemW ds i => do
      let v ← σ.getMem? a (rowMajorOffset ds i)
      if v.width = elemW then .ok v
      else .error (.check (.widthMismatch s!"element of array '{a}'" elemW v.width))
  -- An index past the end is an error here and element 0 in the netlist, where the mux chain has
  -- nowhere to put one. `CircuitHdlTest/Circt.lean` pins the divergence.
  --
  -- An index whose width confines it to the array needs no range check, and takes a path where
  -- every element is viewed at `elemW` first and the word chosen among the bits. That keeps the
  -- result's width a constant when the index is symbolic, which is what lets the kernel reduce a
  -- register-file read: the other path's range check and list lookup are both stuck on a
  -- symbolic offset. Both paths answer alike on any array whose elements all have width `elemW`.
  | .select a elemW ds idx => do
      let vs ← Expr.evalIndexValues σ idx
      if indicesFit ds (vs.map Value.width) then
        let bs ← σ.getMemAt? a elemW
        .ok ⟨elemW, bs.getD (rowMajorOffset ds (vs.map Value.toNat)) 0⟩
      else
        let off ← dynOffset a ds (vs.map Value.toNat)
        let v ← σ.getMem? a off
        if v.width = elemW then .ok v
        else .error (.check (.widthMismatch s!"element of array '{a}'" elemW v.width))

/-- A dynamic access's indices, as numbers, left to right.

Spelled out rather than `List.mapM` because `Expr.select` nests `List Expr`, and `mapM` over a
nested inductive makes the recursion **well-founded**, which does not reduce under `rfl`. The
same shape and the same reason as `Expr.widthList?`. -/
def Expr.evalIndices (σ : State) : List Expr → Except EvalError (List Nat)
  | [] => .ok []
  | e :: es => do return (← Expr.eval σ e).toNat :: (← Expr.evalIndices σ es)

/-- `Expr.evalIndices` keeping the values, whose widths `indicesFit` reads. -/
def Expr.evalIndexValues (σ : State) : List Expr → Except EvalError (List Value)
  | [] => .ok []
  | e :: es => do return (← Expr.eval σ e) :: (← Expr.evalIndexValues σ es)

end

/-! ### Statements

Two execution modes, each as a mutual pair with its list version -- the same shape as
`Stmt.check`/`Stmt.checkList`, since `Stmt.if_` nests `List Stmt`.
-/

mutual

/-- Blocking execution: each assignment is immediately visible to what follows. -/
def Stmt.execBlocking (σ : State) : Stmt → Except EvalError State
  | .assign x e => do σ.setChecked x (← Expr.eval σ e)
  | .store m elemW addr data => do
      let i ← Expr.eval σ addr
      let v ← Expr.eval σ data
      if v.width != elemW then
        .error (.check (.widthMismatch s!"write to memory '{m}'" elemW v.width))
      else σ.setMem m i.toNat v
  | .setElem a elemW ds i data => do
      let v ← Expr.eval σ data
      if v.width != elemW then
        .error (.check (.widthMismatch s!"write to array '{a}'" elemW v.width))
      else σ.setMem a (rowMajorOffset ds i) v
  | .setDyn a elemW ds idx data => do
      let vs ← idx.mapM (Expr.eval σ)
      let off ← dynOffset a ds (vs.map Value.toNat)
      let v ← Expr.eval σ data
      if v.width != elemW then
        .error (.check (.widthMismatch s!"write to array '{a}'" elemW v.width))
      else σ.setMem a off v
  | .assignArr dst src => σ.copyRun dst src
  | .if_ c t f => do
      let cb ← (← Expr.eval σ c).atWidth 1 "if condition"
      if cb = 1#1 then Stmt.execBlockingList σ t else Stmt.execBlockingList σ f

def Stmt.execBlockingList (σ : State) : List Stmt → Except EvalError State
  | [] => .ok σ
  | s :: rest => do Stmt.execBlockingList (← Stmt.execBlocking σ s) rest

end

/-! ### A settle preserves conformance

The reason belongs to the language rather than to any design: every blocking write goes through
`setChecked`, which refuses a width the signal does not already hold. So a design carries the
invariant for free rather than re-establishing it per signal per tick. -/
namespace State

/-- One blocking assignment preserves conformance. -/
theorem Conforms_execBlocking_assign (σ σ' : State) (ds : List (Name × Nat))
    (x : Name) (e : Expr)
    (h : Stmt.execBlocking σ (.assign x e) = .ok σ') (hc : σ.Conforms ds) : σ'.Conforms ds := by
  unfold Stmt.execBlocking at h
  cases hev : Expr.eval σ e with
  | error _ => rw [hev] at h; nomatch h
  | ok v =>
      rw [hev] at h
      simp only [Except.bind_ok] at h
      exact Conforms_setChecked σ σ' ds x v h hc

/-- **A settle preserves conformance**, for a process of scalar assignments. Every write goes
through `setChecked`, which refuses a width the signal does not already hold, so the invariant
is maintained by construction rather than by anything a design does. -/
theorem Conforms_execBlockingList (ds : List (Name × Nat)) :
    ∀ (stmts : List Stmt), (∀ s ∈ stmts, ∃ x e, s = .assign x e) →
    ∀ σ σ' : State, Stmt.execBlockingList σ stmts = .ok σ' → σ.Conforms ds → σ'.Conforms ds := by
  intro stmts
  induction stmts with
  | nil =>
      intro _ σ σ' h hc
      simp only [Stmt.execBlockingList] at h
      injection h with h
      subst h
      exact hc
  | cons s rest ih =>
      intro hall σ σ' h hc
      obtain ⟨x, e, rfl⟩ := hall s (List.mem_cons_self ..)
      simp only [Stmt.execBlockingList] at h
      cases hstep : Stmt.execBlocking σ (.assign x e) with
      | error _ => rw [hstep] at h; nomatch h
      | ok σ1 =>
          rw [hstep] at h
          simp only [Except.bind_ok] at h
          exact ih (fun t ht => hall t (List.mem_cons_of_mem _ ht)) σ1 σ' h
            (Conforms_execBlocking_assign σ σ1 ds x e hstep hc)

end State



/-- Write one value of a multi-valued cell into `pending`.

Builds on an earlier pending write to the same name, so two writes in one clocked block both
land, while everything else in the block still reads the pre-edge state. Shared by a memory store
and an array write: the rule is about the cell, not about which kind of declaration it came
from. -/
private def pendingWord (σ₀ pending : State) (x : Name) (i : Nat) (v : Value) :
    Except EvalError State := do
  let base := if (pending.lookup x).isSome then pending else σ₀
  let updated ← base.setMem x i v
  match updated.lookup x with
  -- Unreachable: `setMem` already found the cell.
  | none => .error (.check (.unboundMem x))
  | some c => .ok (pending.setCell x c)

mutual

/-- Non-blocking execution: everything is read from `σ₀`, the state at the clock edge, and writes
accumulate into `pending` to be applied afterwards. Last write wins. -/
def Stmt.execNonBlocking (σ₀ : State) (pending : State) : Stmt → Except EvalError State
  | .assign x e => do
      let v ← Expr.eval σ₀ e
      let old ← σ₀.get? x
      if old.width = v.width then .ok (pending.set x v)
      else .error (.check (.widthMismatch s!"assignment to '{x}'" old.width v.width))
  | .store m elemW addr data => do
      let i ← Expr.eval σ₀ addr
      let v ← Expr.eval σ₀ data
      if v.width != elemW then
        .error (.check (.widthMismatch s!"write to memory '{m}'" elemW v.width))
      else pendingWord σ₀ pending m i.toNat v
  | .setElem a elemW ds i data => do
      let v ← Expr.eval σ₀ data
      if v.width != elemW then
        .error (.check (.widthMismatch s!"write to array '{a}'" elemW v.width))
      else pendingWord σ₀ pending a (rowMajorOffset ds i) v
  | .setDyn a elemW ds idx data => do
      let vs ← idx.mapM (Expr.eval σ₀)
      let off ← dynOffset a ds (vs.map Value.toNat)
      let v ← Expr.eval σ₀ data
      if v.width != elemW then
        .error (.check (.widthMismatch s!"write to array '{a}'" elemW v.width))
      else pendingWord σ₀ pending a off v
  -- Every value read from the state at the edge, then written one at a time into `pending`,
  -- which is what makes a clocked `assign s = r;` a copy of the *old* `r` even when `s` is `r`.
  | .assignArr dst src => do
      let vals ← (List.range src.count).mapM fun k => σ₀.getMem? src.name (src.base + k)
      (vals.zipIdx).foldlM
        (fun pending (v, k) => pendingWord σ₀ pending dst.name (dst.base + k) v) pending
  | .if_ c t f => do
      let cb ← (← Expr.eval σ₀ c).atWidth 1 "if condition"
      if cb = 1#1 then Stmt.execNonBlockingList σ₀ pending t
      else Stmt.execNonBlockingList σ₀ pending f

def Stmt.execNonBlockingList (σ₀ : State) (pending : State) :
    List Stmt → Except EvalError State
  | [] => .ok pending
  | s :: rest => do Stmt.execNonBlockingList σ₀ (← Stmt.execNonBlocking σ₀ pending s) rest

end

/-! ### Processes and modules -/

def Process.isCombinational (p : Process) : Bool :=
  match p.kind with | .combinational => true | .sequential => false

/-- Run one process. The kind decides whether its assignments block. -/
def Process.exec (σ : State) (p : Process) : Except EvalError State :=
  match p.kind with
  | .combinational => Stmt.execBlockingList σ p.body
  | .sequential => do
      let pending ← Stmt.execNonBlockingList σ [] p.body
      .ok (σ.apply pending)

/-- Every declared signal at zero, and every array and memory zero-filled to its length. -/
def Module.initState (m : Module) : State :=
  let sigs := (Module.scalarPorts m.inputs ++ Module.scalarPorts m.outputs ++ m.regs).foldl
    (fun σ (x, w) => if σ.any (·.1 == x) then σ else σ ++ [(x, Cell.sig (Value.ofNat w 0))]) []
  -- Arrays and memories both become one cell, but an array's length is the product of its
  -- shape where a memory's is its depth, so the two folds no longer share.
  let withArrays := m.allArrays.foldl
    (fun σ (x, dims, w) =>
      if σ.any (·.1 == x) then σ
      else σ ++ [(x, Cell.mem (List.replicate (cellSize dims) (Value.ofNat w 0)))])
    sigs
  m.mems.foldl
    (fun σ (x, d, w) =>
      if σ.any (·.1 == x) then σ else σ ++ [(x, Cell.mem (List.replicate d (Value.ofNat w 0)))])
    withArrays

/-- The names a testbench may drive: the input ports, by declaration and at the boundary.

Both spellings, because a testbench drives an array port either as one cell under the port's name
or wire by wire under the names `Module.flatInputs` gives the boundary. -/
def Module.drivable (m : Module) : List Name :=
  m.inputs.map Port.name ++ m.flatInputs.map Prod.fst

/-- Refuse a driven name that is not an input.

Every simulator applies what a testbench drives by writing it into its state, and none of them
used to ask what the name was -- so a testbench could set a register or a wire directly, and a
test of a design no circuit could be put into from outside read as a passing test. `swapSeq` was
tested that way, and `swapComb` too. Each `Sim` calls this before it applies anything. -/
def checkDriven (drivable : List Name) (inputs : State) : Except EvalError Unit :=
  match inputs.find? (fun (x, _) => !drivable.contains x) with
  | some (x, _) => .error (.notAnInput x)
  | none => .ok ()

/-- One pass over a statement order computed in advance, with no ⊥.

This is **not** the settle. It is what the compiled evaluator in `CircuitHdl.Plan` and the
lowering in `CircuitHdl.Circt` do: run every combinational statement once, in
`Module.settleOrder`. On a module `Module.check` accepts the two agree -- with every wire driven,
assigned on every path and free of loops, one pass in dependency order reaches the fixed point
`Module.settle` computes -- and the `simp` proofs reduce this rather than the fixed point. -/
def Module.settleWith (order : SettleOrder) (σ : State) : Except EvalError State :=
  Stmt.execBlockingList σ order.steps

/-! ### Settling: a least fixed point over the combinational blocks

At the start of a settle every wire is ⊥. The combinational blocks -- an `always_comb` block, a
loose `assign`, an instance connection -- run repeatedly until their outputs stop changing, each
as a unit with blocking assignment inside. The lattice is flat, ⊥ below every value, and every
operator is **strict**: a statement reading a ⊥ makes its targets ⊥, and an `if` on a ⊥ condition
makes everything either arm assigns ⊥. So a value once computed in a settle never changes, and the
fixed point is reached in at most one pass per wire. A wire still ⊥ at the fixed point is an
error.

Two blocks may read each other's outputs -- a handshake drives `valid` one way and `ready` the
other -- and that is why the iteration exists: the first pass defines what one block can compute
from the other's registers, the second what depends on that. What cannot converge is a wire
depending on itself, which stays ⊥.

**The order is an optimisation and nothing more.** Blocks are grouped into the strongly connected
components of the graph "B reads what A writes" and the components visited in topological order,
so a block outside every cycle runs exactly once. Only a component that is a cycle iterates.

Definedness is an `Array Bool` over the wires -- every scalar wire and every element of a wire
array -- and each statement carries the slots it reads and writes, resolved once per module.
Registers, inputs and memories are not wires and always have a value.

**The kernel reduces all of it**, and the structures are chosen for that: an association list
rather than a `NameMap`, whose `Name.quickCmp` compares hashes built by the opaque `mixHash`;
`insertionSort` and an index by first block rather than `Array.qsort`, a well-founded recursion;
a bounded `for` rather than `while`, which is `partial`; and `Expr.uses` written structurally.
Any one of those stops `kernel_rfl` on `Module.settle`, as a `declaration type mismatch` rather
than as an error naming the culprit. Building the plan for `mesh 4 13` costs 7.2 s interpreted
against 4.4 s with a `NameMap`; `Module.sim` builds the plan once.
-/

/-- Where each wire's definedness bit lives. -/
structure WireSlots where
  /-- The first slot of each wire declaration, and its shape when it is an array. -/
  index : List (Name × Nat × Option (List Nat))
  /-- Each slot as a signal, and its offset in its array's cell. -/
  signals : Array (Signal × Option Nat)

/-- One slot per scalar wire and per element of a wire array, from `Module.wireSignals`. -/
def WireSlots.of (m : Module) : WireSlots := Id.run do
  let mut index : List (Name × Nat × Option (List Nat)) := []
  let mut sigs : Array (Signal × Option Nat) := #[]
  for s in m.wireSignals do
    match s, m.allArrays.lookup s.name with
    | .elem a _, some (dims, _) =>
        index := (a, sigs.size, some dims) :: index
        for k in [0 : cellSize dims] do sigs := sigs.push (.elem a (rowMajorIndex dims k), some k)
    | _, _ =>
        index := (s.name, sigs.size, none) :: index
        sigs := sigs.push (s, none)
  return ⟨index, sigs⟩

/-- The slots a signal names, which is none for a signal that is not a wire. -/
def WireSlots.slotsOf (w : WireSlots) (s : Signal) : Array Nat :=
  match w.index.lookup s.name, s with
  | none, _ => #[]
  | some (base, none), _ => #[base]
  | some (base, some dims), .sig _ => (Array.range (cellSize dims)).map (base + ·)
  | some (base, some dims), .elem _ pre =>
      ((elementsUnder dims pre).map fun i => base + rowMajorOffset dims i).toArray

def WireSlots.slotsOfAll (w : WireSlots) (ss : List Signal) : Array Nat :=
  ss.foldl (fun acc s => acc ++ w.slotsOf s) #[]

/-- A combinational statement with the slots it reads and writes resolved. -/
inductive SettleStmt where
  /-- Defined when everything in `reads` is, and then defines `writes`. -/
  | leaf (s : Stmt) (reads writes : Array Nat)
  /-- A write to a wire array through a computed index. Which element it defines is known only
  once the index is, so the index is evaluated here as well as by `Stmt.execBlocking`; `all` is
  every element, which a ⊥ index or a ⊥ value leaves ⊥. -/
  | dyn (s : Stmt) (reads : Array Nat) (a : Name) (base : Nat) (dims : List Nat)
      (idx : List Expr) (all : Array Nat)
  /-- An `if`, strict in its condition. `writes` is what either arm assigns. -/
  | ite (c : Expr) (reads : Array Nat) (t f : List SettleStmt) (writes : Array Nat)
  deriving Inhabited

mutual

def SettleStmt.ofStmt (w : WireSlots) : Stmt → SettleStmt
  | .if_ c t f =>
      .ite c (w.slotsOfAll c.uses) (SettleStmt.ofList w t) (SettleStmt.ofList w f)
        (w.slotsOfAll (Stmt.targetsList t ++ Stmt.targetsList f))
  | s@(.setDyn a _ ds idx _) =>
      match w.index.lookup a with
      | some (base, some _) =>
          .dyn s (w.slotsOfAll s.uses) a base ds idx (w.slotsOf (.elem a []))
      | _ => .leaf s (w.slotsOfAll s.uses) #[]
  | s => .leaf s (w.slotsOfAll s.uses) (w.slotsOfAll s.targets)

def SettleStmt.ofList (w : WireSlots) : List Stmt → List SettleStmt
  | [] => []
  | s :: rest => SettleStmt.ofStmt w s :: SettleStmt.ofList w rest

end

/-- Mark every slot in `ks`. -/
@[inline] private def markAll (d : Array Bool) (ks : Array Nat) (b : Bool) : Array Bool :=
  ks.foldl (fun d k => d.set! k b) d

mutual

/-- Run one statement under blocking assignment, tracking definedness alongside the state. A
statement that reads a ⊥ leaves its targets ⊥ and its targets' old values in the state, where
nothing reads them: every read of a ⊥ slot is skipped the same way. -/
def SettleStmt.run (σ : State) (d : Array Bool) : SettleStmt → Except EvalError (State × Array Bool)
  | .leaf s reads writes =>
      if reads.all (d[·]!) then do
        let σ ← Stmt.execBlocking σ s
        .ok (σ, markAll d writes true)
      else .ok (σ, markAll d writes false)
  | .dyn s reads a base dims idx all =>
      if reads.all (d[·]!) then do
        let off ← dynOffset a dims (← Expr.evalIndices σ idx)
        let σ ← Stmt.execBlocking σ s
        .ok (σ, d.set! (base + off) true)
      else .ok (σ, markAll d all false)
  | .ite c reads t f writes =>
      if reads.all (d[·]!) then do
        let cb ← (← Expr.eval σ c).atWidth 1 "if condition"
        if cb = 1#1 then SettleStmt.runList σ d t else SettleStmt.runList σ d f
      else .ok (σ, markAll d writes false)

def SettleStmt.runList (σ : State) (d : Array Bool) :
    List SettleStmt → Except EvalError (State × Array Bool)
  | [] => .ok (σ, d)
  | s :: rest => do
      let (σ, d) ← SettleStmt.run σ d s
      SettleStmt.runList σ d rest

end

/-- A combinational block, compiled. -/
structure SettleBlock where
  body : List SettleStmt
  /-- Every slot the block may define. -/
  writes : Array Nat
  deriving Inhabited

/-- A strongly connected component of the block graph. `cyclic` when it has to iterate: more
than one block, or one block reading its own output before it writes it. -/
structure SettleComp where
  blocks : Array SettleBlock
  cyclic : Bool

structure SettlePlan where
  slots : WireSlots
  /-- In topological order: every block a component reads from is in an earlier one. -/
  comps : Array SettleComp

/-- The strongly connected components of a graph given by its successor lists, in topological
order -- a component before every component it has an edge to.

Tarjan's algorithm, with the recursion made an explicit stack so a long chain cannot exhaust the
native one. It emits a component once everything reachable from it has been emitted, which is
reverse topological order, hence the final `reverse`. -/
def sccs (succs : Array (Array Nat)) : Array (Array Nat) := Id.run do
  let n := succs.size
  let mut index : Array (Option Nat) := Array.replicate n none
  let mut low : Array Nat := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut stack : Array Nat := #[]
  let mut counter := 0
  let mut out : Array (Array Nat) := #[]
  let edges := succs.foldl (· + ·.size) 0
  for root in [0 : n] do
    if index[root]!.isSome then continue
    index := index.set! root (some counter); low := low.set! root counter; counter := counter + 1
    stack := stack.push root; onStack := onStack.set! root true
    -- Each frame is a node and how many of its successors it has looked at.
    let mut frames : Array (Nat × Nat) := #[(root, 0)]
    for _ in [0 : n + edges + 1] do
      let some (v, i) := frames.back? | break
      if h : i < succs[v]!.size then
        frames := frames.pop.push (v, i + 1)
        let w := succs[v]![i]
        match index[w]! with
        | none =>
            index := index.set! w (some counter); low := low.set! w counter
            counter := counter + 1
            stack := stack.push w; onStack := onStack.set! w true
            frames := frames.push (w, 0)
        | some iw => if onStack[w]! then low := low.set! v (min low[v]! iw)
      else
        frames := frames.pop
        if some low[v]! == index[v]! then
          let mut comp : Array Nat := #[]
          for _ in [0 : stack.size] do
            let some x := stack.back? | break
            stack := stack.pop; onStack := onStack.set! x false
            comp := comp.push x
            if x == v then break
          out := out.push comp.reverse
        if let some (u, _) := frames.back? then low := low.set! u (min low[u]! low[v]!)
  return out.reverse

/-- Ascending order, by structural recursion so that the kernel reduces it, as it does not
`Array.qsort`. The lists sorted are a component's blocks, almost always one. -/
def insertionSort : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (insertionSort xs)
where
  ins (x : Nat) : List Nat → List Nat
    | [] => [x]
    | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

/-- The same components in a topological order that keeps source order wherever the graph
allows: Kahn's algorithm over the components, taking the one whose first block comes earliest
whenever several are ready. That is `SettleOrder.of`'s tie-break, and for the same reason: a
module already in dependency order runs its blocks as written, so two independent blocks that
both fail fail in the order a reader expects, and in the order the compiled evaluator, which
walks `settleOrder`, fails them. -/
def stableOrder (succs : Array (Array Nat)) (comps : Array (Array Nat)) : Array (Array Nat) :=
  Id.run do
  let n := comps.size
  let mut compOf : Array Nat := Array.replicate succs.size 0
  for h : c in [0 : n] do
    for b in comps[c] do compOf := compOf.set! b c
  let mut csuccs : Array (Array Nat) := Array.replicate n #[]
  let mut indeg : Array Nat := Array.replicate n 0
  for h : b in [0 : succs.size] do
    for b' in succs[b] do
      let (c, c') := (compOf[b]!, compOf[b']!)
      if c != c' && !csuccs[c]!.contains c' then
        csuccs := csuccs.modify c (·.push c')
        indeg := indeg.modify c' (· + 1)
  -- Components by their first block, which is where a reader of the source would put them. The
  -- components partition the blocks, so no two share a first block and indexing by it sorts.
  let mut firstOf : Array (Option Nat) := Array.replicate succs.size none
  for h : c in [0 : n] do
    firstOf := firstOf.set! (comps[c].foldl min succs.size) (some c)
  let byFirst := firstOf.filterMap id
  let mut done : Array Bool := Array.replicate n false
  let mut out : Array (Array Nat) := #[]
  let mut lo := 0
  for _ in [0 : n] do
    -- A bounded `for` rather than `while`, which is `partial` and opaque to the kernel.
    for _ in [lo : n] do
      if done[byFirst[lo]!]! then lo := lo + 1 else break
    let mut pick : Option Nat := none
    for k in [lo : n] do
      let c := byFirst[k]!
      if !done[c]! && indeg[c]! == 0 then
        pick := some c
        break
    let some c := pick | break
    done := done.set! c true
    out := out.push (insertionSort comps[c]!.toList).toArray
    for c' in csuccs[c]! do indeg := indeg.modify c' (· - 1)
  return out

/-- Compile a module's combinational blocks for `SettlePlan.run`: resolve every slot, build the
block graph from what each block reads from outside itself, and order its components. -/
def SettlePlan.of (m : Module) : SettlePlan := Id.run do
  let w := WireSlots.of m
  let procs := (m.body.filter Process.isCombinational).toArray
  let blocks := procs.map fun p =>
    ({ body := SettleStmt.ofList w p.body, writes := w.slotsOfAll p.targets } : SettleBlock)
  -- Which blocks write each slot. One, in a checked module.
  let mut writers : Array (Array Nat) := Array.replicate w.signals.size #[]
  for h : b in [0 : blocks.size] do
    for k in blocks[b].writes do writers := writers.modify k (·.push b)
  let mut succs : Array (Array Nat) := Array.replicate blocks.size #[]
  let mut selfLoop : Array Bool := Array.replicate blocks.size false
  for h : b in [0 : procs.size] do
    for k in w.slotsOfAll (procs[b].externalUses m.allArrays) do
      for a in writers[k]! do
        if a == b then selfLoop := selfLoop.set! b true
        else if !succs[a]!.contains b then succs := succs.modify a (·.push b)
  return { slots := w, comps := (stableOrder succs (sccs succs)).map fun c =>
    { blocks := c.map (blocks[·]!), cyclic := c.size > 1 || c.any (selfLoop[·]!) } }

/-- The value a slot holds in a state, for the monotonicity check. -/
private def slotValue (w : WireSlots) (σ : State) (k : Nat) : Option Value :=
  match w.signals[k]? with
  | some (s, off) =>
      match σ.lookup s.name, off with
      | some (.sig v), none => some v
      | some (.mem ws), some o => ws[o]?
      | _, _ => none
  | none => none

/-- Settle, and report how many passes each cyclic component took.

A component that is not a cycle runs once. A cyclic one runs until a pass defines nothing new,
or until all it writes is defined, which no further pass could change; it cannot take more passes
than it has slots, since each pass but the last defines at least one. Every re-run of a block is
checked against what it produced before -- `nonMonotone` -- which strictness guarantees and the
fixed point depends on. -/
def SettlePlan.runPasses (p : SettlePlan) (σ : State) : Except EvalError (State × List Nat) := do
  let mut d : Array Bool := Array.replicate p.slots.signals.size false
  let mut σ := σ
  let mut passes : List Nat := []
  for c in p.comps do
    if !c.cyclic then
      for b in c.blocks do
        (σ, d) ← SettleStmt.runList σ d b.body
    else
      let writes := c.blocks.foldl (· ++ ·.writes) #[]
      let mut n := 0
      for _ in [0 : writes.size + 1] do
        let before := writes.foldl (fun k i => if d[i]! then k + 1 else k) 0
        for b in c.blocks do
          let had := b.writes.filterMap fun k =>
            if d[k]! then some (k, slotValue p.slots σ k) else none
          (σ, d) ← SettleStmt.runList σ d b.body
          for (k, v) in had do
            if !d[k]! || slotValue p.slots σ k != v then
              throw (.nonMonotone (p.slots.signals[k]!.1))
        n := n + 1
        let after := writes.foldl (fun k i => if d[i]! then k + 1 else k) 0
        if after == writes.size || after == before then break
      passes := passes ++ [n]
  let undefined := (List.range d.size).filter (!d[·]!)
  if !undefined.isEmpty then
    throw (.undefinedAfterSettle (undefined.map (p.slots.signals[·]!.1)))
  return (σ, passes)

def SettlePlan.run (p : SettlePlan) (σ : State) : Except EvalError State :=
  (·.1) <$> p.runPasses σ

/-- Run the combinational logic to its fixed point. See the section above.

Compiles the module first, which is the right shape for a one-shot `#guard` and the wrong one
for a schedule family; `Module.sim` compiles once and settles against the result. -/
def Module.settle (m : Module) (σ : State) : Except EvalError State :=
  (SettlePlan.of m).run σ

/-- How many passes each cyclic component of the block graph took to settle, in topological
order. Empty when no block reads, directly or through others, what it writes. -/
def Module.settlePasses (m : Module) (σ : State) : Except EvalError (List Nat) :=
  (·.2) <$> (SettlePlan.of m).runPasses σ

/-- Whether one blocking pass over `steps` from `σ` reaches the state `m.settle` does, checked
twice: once with every wire of `σ` cleared to zero and once with every wire set to all ones.

`m.settle` reads no wire's incoming value, so its answer is the same from both. A single pass
does read one -- any wire `steps` fails to assign keeps it -- and since no value is both zero and
all ones, a statement missing from `steps` is visible from one seed or the other whatever it
computes; from one seed alone it is invisible whenever its result equals the seed. Registers,
inputs and memories keep their values in `σ`. -/
def Module.settlesAs (m : Module) (σ : State) (steps : List Stmt) : Bool :=
  let held := m.heldNames
  let fill (ones : Bool) (v : Value) : Value :=
    Value.ofNat v.width (if ones then 2 ^ v.width - 1 else 0)
  let seed (ones : Bool) : State := σ.map fun (x, c) =>
    if held.contains x then (x, c) else
      match c with
      | .sig v => (x, .sig (fill ones v))
      | .mem vs => (x, .mem (vs.map (fill ones)))
  [false, true].all fun ones =>
    let σ0 := seed ones
    match m.settle σ0, Stmt.execBlockingList σ0 steps with
    | .ok a, .ok b => toString (repr a) == toString (repr b)
    | _, _ => false

/-- Take a clock edge: run the sequential processes. -/
def Module.clockEdge (m : Module) (σ : State) : Except EvalError State :=
  (m.body.filter (!Process.isCombinational ·)).foldlM Process.exec σ

/-- One clock tick: settle, take the edge, settle again.

Settling on both sides of the edge is what a simulator does, and it is what makes the state
returned here consistent -- the outputs reflect the registers as they are *after* the tick. -/
def Module.step (m : Module) (σ : State) (inputs : State) : Except EvalError State := do
  checkDriven m.drivable inputs
  let σ ← m.settle (σ.apply inputs)
  let σ ← m.clockEdge σ
  m.settle σ

/-- Run a sequence of input vectors, one per tick, collecting the state after each. -/
def Module.run (m : Module) (σ : State) : List State → Except EvalError (List State)
  | [] => .ok []
  | inputs :: rest => do
      let σ' ← m.step σ inputs
      .ok (σ' :: (← m.run σ' rest))

/-! ### Independent clock domains

`clockEdge` fires every sequential process, which is only right when a design has one clock. A
design with two -- an asynchronous FIFO, say -- needs each domain to advance on its own, otherwise
the crossing logic never actually sees the domains drift apart.
-/

/-- Does this process trigger on `clk`? -/
def Process.triggersOn (clk : Name) (p : Process) : Bool :=
  p.sensitivity.any (fun ev => ev.signal == clk)

/-- Take an edge on one clock: run only the processes sensitive to it. -/
def Module.clockEdgeOn (m : Module) (clk : Name) (σ : State) : Except EvalError State :=
  (m.body.filter (Process.triggersOn clk)).foldlM Process.exec σ

/-- One tick of a single clock: settle, take that clock's edge, settle again.

The same shape as `step`, but leaving every other clock domain's registers alone. -/
def Module.stepClock (m : Module) (clk : Name) (σ : State) (inputs : State) :
    Except EvalError State := do
  let σ ← m.settle (σ.apply inputs)
  let σ ← m.clockEdgeOn clk σ
  m.settle σ

/-- Drive a list of `(clock, inputs)` pairs, one tick each, collecting the state after every tick.

This is what lets a testbench interleave two domains at any ratio -- three `wclk` ticks per `rclk`
tick, say -- rather than lockstepping them. -/
def Module.runClocks (m : Module) (σ : State) :
    List (Name × State) → Except EvalError (List State)
  | [] => .ok []
  | (clk, inputs) :: rest => do
      let σ' ← m.stepClock clk σ inputs
      .ok (σ' :: (← m.runClocks σ' rest))

/-! ### Reading a state, without knowing how one is stored

A testbench asks a simulation three things -- the value of a scalar, the contents of a memory, and
the value of one element of an array -- and all three are one question: what cell does this name
hold. `Query` is that question, and it is the whole of what a testbench may know about a state.

Everything on this page is therefore stated over a `Query` rather than over a `State`, which is
what lets an abstraction function serve the evaluator, the compiled plan and the netlist unchanged
-- not because the three agree to key their states by the design's own names, but because a
`Query` is the only thing any of them hands out.

A `def` rather than an `abbrev`, so that `q.valueOf?` resolves: an `abbrev` reduces to a function
type and dot notation then looks for `Function.valueOf?`.
-/

/-- What a state answers: the cell a name holds, or `none` for a name the design does not declare
-- and for every name once the state has failed. -/
def Query := Name → Option Cell

/-- The value of a single scalar signal, for reading results out of a simulation. -/
def Query.valueOf? (q : Query) (x : Name) : Option Nat :=
  match q x with
  | some (.sig v) => some v.toNat
  | _ => none

/-- The contents of a memory, for inspecting a simulation. -/
def Query.memOf? (q : Query) (x : Name) : Option (List Nat) :=
  match q x with
  | some (.mem ws) => some (ws.map Value.toNat)
  | _ => none

/-- The value of one `Signal` -- a scalar, or one element of a cell. `Query.valueOf?` for a world
in which an array element is a place a port can live.

The shapes have to be passed in: an element is named by its indices and the storage is flat, so
reading one means a row-major offset, which only the declaration knows. -/
def Query.valueAt? (q : Query) (arrays : List (Name × List Nat × Nat)) : Signal → Option Nat
  | .sig x => q.valueOf? x
  | .elem a i => do
      let (dims, _) ← arrays.lookup a
      let ws ← q.memOf? a
      ws[rowMajorOffset dims i]?

/-- A `State` answers the question directly, being an association list of exactly that. -/
def State.query (σ : State) : Query := fun x => σ.lookup x

/-! The same three reads for a `State` held directly rather than obtained from a `Sim`.

Code driving `Module.settle` has a `State` in hand and no simulator to ask, and so does the VeIR
bridge, which builds one. These delegate rather than restate, so there is one definition of what
each read means and two ways to reach it. -/

/-- The value of a single scalar signal of a `State`. -/
def State.valueOf? (σ : State) (x : Name) : Option Nat := σ.query.valueOf? x

/-- The contents of a memory of a `State`. -/
def State.memOf? (σ : State) (x : Name) : Option (List Nat) := σ.query.memOf? x

/-- The value of one `Signal` of a `State`. -/
def State.valueAt? (σ : State) (arrays : List (Name × List Nat × Nat)) (s : Signal) : Option Nat :=
  σ.query.valueAt? arrays s

/-! ### Simulators

A testbench needs to know where to start, how to settle, how to take an edge on one clock, and how
to read the result. Bundling them lets one testbench drive the evaluator above, the compiled
evaluator in `CircuitHdl.Plan`, or the design after `Module.toVeir` under `Veir.Netlist`.

**The representation is a field.** Each simulator holds its state the way its own engine wants --
an association list here, a flat `Array Nat` in `CircuitHdl.Plan`, a netlist state in the VeIR
bridge -- and hands out a `Query`. Converting between representations on every call costs
`O(state words)`, which on a design whose state is mostly memory dominates the settle it wraps;
keeping `Rep` opaque is what avoids paying it.

**Failure lives in the state.** `settle` is `Rep → _ → Rep`, so a testbench threads one value and
asks `error` once rather than binding a result at every tick. The failure is sticky: a simulator
returns a failed state unchanged, so a dead run costs a branch a tick rather than a settle. What
that costs in care is that **a verdict has to consult `error`** -- a failed state answers `none`
to every query, which an abstraction function can report as "nothing to compare" rather than as a
broken design.
-/

/-- Everything driving a design requires, independent of how the design is represented. -/
structure Sim where
  /-- How this simulator represents a state. Opaque: a testbench reads one through `query`. -/
  Rep : Type
  /-- Every signal at its power-up value. -/
  init : Rep
  /-- The cell a name holds. `none` once the state has failed, so a reading is never stale. -/
  query : Rep → Query
  /-- Why the state failed, if it has. Sticky -- the first failure is the one kept. -/
  error : Rep → Option EvalError
  /-- Drive the inputs, then run the combinational logic to a settled state. -/
  settle : Rep → State → Rep
  /-- One tick of one clock: settle, take that clock's edge, settle again. -/
  stepClock : Name → Rep → State → Rep

/-- Did the run get this far without failing? -/
def Sim.ok (s : Sim) (σ : s.Rep) : Bool := (s.error σ).isNone

/-- The evaluator in this file, as a `Sim`.

The dependency sort happens **here**, once, and the closures below capture the result. Writing
this as `{ settle := m.settle, stepClock := m.stepClock }` is the same simulator and re-sorts on
every settle -- three times a tick, since the harness settles once itself and `stepClock` settles
on both sides of the edge. A `Sim` is built once per check and then driven over a whole schedule
family, so this is the one place where the distinction is worth tens of thousands of sorts.

The representation is `Except EvalError State`, because `Module.settleWith` returns one: `settle`
is then a `bind`, and the evaluator needs no wrapper of its own. -/
def Module.sim (m : Module) : Sim :=
  let plan := SettlePlan.of m
  let ins := m.drivable
  { Rep := Except EvalError State
    init := .ok m.initState
    query := fun σ x => σ.toOption.bind (fun s => s.lookup x)
    error := fun σ => match σ with | .error e => some e | .ok _ => none
    settle := fun σ inputs => σ.bind (fun s => do
      checkDriven ins inputs
      plan.run (s.apply inputs))
    stepClock := fun clk σ inputs => σ.bind (fun s => do
      checkDriven ins inputs
      let s ← plan.run (s.apply inputs)
      let s ← m.clockEdgeOn clk s
      plan.run s) }

/-- So that a testbench written against `Sim` still reads `refinesAlongAll fifo4 ..`, with the
design named directly. -/
instance : CoeHead Module Sim := ⟨Module.sim⟩

/-- Write one `Signal`. Fails rather than ignoring an out-of-range element or a whole array, so a
bridge that computed the wrong place says so instead of writing nowhere. -/
def State.setAt (σ : State) (arrays : List (Name × List Nat × Nat)) (s : Signal) (v : Value) :
    Except EvalError State :=
  match s with
  | .sig x => .ok (σ.set x v)
  | .elem a i =>
      match arrays.lookup a with
      | some (dims, _) => σ.setMem a (rowMajorOffset dims i) v
      | none => .error (.check (.unboundArray a))


end CircuitHdl
