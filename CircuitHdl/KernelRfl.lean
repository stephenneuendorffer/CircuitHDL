-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import Lean

/-!
`kernel_rfl` closes an equation `l = r` by `Eq.refl l` and leaves the definitional check to the
kernel alone.

`rfl` and `decide` first ask the elaborator's `isDefEq`, which unfolds with the elaborator's
heuristics and caches. On a goal that evaluates a `Module` over a state with symbolic `BitVec`
leaves, that check either exhausts its heartbeat budget or is far slower than the kernel's own
reduction, which is a plain evaluator over closed terms. Skipping it costs nothing in trust: the
kernel checks the resulting `Eq.refl` exactly as it checks any other proof term.

A failure is reported by the kernel, as `declaration type mismatch`, when the declaration is
added, rather than by the tactic. That error is also what a goal the kernel cannot reduce
produces -- a `NameMap` lookup, a well-founded recursion, a `partial` loop -- so a mismatch alone
does not say whether the two sides differ or whether reduction stopped; evaluating both sides at a
concrete point does.
-/

open Lean Elab Tactic Meta in
/-- Close `l = r` with `Eq.refl l`, leaving the definitional check to the kernel. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, l, _) := (← whnfR (← g.getType)).eq?
    | throwError "kernel_rfl: the goal is not an equation"
  g.assign (← mkEqRefl l)
  replaceMainGoal []
