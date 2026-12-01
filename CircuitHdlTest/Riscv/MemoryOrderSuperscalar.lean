-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.Riscv.MemoryFamily
import CircuitHdlTest.Riscv.SuperscalarDrive
import CircuitHdlTest.Riscv.Issue

/-!
What the three-issue core owes a memory model, over the same families the five-stage core is
checked against.

A sibling of `CircuitHdlTest/Riscv/MemoryOrder.lean` rather than a section of it: each is
over a minute, and two modules build concurrently only if neither imports the other. The
families they share are in `CircuitHdlTest/Riscv/MemoryFamily.lean` and the guarantee they are
checked against -- `RiscvModel.mem_store_then_load` and `mem_store_other`, both kernel
theorems -- is stated in `CircuitHdlTest/Riscv/Model.lean`. Neither is repeated here.
-/

namespace CircuitHdl

open Lean
open RiscvPrograms

/-! ### The three-issue core, where the obligation is a rule rather than a consequence

`CircuitHdlTest/Riscv/MemoryOrder.lean` is about the five-stage core, which **cannot** violate store-then-load: one
MEM stage, traversed in program order, with a single port and no store buffer. Its header
also says where that argument stops holding -- "the moment a design issues two
memory operations in a cycle" -- and `riscvSuperscalar` is that design.

It does not issue two, and the reason is a line of `riscvIssue` rather than a property of the
pipeline: a slot is not issuable if a memory operation sits in an earlier slot of the same
group. Delete that line and the core issues a load and a store together, both reach a port
that serves one, and the second is lost. So for this core the same two families are a check
of something that could genuinely be otherwise, and the control is not a lagging memory but the
design with the rule removed.

**`noMemLimit` is the control, and it is a better one than `stale`.** A perturbed memory shows
that the check *can* fail; a perturbed design shows that the check fails on the thing it was
written to protect. `CircuitHdlTest/Riscv/Superscalar.lean` runs the same mutation over the
eleven named programs and exactly one of them -- `pMemPair`, written for it -- sees it. Here
**30 of 64** do -- the control runs over the three-operation family, as the five-stage core's
does. Neither number is the interesting one on its own; the pair is, because it says a rule
can be nearly invisible to a hand-written suite and unavoidable in an enumerated one. Half of
an enumerated family notices and one program in eleven does.

Driven through `Module.fastSim`. `CircuitHdlTest/Riscv/Superscalar.lean` pins that the
compiled path and the specification answer the eleven named programs identically on this
design, and the family members here are not work for an association-list interpreter: with
the three-issue halves inside `CircuitHdlTest/Riscv/MemoryOrder.lean` and on the compiled
path, that module measured **194.5 s** serially against 109.3 s before -- which is why they
are here instead, and why the control runs over the 64-member family as the five-stage core's
does rather than over the 256.
-/

/-- Bound once. A `Sim` carries its compiled plan, and writing `riscvSuperscalar.fastSim`
inside the `map` would compile the design once per program. -/
private def ssSim : Sim := riscvSuperscalar.fastSim

private def ssBentSim : Sim := (riscvSuperscalarWith (riscvIssueBent .noMemLimit)).fastSim

private def ssFamilyReport : String :=
  let fam := memFamily familySize
  let bad := (fam.map fun p => groupAgreesWithModel ssSim p 8 20).countP (· == false)
  if bad == 0 then s!"ss-sc-family: ok ({fam.length} programs)"
  else s!"ss-sc-family: {bad} of {fam.length} fail"

private def ssCasFamilyReport : String :=
  let fam := casFamily controlSize
  let bad := (fam.map fun p => groupAgreesWithModel ssSim p 7 40).countP (· == false)
  if bad == 0 then s!"ss-cas-family: ok ({fam.length} programs)"
  else s!"ss-cas-family: {bad} of {fam.length} fail"

private def ssControlReport : String :=
  let fam := memFamily controlSize
  let bad := (fam.map fun p => groupAgreesWithModel ssBentSim p 7 18).countP (· == false)
  s!"ss-noMemLimit: {bad} of {fam.length} fail"

/--
info: ss-sc-family: ok (256 programs)
ss-cas-family: ok (64 programs)
ss-noMemLimit: 30 of 64 fail
-/
#guard_msgs in
#eval IO.println (ssFamilyReport ++ "\n" ++ ssCasFamilyReport ++ "\n" ++ ssControlReport)

end CircuitHdl
