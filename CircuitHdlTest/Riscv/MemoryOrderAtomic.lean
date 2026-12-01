-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.Riscv.Pipelined
import CircuitHdlTest.Riscv.MemoryFamily

/-!
The five-stage core's memory ordering over programs containing an atomic, and the control that
shows the question can be answered wrongly.

A sibling of `CircuitHdlTest/Riscv/MemoryOrder.lean`, which carries the load-and-store family
and the prose framing all of it. The split is a cost split: the two were one module at 109.3 s
and **147.7 s** once the driver grew the settle an atomic's write enable needs, which is over
the per-module budget. Apart they are 94.9 s and 95.9 s, serially under `taskset -c 12`.
Nothing here is a different kind of claim from what is there.
-/

namespace CircuitHdl

open Lean
open RiscvPrograms

private def casResults : List Bool :=
  (casFamily 3).map fun p => agreesWithModel riscvPipelined p 7 40

private def casFamilyReport : String :=
  let n := casResults.length
  let bad := casResults.countP (· == false)
  if bad == 0 then s!"cas-family: ok ({n} programs)" else s!"cas-family: {bad} of {n} fail"

/-! ### The control, and what it says about the design

A family that cannot fail establishes nothing, and **the five-stage core cannot be made to
violate store-then-load by any cheap change to itself** -- the ordering is structural, so a
mutation would have to be a transcription of the datapath. So the control perturbs the
*memory* instead: `retireTrace`'s `stale` parameter answers a read from the memory as it stood
some number of ticks earlier, which is a memory slow to publish a write.

**One tick of lag changes nothing**, which is a measurement about the design rather than about
the control. A store commits in MEM and the load behind it presents its address a tick later
and is answered a tick after that, so the design has a tick of slack before a lagging memory
can be observed. Two ticks is where it runs out.

So the control is `stale = 2`, and the figure below is how many of the 256 members notice. The
remainder are the members with no store-then-load pair close enough to care -- a family where
*every* member caught it would be a family that could be smaller, and one where a single
member did would be a family mostly wasted.

The members that do not notice are those whose loads all precede their stores, or whose
store-then-load pairs are separated by enough other operations that two ticks of lag still
resolve in time.
-/

-- The controls run over the **three**-operation family, 64 members rather than 256. Their job
-- is to show the check can fail and roughly how widely, which 64 members establish as well as
-- 256 do; running them over the full family tripled this module's cost to 107 s and made it the
-- slowest in the suite for no extra information.
private def controlFamily : List (List (BitVec 32)) := memFamily controlSize

private def staleResults (k : Nat) : Nat :=
  (controlFamily.map fun p => agreesWithModel riscvPipelined p 7 18 k).countP (· == false)

private def controlReport : String :=
  s!"stale=1: {staleResults 1} of {controlFamily.length} fail\n" ++
  s!"stale=2: {staleResults 2} of {controlFamily.length} fail"

/--
info: cas-family: ok (64 programs)
stale=1: 0 of 64 fail
stale=2: 14 of 64 fail
-/
#guard_msgs in
#eval IO.println (casFamilyReport ++ "\n" ++ controlReport)

end CircuitHdl
