-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.Riscv.Pipelined
import CircuitHdlTest.Riscv.MemoryFamily

/-!
What the processor owes a memory model, and over how many programs it has been shown to pay.

Every other result about these cores is one of two kinds: a property of one instruction over
all of its inputs, or a property of the whole machine over a handful of named programs. Neither
says anything about *memory ordering*. This file asks the question the Arm compare-and-swap
work made unavoidable -- what does a load see -- and answers it in three layers that do
different work.

### What sequential consistency means here, and where it is stated

`RiscvModel.mem` is already a sequentially consistent memory: a flat list, written by `set` and
read by `getD`, one hart, no buffering and no reordering. `CircuitHdlTest/Riscv/Model.lean`
states the guarantee as two kernel theorems -- `mem_store_then_load` and `mem_store_other` --
and that is the whole point of having them. Without them, "the design agrees with `RiscvModel`"
says only that the design agrees with some list operations. With them it says the design
respects sequential consistency, because the thing it agrees with provably does.

So no new memory model was written. The one that was already here needed its properties said
out loud.

### The processor's obligation

A load must not read memory before a preceding store to the same address has committed -- the
write-to-read hazard. **The five-stage core cannot violate it**, and the reason is structural
rather than lucky: memory is reached only from MEM, instructions traverse MEM in program order,
and the port is single. There is no store buffer for a load to run ahead of.

That is worth checking anyway, for two reasons. The argument is prose, and prose is what
`AGENTS.md` records being wrong about before; and the obligation stops being structural the
moment a design can issue two memory operations in one cycle, which is exactly what the
three-issue core's `riscvIssue` has to forbid. The machinery here is what will test that.

### What this file does and does not establish

| layer | what it says | trust |
|---|---|---|
| `Model.lean`'s two theorems | the reference is sequentially consistent | kernel |
| the family below | the design retires what the reference says, over **every** interleaving of four memory operations | interpreter, bounded by the family |
| -- | that the design is sequentially consistent on an unbounded program | **not established** |

The third row is the honest one. A proof covering it is a statement about the design's
behaviour *over time*, and nothing in this package reasons that way yet.
-/

namespace CircuitHdl

open Lean
open RiscvPrograms

/-! ### The check

`agreesWithModel` compares the design's retirements against `RiscvModel` on the program
counter and all thirty-two registers, and its memory at the end, so a load returning the wrong
word fails it. Four prologue instructions and four body instructions retire; twenty ticks
carries the last of them out of WB with room to spare, there being no load-use pair in any
member -- nothing reads the registers the loads write.

The family runs on the **evaluator only**. What is being checked is the core's ordering, not
the lowering's fidelity, and the named programs already cover the latter on both semantics at
a far higher cost per tick.

**The atomic family and the control are a sibling module**, `MemoryOrderAtomic.lean`, which is
a cost split and not a distinction. The three were one module at 109.3 s, and **147.7 s** once
`CircuitHdlTest/Riscv/Pipelined.lean`'s driver grew the settle an atomic's write enable needs
-- half again as many settles for the same work, and over the per-module budget. Split, and
measured serially under `taskset -c 12`, they are 94.9 s and 95.9 s. Two modules build
concurrently only if neither imports the other, so the families both want are in
`CircuitHdlTest/Riscv/MemoryFamily.lean`. -/

private def memResults : List Bool :=
  (memFamily familySize).map fun p => agreesWithModel riscvPipelined p 8 20

private def familyReport : String :=
  let n := memResults.length
  let bad := memResults.countP (· == false)
  if bad == 0 then s!"sc-family: ok ({n} programs)" else s!"sc-family: {bad} of {n} fail"

/--
info: sc-family: ok (256 programs)
-/
#guard_msgs in
#eval IO.println familyReport

end CircuitHdl
