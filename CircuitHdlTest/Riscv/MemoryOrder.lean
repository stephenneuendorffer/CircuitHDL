-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.Riscv.Pipelined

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

/-! ### The family

A fixed prologue puts two addresses and two values in registers, and the body is every sequence
of four operations drawn from four kinds. `CircuitHdlTest/FifoHarness.lean`'s `allSchedules` is
the same idea for a FIFO's handshake: enumerate a bounded family exhaustively rather than
choosing members by taste, which is what stops the choice of programs from being the thing that
decides the answer.

Two details earn their place:

- **Both values reach the same address.** With one value per address a load could return a
  stale word and be indistinguishable from a load returning the stored one. `A` is written 11
  by one operation and 22 by another, so what a load of `A` returns depends on which store
  preceded it.
- **Each load writes a different register.** A family member with two loads would otherwise
  have its first load's result overwritten by its second, and only the last would be compared.
  The destination is `5 + k` for the operation in slot `k`, so every load in a member is
  separately observable in the final architectural state.
-/

/-- `x1` addresses word 8, `x2` word 9, and `x3`/`x4` hold the two values. -/
private def memPrologue : List (BitVec 32) :=
  [ addi 1 0 0x40, addi 2 0 0x48, addi 3 0 11, addi 4 0 22 ]

/-- The four operation kinds, with a load's destination fixed by the slot it occupies. -/
private def memOpAt (slot : Nat) : Nat → BitVec 32
  | 0 => sd 1 3 0                       -- A := 11
  | 1 => sd 1 4 0                       -- A := 22
  | 2 => sd 2 3 0                       -- B := 11, a store that must not disturb A
  | _ => ld (BitVec.ofNat 5 (5 + slot)) 1 0   -- load A into a register of this slot's own

private def choices : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (choices n).flatMap fun rest => (List.range 4).map (· :: rest)

/-- Every program of `n` memory operations, prologue included. `4 ^ n` of them. -/
private def memFamily (n : Nat) : List (List (BitVec 32)) :=
  (choices n).map fun cs =>
    memPrologue ++ (cs.zipIdx.map fun (c, k) => memOpAt k c)

/-! ### The check

`agreesWithModel` compares the design's retirements against `RiscvModel` on the program
counter and all thirty-two registers, and its memory at the end, so a load returning the wrong
word fails it. Four prologue instructions and four body instructions retire; twenty ticks
carries the last of them out of WB with room to spare, there being no load-use pair in any
member -- nothing reads the registers the loads write.

The family runs on the **evaluator only**. What is being checked is the core's ordering, not
the lowering's fidelity, and the nine named programs already cover the latter on both
semantics at a far higher cost per tick. -/

private def familySize : Nat := 4

private def memResults : List Bool :=
  (memFamily familySize).map fun p => agreesWithModel riscvPipelined p 8 20

private def familyReport : String :=
  let n := memResults.length
  let bad := memResults.countP (· == false)
  if bad == 0 then s!"sc-family: ok ({n} programs)" else s!"sc-family: {bad} of {n} fail"

/-! ### Atomics

The family above is loads and stores. `amocas.d` is a memory operation too, and a *harder* one
for sequential consistency: its read and its write are one indivisible operation, so a core
that let anything slip between them would violate the ordering in a way no plain load or store
can. In the five-stage core it occupies MEM for two cycles, which is precisely an interval
during which something could.

So a second family, smaller because an atomic costs about six extra ticks: every sequence of
three operations over one address, drawn from four kinds with a compare-and-swap among them.
The comparand lives in `x5` and each swap writes the loaded word back there, so consecutive
atomics are *dependent* -- the second compares against what the first loaded -- which is what
exercises the comparand interlock rather than merely containing an atomic.
-/

private def casPrologue : List (BitVec 32) :=
  [ addi 1 0 0x40, addi 3 0 11, addi 4 0 22, addi 5 0 11 ]

private def casOpAt (slot : Nat) : Nat → BitVec 32
  | 0 => sd 1 3 0                             -- A := 11
  | 1 => sd 1 4 0                             -- A := 22
  | 2 => amocas 5 4 1                         -- if [A] == x5 then A := 22; x5 := [A]
  | _ => ld (BitVec.ofNat 5 (6 + slot)) 1 0   -- load A into a register of this slot's own

private def casFamily (n : Nat) : List (List (BitVec 32)) :=
  (choices n).map fun cs =>
    casPrologue ++ (cs.zipIdx.map fun (c, k) => casOpAt k c)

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
private def controlSize : Nat := 3

private def controlFamily : List (List (BitVec 32)) := memFamily controlSize

private def staleResults (k : Nat) : Nat :=
  (controlFamily.map fun p => agreesWithModel riscvPipelined p 7 18 k).countP (· == false)

private def controlReport : String :=
  s!"stale=1: {staleResults 1} of {controlFamily.length} fail\n" ++
  s!"stale=2: {staleResults 2} of {controlFamily.length} fail"

/--
info: sc-family: ok (256 programs)
cas-family: ok (64 programs)
stale=1: 0 of 64 fail
stale=2: 14 of 64 fail
-/
#guard_msgs in
#eval IO.println (familyReport ++ "\n" ++ casFamilyReport ++ "\n" ++ controlReport)

end CircuitHdl
