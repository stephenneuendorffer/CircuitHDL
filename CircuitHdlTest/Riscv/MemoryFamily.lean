-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.Riscv.Programs

/-!
The families of memory programs both cores are checked over, and nothing that runs them.

`CircuitHdlTest/Riscv/MemoryOrder.lean` runs them on the five-stage core and
`CircuitHdlTest/Riscv/MemoryOrderSuperscalar.lean` on the three-issue one. Each is over a
minute on its own and two modules build concurrently only if neither imports the other, so
the programs they share live here -- the arrangement `CircuitHdlTest/Fifo/ShiftDesigns.lean`
explains at more length.

Generating the programs costs nothing; running them is the whole expense, which is what makes
this split free.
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
def memPrologue : List (BitVec 32) :=
  [ addi 1 0 0x40, addi 2 0 0x48, addi 3 0 11, addi 4 0 22 ]

/-- The four operation kinds, with a load's destination fixed by the slot it occupies. -/
def memOpAt (slot : Nat) : Nat → BitVec 32
  | 0 => sd 1 3 0                       -- A := 11
  | 1 => sd 1 4 0                       -- A := 22
  | 2 => sd 2 3 0                       -- B := 11, a store that must not disturb A
  | _ => ld (BitVec.ofNat 5 (5 + slot)) 1 0   -- load A into a register of this slot's own

def choices : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (choices n).flatMap fun rest => (List.range 4).map (· :: rest)

/-- Every program of `n` memory operations, prologue included. `4 ^ n` of them. -/
def memFamily (n : Nat) : List (List (BitVec 32)) :=
  (choices n).map fun cs =>
    memPrologue ++ (cs.zipIdx.map fun (c, k) => memOpAt k c)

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

def casPrologue : List (BitVec 32) :=
  [ addi 1 0 0x40, addi 3 0 11, addi 4 0 22, addi 5 0 11 ]

def casOpAt (slot : Nat) : Nat → BitVec 32
  | 0 => sd 1 3 0                             -- A := 11
  | 1 => sd 1 4 0                             -- A := 22
  | 2 => amocas 5 4 1                         -- if [A] == x5 then A := 22; x5 := [A]
  | _ => ld (BitVec.ofNat 5 (6 + slot)) 1 0   -- load A into a register of this slot's own

def casFamily (n : Nat) : List (List (BitVec 32)) :=
  (choices n).map fun cs =>
    casPrologue ++ (cs.zipIdx.map fun (c, k) => casOpAt k c)

/-- Four operations, 256 members, which is the claim. -/
def familySize : Nat := 4

/-- Three, 64 members, which is what a control runs over: `AGENTS.md` records that running the
five-stage core's controls over the full family tripled that module and said nothing new. -/
def controlSize : Nat := 3

end CircuitHdl
