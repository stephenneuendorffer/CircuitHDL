-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.Riscv.SuperscalarDrive

/-!
The lowered three-issue core against the same reference machine.

`CircuitHdlTest/Riscv/Superscalar.lean` is a result about `CircuitHdl/Semantics.lean`, and a
lowering that emitted the wrong operation would leave it green. This is the layer that says
anything about what would be built: the same eleven programs, the same retirement comparison,
with `Veir.Netlist` underneath instead of the evaluator.

Two things are new hardware here that the five-stage core's netlist run does not reach, and
both are select chains over an index a program computes:

- **the fetch window**, which is six registers read at `k + nIssue` and written from a mux
  between the buffer and the port. Nothing else in the package shifts an array by a dynamic
  amount;
- **the six-source forwarding network**, selected by a three-bit value into an eight-entry
  array. The five-stage core selects between three sources with a two-bit one, and
  `AGENTS.md` already records that as the part of that design a wrong lowering would most
  plausibly get right in the evaluator and wrong in the netlist.

A sibling of `CircuitHdlTest/Riscv/Superscalar.lean` rather than a section of it, and over a
shared `CircuitHdlTest/Riscv/SuperscalarDrive.lean`, which is the arrangement
`CircuitHdlTest/Fifo/ShiftDesigns.lean` explains: two modules build concurrently only if
neither imports the other, so a split where the netlist half imported the evaluator half would
buy nothing.
-/

namespace CircuitHdl

open Lean

/-- The lowered core, built once and shared by every program. Building it per program is the
`#eval`-per-`#guard` trap `AGENTS.md` records on the mesh. -/
private def ssNet : Sim := lowered riscvSuperscalar

/--
info: arith: ok, 22 instrs in 12 ticks
loop: ok, 19 instrs in 30 ticks
jump: ok, 5 instrs in 11 ticks
mem: ok, 10 instrs in 12 ticks
branch: ok, 13 instrs in 18 ticks
loaduse: ok, 8 instrs in 12 ticks
fwdpri: ok, 6 instrs in 7 ticks
cas: ok, 10 instrs in 17 ticks
casalias: ok, 10 instrs in 18 ticks
mempair: ok, 7 instrs in 9 ticks
casslot: ok, 15 instrs in 12 ticks
-/
#guard_msgs in
#eval IO.println (reportOn ssNet)

end CircuitHdl
