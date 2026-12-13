-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Core
import CircuitHdl.Width
import CircuitHdl.Clocks
import CircuitHdl.SettleOrder
import CircuitHdl.SelectChain
import CircuitHdl.Syntax
import CircuitHdl.Semantics
import CircuitHdl.KernelRfl
import CircuitHdl.Plan
import CircuitHdl.Transactions
import CircuitHdl.Circt
import CircuitHdl.Examples.And2
import CircuitHdl.Examples.Counter
import CircuitHdl.Examples.Alu
import CircuitHdl.Examples.Shifter
import CircuitHdl.Examples.Swap
import CircuitHdl.Examples.Fifo.AbstractFifoModel
import CircuitHdl.Examples.Fifo.AbstractQueueModel
import CircuitHdl.Examples.Fifo.Async
import CircuitHdl.Examples.Fifo.Shift
import CircuitHdl.Examples.Fifo.Pipe
import CircuitHdl.Examples.RegFile
import CircuitHdl.Examples.Grid
import CircuitHdl.Examples.Mesh.RoutingModel
import CircuitHdl.Examples.Mesh.Switch
import CircuitHdl.Examples.Mesh
import CircuitHdl.Examples.Blur.AbstractBlurModel
import CircuitHdl.Examples.Blur
import CircuitHdl.Examples.Riscv.Alu
import CircuitHdl.Examples.Riscv.Div
import CircuitHdl.Examples.Riscv.DivModel
import CircuitHdl.Examples.Riscv.Hazard
import CircuitHdl.Examples.Riscv.Issue
import CircuitHdl.Examples.Riscv.Pipelined
import CircuitHdl.Examples.Riscv.PipeTiming
import CircuitHdl.Examples.Riscv.Superscalar
import CircuitHdl.Examples.Riscv.SuperscalarTiming
import CircuitHdl.Examples.Riscv

/-!
Umbrella module for the circuit HDL sketch.

The language itself:

- `CircuitHdl.Core`      -- the typed AST and module assembly
- `CircuitHdl.Width`     -- the width rules over the AST
- `CircuitHdl.Clocks`    -- clock-domain analysis
- `CircuitHdl.SettleOrder` -- dependency order for combinational logic, which both the evaluator
                            and the lowering walk. The mesh is the first design for which source
                            order is not one
- `CircuitHdl.Syntax`    -- the `module!` surface syntax, its lowering and width inference
- `CircuitHdl.Semantics` -- evaluation over core `BitVec`
- `CircuitHdl.KernelRfl` -- a tactic closing an equation by `Eq.refl`, checked by the kernel
                            alone, for reducing a design over a state with symbolic leaves
- `CircuitHdl.Plan`      -- the same semantics with names resolved to slots and the state in one
                            flat `Array`, which is about 170x faster on the mesh. `Semantics` is
                            the specification; this is what a long run should execute
- `CircuitHdl.SelectChain` -- that a dynamic array read *is* a mux over every element, which is
                            what the backend builds for one. Kernel-proved, at every width, depth
                            and in-range address
- `CircuitHdl.Transactions` -- driving AXI-Stream ports at transaction level
- `CircuitHdl.Circt`     -- lowering to the CIRCT dialects: builds VeIR IR directly, and prints
                            it through VeIR when text is wanted. The one module with a dependency
                            outside core `Lean`.

Example designs, each written in the `module!` surface syntax, in rough order of how much of the
language they need:

- `CircuitHdl.Examples.And2`      -- combinational, one gate
- `CircuitHdl.Examples.Counter`   -- sequential, one register and a reset
- `CircuitHdl.Examples.Alu`       -- the expression language: mux chain, comparison, bitwise
- `CircuitHdl.Examples.Shifter`   -- slices and concatenation
- `CircuitHdl.Examples.Swap`      -- non-blocking versus blocking assignment
- `CircuitHdl.Examples.Fifo.AbstractFifoModel`  -- what a FIFO is if you only ask how full it is: a
                                      bounded counter. No HDL, no implementation
- `CircuitHdl.Examples.Fifo.AbstractQueueModel` -- what it is if you ask which words, in what order,
                                      plus the map down to the counting model
- `CircuitHdl.Examples.Fifo.Async` -- the real design: two clock domains, gray-coded pointers, and
                                      a reset per domain because releasing one into two clocks is
                                      itself a crossing
- `CircuitHdl.Examples.Fifo.Shift`  -- the same interface built the opposite way: data moves,
                                      pointers do not, and one clock means one reset
- `CircuitHdl.Examples.Fifo.Pipe`   -- a valid bit per stage and writes entering at the far end,
                                      so latency is the depth and bubbles are permanent
- `CircuitHdl.Examples.Grid`       -- a 4x4 grid: the one design indexed by a value in *two*
                                  --   dimensions, so the only one that builds a flat address
- `CircuitHdl.Examples.RegFile`    -- storage addressed by a *value*: the one design whose index
                                      is not known before it runs, so its read ports are mux
                                      chains over an array and its write port is a decoder
- `CircuitHdl.Examples.Mesh.RoutingModel` -- what a routing policy on a mesh is, and why
                                      dimension-order routing cannot deadlock. No HDL; the one
                                      headline property here that is kernel-proved
- `CircuitHdl.Examples.Mesh.Switch` -- a wormhole switch implementing that policy, five ports and
                                      a registered allocator so traversal is multi-cycle
- `CircuitHdl.Examples.Mesh`    -- `n * n` of them, generated by a `for` over the coordinates,
                                      with every port tied to an element of the link arrays
- `CircuitHdl.Examples.Blur.AbstractBlurModel` -- what a 3x3 blur of an image is: a kernel, a
                                      boundary rule and a divisor, over `Nat` and `List`. No HDL
- `CircuitHdl.Examples.Blur`    -- the first *dataflow* design here: a stream in, a stream out,
                                      and an answer that depends on a window of past input. Two
                                      line buffers in `memory`, a 3x3 window in registers, and a
                                      flush at the end of each frame so that a frame in is a
                                      frame out
- `CircuitHdl.Examples.Riscv.Alu` -- the integer ALU of an RV64I core: two log shifters, a signed
                                      comparison built out of unsigned, and ten operations
                                      selected by the four bits the instruction already spends on
                                      choosing between them. The one design here whose
                                      specification was written in another repository
- `CircuitHdl.Examples.Riscv`   -- a single-cycle in-order RV64I core around that ALU: a
                                      thirty-two entry register file read by value, a program
                                      counter, and a port pair for each of instruction and data
                                      memory, executing one instruction per clock edge
- `CircuitHdl.Examples.Riscv.Hazard` -- the forwarding, interlock and flush policy of the
                                      pipeline, as a unit of its own so it can be checked over
                                      every case rather than over the cases a program reaches
- `CircuitHdl.Examples.Riscv.Div` -- a restoring radix-2 divider, the M extension's four
                                      division instructions and the first operation here that
                                      takes more than one cycle to compute a value
- `CircuitHdl.Examples.Riscv.Pipelined` -- the same instruction set and the same boundary in
                                      five stages, over a hazard unit supplied as a parameter
-/
