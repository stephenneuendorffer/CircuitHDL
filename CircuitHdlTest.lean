-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdlTest.Fifo.AbstractFifoModel
import CircuitHdlTest.Fifo.AbstractQueueModel
import CircuitHdlTest.Syntax
import CircuitHdlTest.Semantics
import CircuitHdlTest.Plan
import CircuitHdlTest.Clocks
import CircuitHdlTest.SettleOrder
import CircuitHdlTest.CombGraph
import CircuitHdlTest.Fifo.AsyncDesigns
import CircuitHdlTest.Fifo.Async
import CircuitHdlTest.Fifo.AsyncRefinement
import CircuitHdlTest.Fifo.AsyncNetlist
import CircuitHdlTest.Circt
import CircuitHdlTest.FifoHarness
import CircuitHdlTest.Fifo.ShiftDesigns
import CircuitHdlTest.Fifo.Shift
import CircuitHdlTest.Fifo.ShiftNetlist
import CircuitHdlTest.Fifo.ShiftUnbounded
import CircuitHdlTest.Fifo.Pipe
import CircuitHdlTest.Fifo.Imported
import CircuitHdlTest.Fifo.Firrtl
import CircuitHdlTest.Fifo.Verilog
import CircuitHdlTest.Grid
import CircuitHdlTest.RegFile
import CircuitHdlTest.SelectChain
import CircuitHdlTest.Mesh.RoutingModel
import CircuitHdlTest.Mesh.Switch
import CircuitHdlTest.Mesh
import CircuitHdlTest.Blur.AbstractBlurModel
import CircuitHdlTest.Blur
import CircuitHdlTest.Riscv.Alu
import CircuitHdlTest.Riscv.Model
import CircuitHdlTest.Riscv.Div
import CircuitHdlTest.Riscv.DivModel
import CircuitHdlTest.Riscv.DivTick
import CircuitHdlTest.Riscv.DivCorrect
import CircuitHdlTest.Riscv.PipeTick
import CircuitHdlTest.Riscv.PipeDiv
import CircuitHdlTest.Riscv.PipeDecode
import CircuitHdlTest.Riscv.Programs
import CircuitHdlTest.Riscv.Hazard
import CircuitHdlTest.Riscv.Pipelined
import CircuitHdlTest.Riscv.Issue
import CircuitHdlTest.Riscv.SuperscalarDrive
import CircuitHdlTest.Riscv.Superscalar
import CircuitHdlTest.Riscv.SuperscalarNetlist
import CircuitHdlTest.Riscv.MemoryFamily
import CircuitHdlTest.Riscv.MemoryOrder
import CircuitHdlTest.Riscv.MemoryOrderAtomic
import CircuitHdlTest.Riscv.MemoryOrderSuperscalar
import CircuitHdlTest.Riscv.PipeTiming
import CircuitHdlTest.Riscv.SuperscalarTiming
import CircuitHdlTest.Riscv.BlurVeirProgram
import CircuitHdlTest.Riscv.Blur
import CircuitHdlTest.Riscv

/-!
Umbrella module for the test suite.

Every test here is checked by the compiler rather than by a runner, so a green build *is* a
passing run: `example … := rfl` asserts the parser produces the reference modules, `#guard_msgs`
pins the width-error messages, and `#guard` forces evaluation of the simulations.

- `CircuitHdlTest.Fifo.AbstractFifoModel`  -- the counting model at its edges: saturation, the
                                full and empty boundaries, degenerate depths
- `CircuitHdlTest.Fifo.AbstractQueueModel` -- the contents model: which end each operation works on,
                                which word overflow loses, and agreement with the counting model
- `CircuitHdlTest.Syntax`    -- expression lowering, precedence, and round-trips against
                                hand-written reference modules
- `CircuitHdlTest.Semantics` -- executable tests: the counter counts, the and2 truth table,
                                blocking versus non-blocking assignment
- `CircuitHdlTest.Plan`      -- the compiled evaluator against the specification one: that
                                `compile` accepts exactly what `check` accepts, that the two
                                semantics agree on every example, and that the flat layout is
                                what it says. Nothing here is a proof, and until
                                `Plan.run (compile m) = m.settle` is one, this file is the whole
                                reason to believe the compiled path
- `CircuitHdlTest.Clocks`    -- clock-domain analysis: what it accepts, rejects, and where the
                                boundary sits
- `CircuitHdlTest.Fifo.Async` -- the FIFO at three clock ratios and with intermittent handshakes,
                                plus gray-code and synchronizer unit tests
- `CircuitHdlTest.Circt`     -- the lowering to `hw`/`comb`/`seq`: the text it emits for the
                                smallest designs, and VeIR's verdict on every example
- `CircuitHdlTest.FifoHarness` -- shared machinery for checking a design against the abstract
                                FIFO models in `CircuitHdl.Examples.Fifo.AbstractFifoModel`, including
                                driving a design through reset and checking the data bus on every
                                tick where `valid` is asserted rather than only at a transfer
- `CircuitHdlTest.Fifo.Shift` -- the shift-register FIFO: that it carries traffic, and that it
                                refines the same two models by entirely different means
- `CircuitHdlTest.Fifo.ShiftUnbounded` -- `shiftFifo 4 8` refining the contents model along every
                                input sequence, by the kernel, through a typed model of one tick
- `CircuitHdlTest.Fifo.Pipe`  -- the pipeline FIFO: a valid bit per stage, so the queue is not a
                                dense prefix and the gaps between words are permanent
- `CircuitHdlTest.Fifo.Imported` -- driving a `hw.module` this package did not build: the
                                boundary, the bridge to `Veir.Netlist`, and the abstraction
                                functions the two files below share
- `CircuitHdlTest.Fifo.Firrtl` -- a shift FIFO written in FIRRTL and compiled by `firtool`
- `CircuitHdlTest.Fifo.Verilog` -- the same FIFO in SystemVerilog, compiled by `circt-verilog`.
                                Between them the only designs in the suite that neither `module!`
                                elaborated nor `CircuitHdl.Circt` lowered, and so the only
                                evidence that the two models describe FIFOs rather than this
                                language's FIFOs
- `CircuitHdlTest.Grid`      -- the 4x4 grid: that a dynamic index in two dimensions lands where
                             --   it should, and that one outside its dimension is caught
- `CircuitHdlTest.RegFile`   -- the register file: that a dynamic index reads and writes where it
                                says, that the lowered mux chain and decoder agree with the
                                evaluator, and that an array and a memory are the same storage
- `CircuitHdlTest.SelectChain` -- that the chain `CircuitHdl.SelectChain` proves things about is
                                the one `CircuitHdl.Circt` emits, which no proof can establish
- `CircuitHdlTest.SettleOrder` -- that combinational statements are ordered by dependency rather
                                than by source, that an already-ordered module is left alone, and
                                that a real combinational loop is reported instead of miscompiled
- `CircuitHdlTest.Mesh.RoutingModel` -- the routing theory: that `xyRoute` delivers, that the
                                dependency relation it is quantified over is inhabited, and that
                                deadlock freedom is kernel-proved
- `CircuitHdlTest.Mesh.Switch` -- that the switch computes `xyRoute` over all 256 (position,
                                destination) pairs, and never offers a turn the policy forbids
- `CircuitHdlTest.Blur.AbstractBlurModel` -- the blur specification at its edges: the kernel and
                                the clamp pinned directly, because the design *reads* both and so
                                cannot check either by agreeing with them; that a uniform image is
                                a fixed point, with zero-padding as the control that says the
                                property is about the boundary rule and not only about the kernel
- `CircuitHdlTest.Blur`      -- the streaming blur against that model: a frame in is its blurred
                                frame out, under back-pressure, across frames, and after a reset;
                                the lowered form compared against the evaluator directly; and
                                seven one-site mutations, written as one design with a knob whose
                                off position is asserted equal to the real design
- `CircuitHdlTest.Riscv.Alu` -- the RV64I ALU against `../veir`'s behavioural model: ten
                                operations, each proved equal to the `BitVec 64` function
                                `Veir.Data.RISCV` defines for it, at every input rather than over
                                a schedule. The only result here stated against a specification
                                this package did not write, and the only one that reduces a
                                `module!` design symbolically rather than running it
- `CircuitHdlTest.Riscv.Model` -- what an RV64I machine does, with every arithmetic result
                                delegated to the same `Veir.Data.RISCV` functions the ALU was
                                proved against, and the decode written out independently of the
                                design's
- `CircuitHdlTest.Riscv.Programs` -- the RV64I encoders and the seven programs, shared by both
                                cores so the two results are over one instruction stream
- `CircuitHdlTest.Riscv.Div` -- the radix-2 divider against `Veir.Data.RISCV`'s four division
                                functions, over the corners a program cannot reach and a
                                pseudo-random sweep, plus five one-site mutations of it
- `CircuitHdlTest.Riscv.DivTick` -- one clock tick of the divider proved equal, by the kernel,
                                to one step of a typed `BitVec` model rendered from it, at every
                                input and register value
- `CircuitHdlTest.Riscv.DivCorrect` -- the divider computing RISC-V's four division operations
                                for every operand pair, sixty-five ticks after a request, by the
                                kernel; and the contract a core relies on, with every input but
                                the starting one free
- `CircuitHdlTest.Riscv.PipeTick` -- one clock tick of the five-stage core proved equal, by the
                                kernel, to one step of a typed `BitVec` model rendered from it
- `CircuitHdlTest.Riscv.PipeDiv` -- the five-stage core meeting the divider's contract: idle
                                when a division enters EX, EX held until the answer, the answer
                                latched into EX/MEM, for every input stream, by the kernel
- `CircuitHdlTest.Riscv.PipeDecode` -- the five-stage core decoding what a synchronous
                                instruction memory holds, and a fetched division retiring that
                                instruction's result, by the kernel
- `CircuitHdlTest.Riscv.Hazard` -- the pipeline's hazard policy over every case it can
                                distinguish, and the bent twins each control is built from
- `CircuitHdlTest.Riscv.Pipelined` -- the five-stage core compared at *retirement* rather than
                                per tick, since a pipeline has no architectural state in flight
- `CircuitHdlTest.Riscv.Issue` -- the three-wide issue policy over twelve families, each
                                exhaustive in the patterns the unit can distinguish, and the
                                bent twins the core's controls are built from. A product in
                                `Hazard`'s style would be `4 ^ 7 * 2 ^ 12` cases here
- `CircuitHdlTest.Riscv.SuperscalarDrive` -- the three-issue driver and its programs, running
                                nothing, so that the three modules below build concurrently
- `CircuitHdlTest.Riscv.Superscalar` -- the three-issue core compared at *retiring group*,
                                with the line that says it is three-wide: 22 instructions in 12
                                ticks against the five-stage core's 26, and 19 in 30 against 31
- `CircuitHdlTest.Riscv.SuperscalarNetlist` -- the same eleven programs on the lowered core,
                                which is where the fetch window's dynamic shift and the
                                six-source forwarding network are checked as hardware
- `CircuitHdlTest.Riscv.MemoryFamily` -- the memory-program families all three memory-order
                                modules are checked over, generated and not run
- `CircuitHdlTest.Riscv.MemoryOrderAtomic` -- the five-stage core's atomic family and the
                                lagging-memory control, split off `MemoryOrder` for cost
- `CircuitHdlTest.Riscv.MemoryOrderSuperscalar` -- the same families against the three-issue
                                core, where the write-to-read hazard is forbidden by a *rule*
                                rather than by having one MEM stage. Deleting the rule fails 30
                                of the 64 members the control runs over
- `CircuitHdlTest.Riscv.SuperscalarTiming` -- the three-issue timing model against the design,
                                compared on the retirement tick of every instruction rather
                                than on cycle totals, with eleven controls of which ten bite
- `CircuitHdlTest.Riscv.BlurVeirProgram` -- the 3x3 blur compiled to RV64I by VeIR's own
                                backend. Generated by `scripts/veirblur.sh` and committed,
                                because `lake test` cannot depend on VeIR's compiler binaries
                                or on an LLVM install being present
- `CircuitHdlTest.Riscv.Blur` -- the same blur in hardware and in software: one frame through
                                the dedicated datapath, through a hand-written RV64I program and
                                through the compiled one, which land within 1.5% of each other.
                                The comparison the file exists for is the *cost*, since the
                                pixels agreeing follows from both agreeing with the model
- `CircuitHdlTest.Riscv`     -- the core against that machine: five programs run in lockstep on
                                the evaluator and on the lowered netlist, with this file standing
                                in as both memories, the whole architectural state compared after
                                every instruction, and the three conventions the two machines
                                share pinned directly because comparing them cannot see one
- `CircuitHdlTest.Mesh`   -- that the assembled mesh delivers: corner to corner in each
                                direction, under contention, and without interleaving two packets
                                sharing an output. One `#eval` rather than many `#guard`s, because
                                each command would re-lower the whole mesh

`ShiftFifo` and `AsyncFifo` each end by re-running their refinement checks against the design as
`CircuitHdl.Circt` lowers it, under `Veir.Netlist` -- the same harness, schedules and abstraction
functions, a different semantics underneath, and one written in another repository. Those results are what connect the
proofs to something that would be synthesised. `scripts/arccheck.sh` is the layer below them, and
is not run by `lake test`; `AGENTS.md` says why.

`Fifo.Firrtl` and `Fifo.Verilog` move the same checks one step further out, to designs this
package did not write: the harness, the schedules and both models are the same expressions, and
the circuits under them were compiled by `firtool` and by `circt-verilog`. `scripts/firrtl.sh` and
`scripts/verilog.sh` regenerate their committed MLIR and are likewise not run by `lake test` --
the second needs the devcontainer, since no CIRCT that runs on this host can read Verilog.

The FIFO results are split across sibling modules (`Fifo.{Shift, ShiftNetlist}` and
`Fifo.{Async, AsyncRefinement, AsyncNetlist}`, over a shared `Fifo.*Designs`) so they elaborate
concurrently rather than serially; `lake test` costs about what its slowest single module costs.
`lake build CircuitHdlQuick` builds the subset that runs no schedule family.
-/
