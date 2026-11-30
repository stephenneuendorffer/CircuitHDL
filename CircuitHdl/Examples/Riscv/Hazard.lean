-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Core
import CircuitHdl.Syntax

/-!
The hazard policy of a five-stage pipeline, as a unit of its own.

`CircuitHdl/Examples/Riscv/Pipelined.lean` is the datapath, and it contains no reasoning about
hazards: it asks this unit which operand to take and whether to stall or flush, and does as it is
told. The separation is `meshSwitch`'s -- `meshRouteUnit` decides where a flit goes and the
switch moves it -- and it buys the same two things.

**A policy can be checked exhaustively where a datapath cannot.**
`CircuitHdlTest/Riscv/Hazard.lean` runs every combination of source register, destination
register and valid bit this unit can see. No number of programs establishes that, and the
forwarding network is exactly where a case nobody wrote a program for is the case that is wrong.

**A mutation of the policy is a mutation of forty lines rather than of a core.** `blurBent` is
`blur` transcribed once with eight elaboration-time `if`s in it; the same treatment of a
pipelined core would transcribe two hundred and fifty lines. Isolating the policy means the bent
twin in the test tree copies this unit alone, and the datapath is instantiated against whichever
unit it is handed.

### What the policy is

Three distances, because a value written by an instruction `k` ahead is available from a
different place for each `k`:

| `k` | producer is in | taken from |
|---|---|---|
| 1 | MEM | the EX/MEM register, `fwd = 1` |
| 2 | WB | the MEM/WB register, `fwd = 2` |
| 3 | retiring this tick | the MEM/WB register again, in **ID**, as `byp` |

The third is the one a textbook core does not have, and its absence there is an artefact of
clocking rather than of architecture. A write-first register file writes in the first half of a
cycle and reads in the second, so an instruction in ID sees a write happening in WB beside it.
`CircuitHdl/Semantics.lean` has no half-cycle: a register takes its new value *at* the edge, so
an instruction reading the file in ID on the same tick reads the value from before. `byp` is
that half-cycle written as a multiplexer, which is the hardware a write-first file is anyway.

**EX/MEM wins over MEM/WB** when both match, because it holds the newer value. Getting that
priority backwards is the subtlest bug this unit can have: it is wrong only when two
instructions in flight write the same register, which is rare in hand-written code and routine
in compiled code.

`x0` is never forwarded. Reading it must answer zero whatever is in flight, and an instruction
writing it has had its write discarded, so forwarding one would deliver a value the register
file never held.

### What a stall is, and what it is not

The one unavoidable stall is **load-use**: a load's value arrives at the end of MEM, so an
instruction needing it in EX one tick later cannot be served from anywhere. Stalling the
consumer for a cycle puts the load in WB when the consumer reaches EX, where `fwd = 2` serves
it. Every other dependency is covered by forwarding and never stalls.

A taken branch is not a stall but a **flush**: the two instructions behind it are already in
flight and have to be discarded. The branch resolves in EX, so the instruction in ID/EX and the
one in IF/ID are both on the wrong path. RV64I has no delay slot, so neither is architecturally
visible and both are killed.
-/

namespace CircuitHdl

open Lean

/-- The hazard policy of the five-stage pipeline.

Stage prefixes name the pipeline register an input comes *out of*: `de_` is ID/EX and so
describes the instruction now in EX, `em_` is EX/MEM and describes the one in MEM, `mw_` is
MEM/WB and describes the one retiring. `id_` is the ID stage itself, which has no register in
front of it.

`fwdA` and `fwdB` select the EX operands -- 0 the latched register value, 1 EX/MEM, 2 MEM/WB --
and `bypA`/`bypB` select the ID reads between the register file and the retiring write. -/
module! riscvHazard #[]
    (id_rs1 : 5, id_rs2 : 5, id_rd : 5, id_isCas : 1,
     de_rs1 : 5, de_rs2 : 5, de_rd : 5, de_valid : 1, de_we : 1, de_isLoad : 1,
     em_rd : 5, em_we : 1, em_valid : 1,
     mw_rd : 5, mw_we : 1, mw_valid : 1,
     ex_taken : 1)
    -> (fwdA : 2, fwdB : 2, bypA : 1, bypB : 1, stall : 1, flushIF : 1, flushID : 1) {
  -- A stage carries a usable value when it holds a live instruction writing a register other
  -- than `x0`. Every match below is qualified by one of these two, so neither a bubble nor a
  -- discarded write to `x0` is ever a forwarding source.
  wire deLive : 1;
  wire emLive : 1;
  wire mwLive : 1;
  assign deLive = de_valid & de_we & (de_rd != 0);
  assign emLive = em_valid & em_we & (em_rd != 0);
  assign mwLive = mw_valid & mw_we & (mw_rd != 0);

  wire emHitA : 1;
  wire emHitB : 1;
  wire mwHitA : 1;
  wire mwHitB : 1;
  assign emHitA = emLive & (em_rd == de_rs1);
  assign emHitB = emLive & (em_rd == de_rs2);
  assign mwHitA = mwLive & (mw_rd == de_rs1);
  assign mwHitB = mwLive & (mw_rd == de_rs2);

  -- The newest producer wins, so EX/MEM is tested first.
  assign fwdA = emHitA ? 1 : (mwHitA ? 2 : 0);
  assign fwdB = emHitB ? 1 : (mwHitB ? 2 : 0);

  -- The ID bypass, which stands in for a write-first register file.
  assign bypA = mwLive & (mw_rd == id_rs1);
  assign bypB = mwLive & (mw_rd == id_rs2);

  -- Load-use. `de_rd != 0` matters here for the reason it does above: `ld x0, 0(x1)` discards
  -- its result, so nothing depends on it and stalling for it would be a wasted cycle.
  wire useA : 1;
  wire useB : 1;
  assign useA = de_rd == id_rs1;
  assign useB = de_rd == id_rs2;
  wire loadUse : 1;
  assign loadUse = de_valid & de_isLoad & (de_rd != 0) & (useA | useB);

  -- **The compare-and-swap comparand waits rather than being forwarded.** Zacas reads the
  -- destination register for the value to compare against, so `rd` is a third source -- and
  -- forwarding it would mean a third select, a third multiplexer at the EX operands and a
  -- third dimension on the exhaustive check in `CircuitHdlTest/Riscv/Hazard.lean`. An atomic
  -- is rare enough that waiting is the better trade, so a compare-and-swap in ID stalls until
  -- nothing in flight writes its `rd`.
  --
  -- MEM/WB is included although `bypA`/`bypB` would cover an equivalent read of `rs1` or
  -- `rs2`: covering it here too would need a `bypC`, and the cost of not having one is a
  -- single extra cycle on an instruction that already takes two in MEM.
  wire casWait : 1;
  assign casWait = id_isCas & (id_rd != 0)
                 & ( (deLive & (de_rd == id_rd))
                   | (emLive & (em_rd == id_rd))
                   | (mwLive & (mw_rd == id_rd)) );

  assign stall = loadUse | casWait;

  -- A taken branch kills both instructions behind it.
  assign flushID = ex_taken;
  assign flushIF = ex_taken;
}

end CircuitHdl
