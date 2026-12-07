-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Core
import CircuitHdl.Syntax

/-!
The issue policy of a three-wide in-order superscalar: how many of a group start, and where
each operand comes from.

`CircuitHdl/Examples/Riscv/Superscalar.lean` is the datapath and decides none of it, exactly as
`CircuitHdl/Examples/Riscv/Pipelined.lean` decides no hazard. The separation pays twice as well
here as it does there, because a three-wide issue decision has far more cases than a scalar
one: six forwarding sources per operand against two, a rule for dependencies *within* a group,
and two structural limits the scalar machine does not need at all.

### How many issue

`nIssue` is the length of the leading run of issuable slots, and a slot is issuable when it is
there at all and none of six things stops it:

| | |
|---|---|
| the slot is not in the fetch window | fewer than three words are buffered |
| the memory stage is busy | an atomic holds the whole pipeline, as in the scalar core |
| it reads a register an earlier slot of the same group writes | the group breaks there |
| it would be the second memory operation in the group | one data port, so one |
| a branch or jump sits in an earlier slot | the group behind a branch is on an unknown path |
| it is a compare-and-swap anywhere but slot 0 | see below |
| it wants a load whose value is still in EX | the load-use interlock |
| it is a compare-and-swap whose comparand is in flight | the scalar unit's `casWait` |

Slots at or above `nIssue` are not discarded. The fetch window shifts by `nIssue`, so they are
re-presented next cycle and considered again -- which is what makes a group *break* rather than
stall, and why no forwarding path runs within a group. The three EX slots are independent and
the critical path is one ALU rather than three in series.

**Three-wide makes load-use easier, which is worth saying because every other hazard it makes
harder.** In a scalar pipeline the consumer of a load one instruction behind it has nowhere to
go and the front end must stall. Here only slot 0 is in that position. A load-use in slot 1 or
2 simply ends the group: those slots are re-presented next cycle, by which time the load has
moved from EX to MEM, and the cycle after that it is in WB where `MW` forwarding serves them.

So `nIssue = 0` -- a true stall -- happens for four reasons rather than one, and all four are
properties of slot 0 alone: an empty window, a busy memory stage, a load-use against slot 0,
and a compare-and-swap in slot 0 whose comparand is still in flight. The three *group*
hazards -- a dependency on an earlier slot, a second memory operation, a slot behind a branch
-- are all vacuous at the first slot and can only shorten a group, never empty it.

**A compare-and-swap issues only in slot 0**, which is a decision about the register file
rather than about hazards. Zacas reads the comparand out of the destination register, so an
atomic needs a *third* read port on the slot it occupies; allowing one in any slot would mean
nine read ports where seven suffice, each a thirty-two way select chain. An atomic blocked here
ends the group and occupies slot 0 of the next one, so nothing is lost but a cycle on an
instruction that already takes two in MEM.

### Where each operand comes from

Six sources per operand, and the newest wins. Within a group a later slot is newer than an
earlier one, and the EX/MEM group is newer than the MEM/WB group, so the order from oldest to
newest is `MW0 MW1 MW2 EM0 EM1 EM2`. The selects are built by writing the register-file choice
first and letting each matching source overwrite it in that order, so the last write wins and
the last write is the newest producer. `CircuitHdl/SettleOrder.lean` gives a multiply-driven
signal exactly the sequential meaning that needs, through its write-after-write edges.

Encoding: `0` is the latched register value, `1 2 3` are EX/MEM slots 0 1 2, and `4 5 6` are
MEM/WB slots 0 1 2.

`x0` is never a forwarding source, for the scalar unit's reason: a write to it is discarded, so
forwarding one would deliver a value the register file never held.
-/

namespace CircuitHdl

open Lean

/-- The issue policy of the three-wide core.

`id_` describes the group in ID and is what `nIssue` is computed from. `de_` is the ID/EX
register, so it describes the slots now in EX; `em_` and `mw_` likewise describe MEM and WB.
A slot index is a position within a group, and within one group a higher index is a *younger*
instruction.

`id_valid[k]` is whether slot `k` holds a word at all. A three-wide front end cannot promise
three: the fetch buffer is refilled three words at a time and drained `nIssue` at a time, so it
runs short after a redirect and while it is being primed. `mem_busy` is the other input with no
scalar counterpart under a different name -- the scalar core reads its own `memBusy` in the
datapath, and here the decision belongs with the rest of the issue rules. -/
module! riscvIssue #[]
    (id_valid[3] : 1, id_rs1[3] : 5, id_rs2[3] : 5, id_rd[3] : 5, id_we[3] : 1,
     id_isMem[3] : 1, id_isBr[3] : 1, id_isCas[3] : 1,
     de_rs1[3] : 5, de_rs2[3] : 5, de_rd[3] : 5, de_valid[3] : 1, de_we[3] : 1,
     de_isLoad[3] : 1,
     em_rd[3] : 5, em_we[3] : 1, em_valid[3] : 1,
     mw_rd[3] : 5, mw_we[3] : 1, mw_valid[3] : 1,
     mem_busy : 1, ex_taken : 1)
    -> (nIssue : 2, fwdA[3] : 3, fwdB[3] : 3, bypA[3] : 2, bypB[3] : 2,
        flushIF : 1, flushID : 1) {

  /- ### Which stages hold a usable value -/

  wire deLive[3] : 1;
  wire emLive[3] : 1;
  wire mwLive[3] : 1;
  wire idWr[3] : 1;
  for k < 3 {
    assign deLive[k] = de_valid[k] & de_we[k] & (de_rd[k] != 0);
    assign emLive[k] = em_valid[k] & em_we[k] & (em_rd[k] != 0);
    assign mwLive[k] = mw_valid[k] & mw_we[k] & (mw_rd[k] != 0);
    assign idWr[k] = id_we[k] & (id_rd[k] != 0);
  }

  /- ### How many issue -/

  -- A register an earlier slot of this group writes. The group breaks at the first such slot
  -- rather than forwarding, which is what keeps the three EX slots independent.
  wire rawHit[3] : 1;
  assign rawHit[0] = 0;
  assign rawHit[1] = idWr[0] & ((id_rd[0] == id_rs1[1]) | (id_rd[0] == id_rs2[1]));
  assign rawHit[2] = (idWr[0] & ((id_rd[0] == id_rs1[2]) | (id_rd[0] == id_rs2[2])))
                   | (idWr[1] & ((id_rd[1] == id_rs1[2]) | (id_rd[1] == id_rs2[2])));

  -- One data port, so one memory operation. `memBefore[k]` is whether a memory operation sits
  -- in a slot earlier than `k`; a slot is blocked when it is itself a memory operation and one
  -- has already been taken. **This is the rule sequential consistency rests on**: it is what
  -- keeps the machine issuing memory operations one at a time and in program order, which the
  -- scalar core gets from having a single MEM stage and needs no rule for.
  wire memBefore[3] : 1;
  wire memHit[3] : 1;
  assign memBefore[0] = 0;
  assign memBefore[1] = id_isMem[0];
  assign memBefore[2] = id_isMem[0] | id_isMem[1];
  for k < 3 { assign memHit[k] = id_isMem[k] & memBefore[k]; }

  -- A branch is the last slot issued: everything behind it is on a path the branch has not
  -- resolved yet. `id_isBr` is every control transfer, jumps included, since a jump redirects
  -- the front end exactly as a taken branch does.
  wire brHit[3] : 1;
  assign brHit[0] = 0;
  assign brHit[1] = id_isBr[0];
  assign brHit[2] = id_isBr[0] | id_isBr[1];

  -- An atomic belongs in slot 0, where the third register read port is.
  wire casSlot[3] : 1;
  assign casSlot[0] = 0;
  assign casSlot[1] = id_isCas[1];
  assign casSlot[2] = id_isCas[2];

  -- A load still in EX, whose value no forwarding path can supply this cycle.
  wire luHit[3] : 1;
  always_comb {
    for k < 3 {
      luHit[k] = 0;
      for j < 3 {
        luHit[k] = luHit[k]
          | (de_valid[j] & de_isLoad[j] & (de_rd[j] != 0)
             & ((de_rd[j] == id_rs1[k]) | (de_rd[j] == id_rs2[k])));
      }
    }
  }

  -- The comparand interlock, the scalar unit's rule one slot at a time: a compare-and-swap
  -- waits while anything in flight writes the register it will both read and write. There is
  -- no forwarding path for a comparand and deliberately so -- it would be a third select at
  -- the EX operands and a third dimension on every sweep in `CircuitHdlTest/Riscv/Issue.lean`.
  wire casWait[3] : 1;
  always_comb {
    for k < 3 {
      casWait[k] = 0;
      for j < 3 {
        casWait[k] = casWait[k]
          | (id_isCas[k] & (id_rd[k] != 0)
             & ( (deLive[j] & (de_rd[j] == id_rd[k]))
               | (emLive[j] & (em_rd[j] == id_rd[k]))
               | (mwLive[j] & (mw_rd[j] == id_rd[k])) ));
      }
    }
  }

  wire ok[3] : 1;
  for k < 3 {
    assign ok[k] = id_valid[k] & ~mem_busy
                 & ~(rawHit[k] | memHit[k] | brHit[k] | casSlot[k] | luHit[k] | casWait[k]);
  }

  -- The leading run.
  assign nIssue = ok[0] ? (ok[1] ? (ok[2] ? 3 : 2) : 1) : 0;

  /- ### Where each operand comes from

  Oldest first, so the last write wins and the winner is the newest producer. Each of these
  assigns a signal several times, which is legal only inside one `always_comb` block. -/

  always_comb {
    for k < 3 {
      fwdA[k] = 0;
      fwdB[k] = 0;
      for j < 3 {
        fwdA[k] = (mwLive[j] & (mw_rd[j] == de_rs1[k])) ? (4 + j) : fwdA[k];
        fwdB[k] = (mwLive[j] & (mw_rd[j] == de_rs2[k])) ? (4 + j) : fwdB[k];
      }
      for j < 3 {
        fwdA[k] = (emLive[j] & (em_rd[j] == de_rs1[k])) ? (1 + j) : fwdA[k];
        fwdB[k] = (emLive[j] & (em_rd[j] == de_rs2[k])) ? (1 + j) : fwdB[k];
      }
    }
  }

  -- The ID bypass, standing in for a write-first register file as it does in the scalar unit:
  -- a write landing at this edge is invisible to a read taken before it.
  always_comb {
    for k < 3 {
      bypA[k] = 0;
      bypB[k] = 0;
      for j < 3 {
        bypA[k] = (mwLive[j] & (mw_rd[j] == id_rs1[k])) ? (1 + j) : bypA[k];
        bypB[k] = (mwLive[j] & (mw_rd[j] == id_rs2[k])) ? (1 + j) : bypB[k];
      }
    }
  }

  /- ### Redirects -/

  assign flushID = ex_taken;
  assign flushIF = ex_taken;
}

end CircuitHdl
