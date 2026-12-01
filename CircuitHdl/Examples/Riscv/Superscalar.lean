-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Core
import CircuitHdl.Syntax
import CircuitHdl.Examples.Riscv.Alu
import CircuitHdl.Examples.Riscv.Issue

/-!
A three-issue in-order RV64I core: IF, ID, EX, MEM, WB, three instructions wide.

The same instruction set and nearly the same boundary as
`CircuitHdl/Examples/Riscv/Pipelined.lean` -- three instruction words arrive per cycle instead
of one, and the data port is unchanged -- and a different answer to how many instructions can
be in the same stage at once. Everything a five-stage core has one of, this has three of, with
two exceptions that are the whole design: **one data port** and **one fetch pointer**.

### The group is the unit, and it breaks rather than forwarding

`riscvIssue` is handed the three decoded slots and says how many of them start. A slot stops
the group when it depends on an earlier slot of the same group, when it would be the second
memory operation, when it sits behind a branch, or when it is an atomic anywhere but slot 0.
The slots that do not start are not discarded: the fetch window shifts by `nIssue` and they are
the leading slots of the next cycle's group.

That is what keeps the three EX slots independent of one another. Forwarding *within* a group
would chain three ALUs combinationally, and the critical path of this design is one ALU.

### The fetch buffer, which is the one piece with no scalar counterpart

A three-wide machine consumes between zero and three words a cycle and the memory delivers
exactly three, one cycle after the address. Those two rates do not match, and no amount of
care makes a three-word window work: the address of the next group has to be chosen a cycle
before `nIssue` is known, so a window that is exactly a group is always either short or
over-filled.

So there is a **six-word buffer** between the port and ID, and a request is made only when its
answer will fit:

| | |
|---|---|
| `fb[0..5]`, `fb_n` | the words held, oldest first, and how many |
| `fb_pc` | the address of `fb[0]`, which is the program counter of slot 0 |
| `pc` | the address of the first word neither buffered nor requested |
| `fb_pend` | whether the words arriving this cycle were asked for |

The invariant is `pc = fb_pc + 4 * fb_n + (fb_pend ? 12 : 0)`: the request outstanding at any
moment is for exactly the three words after the buffer's tail, so an accepted answer is always
contiguous with what is already held. A request is made when the buffer after this cycle's
draining and filling holds three or less, which is what bounds it at six, and a cycle with no
request simply leaves `pc` alone -- the answer that arrives is one already held and is dropped.
A redirect clears `fb_n` and `fb_pend` together, so the answer in flight across the redirect is
dropped rather than decoded.

**The buffer is bypassed, and that is worth a cycle on every redirect.** `win` is what ID
decodes: the buffered words, and then the port behind them. A word is therefore decoded on the
cycle it arrives and the buffer holds only what ID did not take. Written the other way -- the
answer latched into `fb` and ID reading `fb` alone -- the buffer is a pipeline stage of its own
and the front end is a cycle longer than the scalar core's. Measured over the nine programs
that way: `loop` took **35** ticks against the scalar core's 31, and with the bypass it takes
30. A three-wide machine losing to a scalar one on a branch-bound loop is the shape of answer
that says a front end is too deep.

**Six is the smallest depth that never starves.** Three words must be available to issue a full
group and three more are in flight, so a buffer of five would refuse a request while holding
only two issuable words.

### What is one of, and why

- **One data port**, so `riscvIssue` admits one memory operation per group. That rule is what
  the machine's memory ordering rests on: loads and stores reach MEM one at a time and in
  program order, which is the property `CircuitHdlTest/Riscv/MemoryOrder.lean` states for the
  scalar core as structural and which here is a *policy*. It is the one obligation this design
  could violate and the scalar core could not.
- **One comparator**, because a group holds at most one control transfer -- the issue rule puts
  a branch last -- so the three EX slots share the comparison that decides it. Three ALUs are
  needed; three comparators are not.
- **One comparand read port**, in slot 0, which is why `riscvIssue` refuses an atomic in slots
  1 and 2. Zacas reads the comparand out of the destination register, so an atomic in any slot
  would mean a third thirty-two way read multiplexer on each of three slots rather than one.

### The register file is written three times an edge, youngest last

Three instructions retire together and may write the same register. The write is one nested
conditional per register with slot 2 tested first, so the youngest writer wins -- which cannot
be written as three separate assignments, because a clocked process here is **non-blocking**
and three writes to one register would leave the last *statement* winning rather than the last
*writer*: a slot that is not writing would overwrite a slot that is with the register's old
value.

### Naming

As in the five-stage core, a pipeline register is named for the two stages it lies between and
its fields keep that prefix: `fb_` is the fetch buffer, `de_` is ID/EX, `em_` is EX/MEM, `mw_`
is MEM/WB. Every one of them is an array of three indexed by slot, and within a group a higher
index is a *younger* instruction.
-/

namespace CircuitHdl

open Lean

/-- The three-issue core, over an issue policy supplied as a parameter.

`riscvSuperscalar` is this against `riscvIssue`. The parameter exists for the reason
`riscvPipelinedWith`'s does: the test tree hands it a deliberately broken policy without
transcribing a datapath. -/
module! riscvSuperscalarWith #[(iss : Module)]
    (clk : 1, rst : 1, instr[3] : 32, drdata : 64)
    -> (iaddr : 64, daddr : 64, dwdata : 64, dwrite : 1) {
  reg x[32] : 64;

  -- The fetch buffer. `fb_n` is four bits rather than three so that every sum and difference
  -- below is at one width with no room to wrap: the values are 0..6 and `fb_n + 3` is formed.
  reg fb[6] : 32;
  reg fb_n : 4;
  reg fb_pc : 64;
  reg fb_pend : 1;
  reg pc : 64;

  reg de_valid[3] : 1;
  reg de_pc[3] : 64;
  reg de_rs1[3] : 5;
  reg de_rs2[3] : 5;
  reg de_rd[3] : 5;
  reg de_a[3] : 64;
  reg de_b[3] : 64;
  reg de_imm[3] : 64;
  reg de_aluOp[3] : 4;
  reg de_f3[3] : 3;
  reg de_isOp[3] : 1;
  reg de_isLui[3] : 1;
  reg de_isAuipc[3] : 1;
  reg de_isJal[3] : 1;
  reg de_isJalr[3] : 1;
  reg de_isBr[3] : 1;
  reg de_isLoad[3] : 1;
  reg de_isStore[3] : 1;
  reg de_isCas[3] : 1;
  reg de_we[3] : 1;
  -- The comparand, which only slot 0 can carry.
  reg de_c : 64;

  reg em_valid[3] : 1;
  reg em_pc[3] : 64;
  reg em_rd[3] : 5;
  reg em_we[3] : 1;
  reg em_isLoad[3] : 1;
  reg em_isStore[3] : 1;
  reg em_isCas[3] : 1;
  reg em_isLink[3] : 1;
  reg em_aluY[3] : 64;
  reg em_link[3] : 64;
  reg em_sdata[3] : 64;
  reg em_c : 64;

  reg mw_valid[3] : 1;
  reg mw_pc[3] : 64;
  reg mw_rd[3] : 5;
  reg mw_we[3] : 1;
  reg mw_val[3] : 64;
  reg mw_isLoad[3] : 1;

  -- Which half of a two-cycle atomic the MEM stage is in, as in the scalar core.
  reg casPhase : 1;

  /- ### IF -- one address, three words back -/

  assign iaddr = pc;

  -- How many words ID can see, what survives the issue, and whether to ask for more. The
  -- answer arriving this cycle is part of `avail` rather than of the buffer: ID reads the port
  -- directly behind whatever the buffer still holds, so a word is decoded on the cycle it
  -- arrives and the buffer is only what ID did not take. Without that bypass the buffer is a
  -- pipeline stage of its own and every redirect costs a cycle more than the scalar core's.
  wire nIssue4 : 4;
  wire avail : 4;
  wire keep : 4;
  wire req : 1;
  assign nIssue4 = {(0 : 2), nIssue};
  assign avail = fb_pend ? (fb_n + 3) : fb_n;
  assign keep = avail - nIssue4;
  assign req = keep <= 3;

  -- The window ID decodes, buffered words first and the port behind them, and the shift that
  -- leaves the unissued tail in the buffer. Each index is computed so it cannot leave its
  -- array: a mux evaluates both arms, so an out-of-range select in the arm not taken would
  -- raise in the evaluator and read element zero in the netlist -- the divergence `AGENTS.md`
  -- pins. `wi` is in range because `k < keep` implies `k + nIssue < avail <= 6`.
  wire instrw[6] : 32;
  wire pi[6] : 4;
  wire win[6] : 32;
  wire wi[6] : 4;
  for j < 3 {
    assign instrw[j] = instr[j];
    assign instrw[3 + j] = 0;
  }
  for k < 6 {
    assign pi[k] = (k < fb_n) ? 0 : (k - fb_n);
    assign win[k] = (k < fb_n) ? fb[k] : instrw[pi[k]];
    assign wi[k] = (k < keep) ? (k + nIssue4) : 0;
  }

  /- ### ID -- decode three words, read the file, and apply the write-first bypass -/

  wire idValid[3] : 1;
  wire opcode[3] : 7;
  wire rd[3] : 5;
  wire f3[3] : 3;
  wire rs1[3] : 5;
  wire rs2[3] : 5;
  for k < 3 {
    assign idValid[k] = avail > k;
    assign opcode[k] = win[k][6:0];
    assign rd[k] = win[k][11:7];
    assign f3[k] = win[k][14:12];
    assign rs1[k] = win[k][19:15];
    assign rs2[k] = win[k][24:20];
  }

  wire immI[3] : 64;
  wire immS[3] : 64;
  wire immB[3] : 64;
  wire immU[3] : 64;
  wire immJ[3] : 64;
  for k < 3 {
    assign immI[k] = {(0 : 52), win[k][31:20]}
                   | (win[k][31] ? 0xFFFFFFFFFFFFF000 : 0);
    assign immS[k] = {(0 : 52), win[k][31:25], win[k][11:7]}
                   | (win[k][31] ? 0xFFFFFFFFFFFFF000 : 0);
    assign immB[k] = {(0 : 51), win[k][31], win[k][7], win[k][30:25], win[k][11:8], (0 : 1)}
                   | (win[k][31] ? 0xFFFFFFFFFFFFE000 : 0);
    assign immU[k] = {(0 : 32), win[k][31:12], (0 : 12)}
                   | (win[k][31] ? 0xFFFFFFFF00000000 : 0);
    assign immJ[k] = {(0 : 43), win[k][31], win[k][19:12], win[k][20], win[k][30:21], (0 : 1)}
                   | (win[k][31] ? 0xFFFFFFFFFFE00000 : 0);
  }

  wire isOp[3] : 1;
  wire isOpImm[3] : 1;
  wire isLui[3] : 1;
  wire isAuipc[3] : 1;
  wire isJal[3] : 1;
  wire isJalr[3] : 1;
  wire isBr[3] : 1;
  wire isLoad[3] : 1;
  wire isStore[3] : 1;
  wire isCas[3] : 1;
  wire isMem[3] : 1;
  wire isCtrl[3] : 1;
  wire imm[3] : 64;
  wire idWe[3] : 1;
  wire idAluOp[3] : 4;
  for k < 3 {
    assign isOp[k] = opcode[k] == 0x33;
    assign isOpImm[k] = opcode[k] == 0x13;
    assign isLui[k] = opcode[k] == 0x37;
    assign isAuipc[k] = opcode[k] == 0x17;
    assign isJal[k] = opcode[k] == 0x6F;
    assign isJalr[k] = opcode[k] == 0x67;
    assign isBr[k] = opcode[k] == 0x63;
    assign isLoad[k] = opcode[k] == 0x03;
    assign isStore[k] = opcode[k] == 0x23;
    assign isCas[k] = (opcode[k] == 0x2F) & (f3[k] == 3) & (win[k][31:27] == 5);
    -- What the issue policy is told: a memory operation is anything reaching the data port,
    -- and a control transfer is anything redirecting the front end.
    assign isMem[k] = isLoad[k] | isStore[k] | isCas[k];
    assign isCtrl[k] = isBr[k] | isJal[k] | isJalr[k];
    assign imm[k] = isStore[k] ? immS[k]
                  : (isLui[k] | isAuipc[k]) ? immU[k]
                  : isJal[k] ? immJ[k]
                  : isBr[k] ? immB[k]
                  : immI[k];
    assign idWe[k] = isOp[k] | isOpImm[k] | isLui[k] | isAuipc[k] | isJal[k] | isJalr[k]
                   | isLoad[k] | isCas[k];
    assign idAluOp[k] = isOp[k] ? {win[k][30], f3[k]}
                      : (isOpImm[k] ? {(f3[k] == 5) & win[k][30], f3[k]} : 0);
  }

  -- Six register reads, two per slot, each taking a retiring write ahead of the file when the
  -- bypass says the two name the same register. `bypA` names the MEM/WB slot to take it from,
  -- where the scalar unit's is a single bit: three instructions retire at once here.
  wire rf1[3] : 64;
  wire rf2[3] : 64;
  wire idA[3] : 64;
  wire idB[3] : 64;
  for k < 3 {
    assign rf1[k] = x[rs1[k]];
    assign rf2[k] = x[rs2[k]];
    assign idA[k] = (bypA[k] == 1) ? wbVal[0]
                  : ((bypA[k] == 2) ? wbVal[1] : ((bypA[k] == 3) ? wbVal[2] : rf1[k]));
    assign idB[k] = (bypB[k] == 1) ? wbVal[0]
                  : ((bypB[k] == 2) ? wbVal[1] : ((bypB[k] == 3) ? wbVal[2] : rf2[k]));
  }
  -- The seventh read: the comparand of an atomic, which Zacas puts in the destination register.
  -- Slot 0 only, which is why `riscvIssue` refuses an atomic elsewhere. No bypass and no
  -- forwarding -- the policy stalls a compare-and-swap until nothing in flight writes `rd`.
  wire rfC : 64;
  assign rfC = x[rd[0]];

  /- ### The issue unit -/

  wire nIssue : 2;
  wire fwdA[3] : 3;
  wire fwdB[3] : 3;
  wire bypA[3] : 2;
  wire bypB[3] : 2;
  wire flushIF : 1;
  wire flushID : 1;
  (iss) isu (.id_valid(idValid), .id_rs1(rs1), .id_rs2(rs2), .id_rd(rd), .id_we(idWe),
             .id_isMem(isMem), .id_isBr(isCtrl), .id_isCas(isCas),
             .de_rs1(de_rs1), .de_rs2(de_rs2), .de_rd(de_rd), .de_valid(de_valid),
             .de_we(de_we), .de_isLoad(de_isLoad),
             .em_rd(em_rd), .em_we(em_we), .em_valid(em_valid),
             .mw_rd(mw_rd), .mw_we(mw_we), .mw_valid(mw_valid),
             .mem_busy(memBusy), .ex_taken(taken),
             .nIssue(nIssue), .fwdA(fwdA), .fwdB(fwdB), .bypA(bypA), .bypB(bypB),
             .flushIF(flushIF), .flushID(flushID));

  /- ### EX -- forward, compute, and resolve control flow -/

  -- What each slot in MEM will write back, and what each slot in WB is writing. A load is
  -- absent from the first by construction: its value is still arriving on `drdata`, and the
  -- interlock keeps any consumer out of EX while a load is in MEM.
  wire emFwd[3] : 64;
  wire wbVal[3] : 64;
  for k < 3 {
    assign emFwd[k] = em_isLink[k] ? em_link[k] : em_aluY[k];
    assign wbVal[k] = mw_isLoad[k] ? drdata : mw_val[k];
  }

  -- The six forwarding sources as one array, so a select is an index rather than a six-deep
  -- ternary. Eight entries for a three-bit select: the policy never emits 7, but a select
  -- whose index *could* leave its array would raise in the evaluator and read element 0 in
  -- the netlist, and padding is cheaper than relying on the policy to be right.
  wire src[8] : 64;
  assign src[0] = 0;
  assign src[7] = 0;
  for j < 3 {
    assign src[1 + j] = emFwd[j];
    assign src[4 + j] = wbVal[j];
  }

  wire exA[3] : 64;
  wire exB[3] : 64;
  wire aluA[3] : 64;
  wire aluB[3] : 64;
  wire aluY[3] : 64;
  wire exLink[3] : 64;
  wire exAddr[3] : 64;
  for k < 3 {
    assign exA[k] = (fwdA[k] == 0) ? de_a[k] : src[fwdA[k]];
    assign exB[k] = (fwdB[k] == 0) ? de_b[k] : src[fwdB[k]];
    assign aluA[k] = de_isLui[k] ? 0 : (de_isAuipc[k] ? de_pc[k] : exA[k]);
    assign aluB[k] = de_isOp[k] ? exB[k] : de_imm[k];
    riscvAlu alu[k] (.op(de_aluOp[k]), .a(aluA[k]), .b(aluB[k]), .y(aluY[k]));
    assign exLink[k] = de_pc[k] + 4;
    -- `amocas.d` addresses `rs1` with no offset; the AMO encoding has no immediate.
    assign exAddr[k] = de_isCas[k] ? exA[k] : aluY[k];
  }

  /- A group holds at most one control transfer and it is the last slot issued, so one
  comparator serves all three: `brIdx` names the slot and every operand of the comparison is
  selected from it. When no slot is a control transfer `brIdx` is 2 and the comparison runs on
  whatever that slot holds; `brAny` is what makes the answer irrelevant. -/
  wire ctrlSel[3] : 1;
  for k < 3 { assign ctrlSel[k] = de_valid[k] & (de_isJal[k] | de_isJalr[k] | de_isBr[k]); }

  wire brAny : 1;
  wire brIdx : 2;
  assign brAny = ctrlSel[0] | ctrlSel[1] | ctrlSel[2];
  assign brIdx = ctrlSel[0] ? 0 : (ctrlSel[1] ? 1 : 2);

  wire brA : 64;
  wire brB : 64;
  wire brF3 : 3;
  wire cmpOp : 4;
  wire cmpY : 64;
  wire lt : 1;
  wire eq : 1;
  wire brTaken : 1;
  assign brA = exA[brIdx];
  assign brB = exB[brIdx];
  assign brF3 = de_f3[brIdx];
  assign cmpOp = brF3[1] ? 3 : 2;
  riscvAlu cmp (.op(cmpOp), .a(brA), .b(brB), .y(cmpY));
  assign lt = cmpY[0];
  assign eq = brA == brB;
  assign brTaken = (brF3 == 0) ? eq : ((brF3 == 1) ? ~eq : (brF3[0] ? ~lt : lt));

  wire taken : 1;
  wire target : 64;
  assign taken = brAny
               & (de_isJal[brIdx] | de_isJalr[brIdx] | (de_isBr[brIdx] & brTaken));
  assign target = de_isJalr[brIdx] ? (aluY[brIdx] & 0xFFFFFFFFFFFFFFFE)
                                   : (de_pc[brIdx] + de_imm[brIdx]);

  /- ### MEM -- one port, so one slot

  At most one slot of a group is a memory operation, which is `riscvIssue`'s doing and not an
  accident of the programs run. `mIdx` names it and the port is driven from that slot alone.
  `memAny` is what makes `mIdx` harmless when no slot is one: it is 2 then, and the address on
  the port is whatever slot 2 computed, with `dwrite` low. -/
  wire memOp[3] : 1;
  for k < 3 {
    assign memOp[k] = em_valid[k] & (em_isLoad[k] | em_isStore[k] | em_isCas[k]);
  }
  wire memAny : 1;
  wire mIdx : 2;
  assign memAny = memOp[0] | memOp[1] | memOp[2];
  assign mIdx = memOp[0] ? 0 : (memOp[1] ? 1 : 2);

  /- An atomic occupies MEM for two cycles: the address goes out in the first and the loaded
  word arrives in the second, so the comparison and the conditional write both belong to the
  second. `memBusy` is the first cycle and it holds everything behind it, which is why
  `riscvIssue` takes it as an input rather than the datapath reading it alone. -/
  wire memBusy : 1;
  wire casHit : 1;
  assign memBusy = memAny & em_isCas[mIdx] & ~casPhase;
  assign casHit = drdata == em_c;

  assign daddr = em_aluY[mIdx];
  assign dwdata = em_sdata[mIdx];
  assign dwrite = memAny & (em_isStore[mIdx] | (em_isCas[mIdx] & casPhase & casHit));

  -- An atomic's loaded word is captured here rather than in WB, because by WB the port is
  -- answering the write this stage just presented.
  wire memVal[3] : 64;
  for k < 3 {
    assign memVal[k] = em_isCas[k] ? drdata : (em_isLink[k] ? em_link[k] : em_aluY[k]);
  }

  /- ### The edge -/

  always @(posedge clk) {
    /- The fetch buffer. `pc` moves only when a request is made, which is what keeps the
    invariant `pc = fb_pc + 4 * fb_n + (fb_pend ? 12 : 0)`: the outstanding request is always
    for the three words after the tail. A redirect clears `fb_n` and `fb_pend` together, so
    the answer in flight is dropped and the next request is the first at the target. -/
    assign pc = rst ? 0 : (taken ? target : (req ? pc + 12 : pc));
    -- `flushIF` rather than `taken` for what the redirect *discards*, so the policy unit owns
    -- that decision rather than the datapath restating it. `pc` and `fb_pc` still read `taken`
    -- because they need `target`, which is the same split the scalar core makes. Written with
    -- `taken` throughout first, and the `.flushOne` control was CLEAN as a result -- the
    -- unit's `flushIF` output had no reader at all. That is the second time in this pair of
    -- directories a mutation has been left green by a datapath restating a policy, and the
    -- trap is recorded in `AGENTS.md` from the first.
    assign fb_pend = rst ? 0 : (flushIF ? 0 : req);
    assign fb_n = rst ? 0 : (flushIF ? 0 : keep);
    assign fb_pc = rst ? 0 : (taken ? target : fb_pc + {(0 : 60), nIssue, (0 : 2)});
    -- What ID did not take slides down to the front of the buffer. `win` already holds the
    -- buffer with this cycle's answer behind it, so the shift is one select per entry.
    for k < 6 {
      assign fb[k] = win[wi[k]];
    }

    -- ID/EX. A slot below `nIssue` issued; the rest did not and will be the leading slots of
    -- the next group. `memBusy` holds the whole register, as in the scalar core.
    for k < 3 {
      assign de_valid[k] = rst ? 0
                         : (memBusy ? de_valid[k] : (flushID ? 0 : (nIssue > k)));
      assign de_pc[k] = memBusy ? de_pc[k] : (fb_pc + 4 * k);
      assign de_rs1[k] = memBusy ? de_rs1[k] : rs1[k];
      assign de_rs2[k] = memBusy ? de_rs2[k] : rs2[k];
      assign de_rd[k] = memBusy ? de_rd[k] : rd[k];
      assign de_a[k] = memBusy ? de_a[k] : idA[k];
      assign de_b[k] = memBusy ? de_b[k] : idB[k];
      assign de_imm[k] = memBusy ? de_imm[k] : imm[k];
      assign de_aluOp[k] = memBusy ? de_aluOp[k] : idAluOp[k];
      assign de_f3[k] = memBusy ? de_f3[k] : f3[k];
      assign de_isOp[k] = memBusy ? de_isOp[k] : isOp[k];
      assign de_isLui[k] = memBusy ? de_isLui[k] : isLui[k];
      assign de_isAuipc[k] = memBusy ? de_isAuipc[k] : isAuipc[k];
      assign de_isJal[k] = memBusy ? de_isJal[k] : isJal[k];
      assign de_isJalr[k] = memBusy ? de_isJalr[k] : isJalr[k];
      assign de_isBr[k] = memBusy ? de_isBr[k] : isBr[k];
      assign de_isLoad[k] = memBusy ? de_isLoad[k] : isLoad[k];
      assign de_isStore[k] = memBusy ? de_isStore[k] : isStore[k];
      assign de_isCas[k] = memBusy ? de_isCas[k] : isCas[k];
      assign de_we[k] = memBusy ? de_we[k] : idWe[k];
    }
    assign de_c = memBusy ? de_c : rfC;

    for k < 3 {
      assign em_valid[k] = rst ? 0 : (memBusy ? em_valid[k] : de_valid[k]);
      assign em_pc[k] = memBusy ? em_pc[k] : de_pc[k];
      assign em_rd[k] = memBusy ? em_rd[k] : de_rd[k];
      assign em_we[k] = memBusy ? em_we[k] : de_we[k];
      assign em_isLoad[k] = memBusy ? em_isLoad[k] : de_isLoad[k];
      assign em_isStore[k] = memBusy ? em_isStore[k] : de_isStore[k];
      assign em_isCas[k] = memBusy ? em_isCas[k] : de_isCas[k];
      assign em_isLink[k] = memBusy ? em_isLink[k] : (de_isJal[k] | de_isJalr[k]);
      assign em_aluY[k] = memBusy ? em_aluY[k] : exAddr[k];
      assign em_link[k] = memBusy ? em_link[k] : exLink[k];
      assign em_sdata[k] = memBusy ? em_sdata[k] : exB[k];
    }
    assign em_c = memBusy ? em_c : de_c;

    for k < 3 {
      assign mw_valid[k] = rst ? 0 : (memBusy ? 0 : em_valid[k]);
      assign mw_pc[k] = em_pc[k];
      assign mw_rd[k] = em_rd[k];
      assign mw_we[k] = em_we[k];
      assign mw_val[k] = memVal[k];
      assign mw_isLoad[k] = em_isLoad[k] & ~em_isCas[k];
    }
    assign casPhase = rst ? 0 : memBusy;

    /- Three writers, youngest first, as **one** assignment per register: a clocked process is
    non-blocking and last-statement-wins, so three statements would let a slot that is not
    writing clobber a slot that is. -/
    for i < 32 {
      if #(i == 0) {
        assign x[i] = 0;
      } else {
        assign x[i] = rst ? 0
          : ((mw_valid[2] & mw_we[2] & (mw_rd[2] == i)) ? wbVal[2]
            : ((mw_valid[1] & mw_we[1] & (mw_rd[1] == i)) ? wbVal[1]
              : ((mw_valid[0] & mw_we[0] & (mw_rd[0] == i)) ? wbVal[0] : x[i])));
      }
    }
  }
}

/-- The three-issue core. -/
def riscvSuperscalar : Module := riscvSuperscalarWith riscvIssue

end CircuitHdl
