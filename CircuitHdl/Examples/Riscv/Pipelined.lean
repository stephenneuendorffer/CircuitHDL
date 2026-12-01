-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Core
import CircuitHdl.Syntax
import CircuitHdl.Examples.Riscv.Alu
import CircuitHdl.Examples.Riscv.Div
import CircuitHdl.Examples.Riscv.Hazard

/-!
A five-stage in-order RV64I core: IF, ID, EX, MEM, WB.

The same instruction set and the same boundary as `CircuitHdl/Examples/Riscv.lean` -- port for
port, so the two are interchangeable against a testbench -- and a different answer to when each
instruction's effect lands. The single-cycle core finishes an instruction every edge. This one
has five in flight, and the architectural state exists only in the instant an instruction
retires.

### Both memories answer a cycle after the address

`iaddr` is presented on one edge and `instr` arrives on the next; `daddr` likewise, with
`drdata` arriving while the load is in WB rather than in MEM. That is what a RAM does, and the
single-cycle core's combinational memories were the thing a pipeline exists to tolerate.

**It costs nothing, measured**, and the two halves cost nothing for different reasons. The
instruction side was already a cycle late: an immediate answer was latched into an IF/ID
register and decoded the following cycle, so moving that register out of the core and into the
memory changed where it sits rather than when ID sees the word -- the IF/ID register and a
synchronous memory's output register are the same register. The data side genuinely moved a
stage, and no program notices because the load-use interlock already held a consumer back
exactly that long.

What it does cost is **one buffer**. A stall holds `pc`, so the address is presented again and
the same word returns -- but the word already on the port during the stalling cycle is the
*next* instruction, and nothing would catch it. `fd_instr` is that one-word buffer and
`fd_held` says to read from it, which is the whole of the mechanism; `mw_isLoad` is the other
register the change needs, to know whether WB's value is on the port or in `mw_val`.

### What "correct" means here, and why it is not what it was

`CircuitHdlTest/Riscv.lean` compares the whole architectural state against `RiscvModel` after
every tick, which it can do because every tick of the single-cycle core *is* an instruction. No
such comparison exists for this design. Mid-flight the register file holds a mixture of
committed values and values the ISA says are not yet written, the program counter is a fetch
pointer rather than an architectural one, and two of the five instructions in progress may be on
a path a branch is about to discard.

So the comparison moves to **retirement**: each time an instruction leaves WB, the model steps
once and the two are compared there. `CircuitHdlTest/Riscv/Pipelined.lean` does that, and reads
the MEM/WB register through `Query` rather than through a debug port, which works because
`VeirBridge` keys a netlist state by the design's own register names.

### The three hazards, and where each is answered

Nothing in this file decides a hazard. `riscvHazard` is handed the register addresses and valid
bits of the stages in flight and returns the operand selects, the stall and the two flushes;
the datapath obeys. `CircuitHdl/Examples/Riscv/Hazard.lean` states the policy and explains the
distance-three bypass, which is the one a textbook core does not need.

What is worth stating *here* is the interaction the datapath relies on:

- **A stall and a taken branch cannot coincide.** `stall` is asserted for a load in EX and
  `ex_taken` for a branch or jump in EX, and one instruction is at most one of those. The
  register updates below take the flush arm first regardless, so the two orderings agree, but a
  future instruction that both branches and loads would make this a real question.
- **EX/MEM never forwards a load's result**, which matters because `emFwd` below cannot produce
  one: a load's value has not arrived while the load is in MEM, and is on the port only once it
  reaches WB. The load-use interlock is what guarantees no consumer is in EX while a load is in
  MEM. Remove
  the interlock and this becomes a wrong value rather than a stall, which is what `.noLoadUse`
  demonstrates.

### Naming

A pipeline register is named for the two stages it lies between, and its fields keep that
prefix: `fd_` is IF/ID, `de_` is ID/EX, `em_` is EX/MEM, `mw_` is MEM/WB. A signal named `de_rd`
is therefore the destination register of the instruction *in EX*, since the ID/EX register is
what feeds EX. Reading the prefix as the stage the signal describes rather than the register it
sits in is the way to misread every line below.
-/

namespace CircuitHdl

open Lean

/-- The five-stage core, over a hazard unit supplied as a parameter.

`riscvPipelined` is this against `riscvHazard`. The parameter exists so the test tree can hand
it a deliberately broken policy without transcribing the datapath -- the arrangement
`CircuitHdl/Examples/Riscv/Hazard.lean` explains. `CircuitHdl/Syntax.lean` admits an arbitrary
term as an instantiated module, which is what `mesh` uses for `(meshSwitch cw fw)`. -/
module! riscvPipelinedWith #[(hz : Module)]
    (clk : 1, rst : 1, instr : 32, drdata : 64)
    -> (iaddr : 64, daddr : 64, dwdata : 64, dwrite : 1) {
  reg pc : 64;
  reg x[32] : 64;

  reg fd_valid : 1;
  reg fd_pc : 64;
  reg fd_instr : 32;
  reg fd_held : 1;

  reg de_valid : 1;
  reg de_pc : 64;
  reg de_rs1 : 5;
  reg de_rs2 : 5;
  reg de_rd : 5;
  reg de_a : 64;
  reg de_b : 64;
  reg de_imm : 64;
  reg de_aluOp : 4;
  reg de_f3 : 3;
  reg de_isOp : 1;
  reg de_isLui : 1;
  reg de_isAuipc : 1;
  reg de_isJal : 1;
  reg de_isJalr : 1;
  reg de_isBr : 1;
  reg de_isLoad : 1;
  reg de_isStore : 1;
  reg de_isCas : 1;
  -- The divider's two control bits are `de_f3`, which is already carried, so a division needs
  -- exactly one new pipeline register: `funct3` 4..7 is div, divu, rem, remu, so bit 0 clear
  -- means signed and bit 1 set means the remainder is wanted.
  reg de_isDiv : 1;
  -- Zicond needs one bit as well: `de_f3[1]` already distinguishes `czero.eqz` from
  -- `czero.nez`, so only "is this a conditional zero at all" has to be carried.
  reg de_isCzero : 1;
  reg de_c : 64;
  reg de_we : 1;

  reg em_valid : 1;
  reg em_pc : 64;
  reg em_rd : 5;
  reg em_we : 1;
  reg em_isLoad : 1;
  reg em_isStore : 1;
  reg em_isCas : 1;
  reg em_c : 64;
  reg em_isLink : 1;
  reg em_aluY : 64;
  reg em_link : 64;
  reg em_sdata : 64;

  reg mw_valid : 1;
  reg mw_pc : 64;
  reg mw_rd : 5;
  reg mw_we : 1;
  reg mw_val : 64;
  reg mw_isLoad : 1;

  -- Which half of a two-cycle atomic the MEM stage is in.
  reg casPhase : 1;

  /- ### IF -/

  assign iaddr = pc;

  /- ### ID -- decode the arriving word, read the file, and apply the write-first bypass.

  `instr` is the memory's answer to the address presented last cycle, so it *is* the IF/ID
  pipeline register and the core keeps none of its own -- except when ID cannot consume it. A
  stall holds `pc`, so the address is presented again and the same word returns a cycle later;
  but the word already on the port during the stalling cycle is the *next* instruction, and it
  would be lost. `fd_instr` is the one-word buffer that catches it, and `fd_held` says to read
  from the buffer rather than the port. -/

  wire idInstr : 32;
  assign idInstr = fd_held ? fd_instr : instr;

  wire opcode : 7;
  wire rd : 5;
  wire f3 : 3;
  wire rs1 : 5;
  wire rs2 : 5;
  assign opcode = idInstr[6:0];
  assign rd = idInstr[11:7];
  assign f3 = idInstr[14:12];
  assign rs1 = idInstr[19:15];
  assign rs2 = idInstr[24:20];

  wire immI : 64;
  wire immS : 64;
  wire immB : 64;
  wire immU : 64;
  wire immJ : 64;
  assign immI = {(0 : 52), idInstr[31:20]}
              | (idInstr[31] ? 0xFFFFFFFFFFFFF000 : 0);
  assign immS = {(0 : 52), idInstr[31:25], idInstr[11:7]}
              | (idInstr[31] ? 0xFFFFFFFFFFFFF000 : 0);
  assign immB = {(0 : 51), idInstr[31], idInstr[7], idInstr[30:25], idInstr[11:8], (0 : 1)}
              | (idInstr[31] ? 0xFFFFFFFFFFFFE000 : 0);
  assign immU = {(0 : 32), idInstr[31:12], (0 : 12)}
              | (idInstr[31] ? 0xFFFFFFFF00000000 : 0);
  assign immJ = {(0 : 43), idInstr[31], idInstr[19:12], idInstr[20], idInstr[30:21], (0 : 1)}
              | (idInstr[31] ? 0xFFFFFFFFFFE00000 : 0);

  wire isOp : 1;
  wire isOpImm : 1;
  wire isLui : 1;
  wire isAuipc : 1;
  wire isJal : 1;
  wire isJalr : 1;
  wire isBr : 1;
  wire isLoad : 1;
  wire isStore : 1;
  wire isCas : 1;
  -- The M extension shares `OP`'s opcode and is told apart by `funct7`. Only the division half
  -- is implemented; `funct3` below 4 is the multiply family and falls through to no handler at
  -- all, which is how this core treats any opcode it does not know.
  --
  -- Excluding `isM` from `isOp` is a fidelity fix as much as a precondition for the divider.
  -- `isOp` used to be the opcode alone, so an M-extension word decoded as a plain logical
  -- operation -- `idAluOp` is `{funct7[5], funct3}` and `funct7[5]` is 0 here -- and computed a
  -- bitwise answer to an arithmetic question. No program reached it, so nothing was red.
  --
  -- Zicond shares the opcode too, at `funct7 = 7`. **It cannot go in `riscvAlu`**: that unit's
  -- `op` is `{funct7[5], funct3}`, a slice of the instruction rather than a translation table,
  -- and `funct7[5]` is clear here -- so `czero.eqz` would collide with `srl` and `czero.nez`
  -- with `and`. Widening `op` would change a port every core instantiates, to carry two
  -- operations that are a comparison and a multiplexer. They sit in the datapath instead, and
  -- the cost is that the ALU's symbolic theorems do not reach them.
  wire isM : 1;
  wire isDiv : 1;
  wire isZicond : 1;
  wire isCzero : 1;
  assign isM = (opcode == 0x33) & (idInstr[31:25] == 1);
  assign isDiv = isM & f3[2];
  assign isZicond = (opcode == 0x33) & (idInstr[31:25] == 7);
  -- `funct3` 5 and 7 are the two defined operations; the rest of that `funct7` is unassigned
  -- and falls through to no handler, as any unknown encoding does.
  assign isCzero = isZicond & f3[2] & f3[0];
  assign isOp = (opcode == 0x33) & ~isM & ~isZicond;
  assign isOpImm = opcode == 0x13;
  assign isLui = opcode == 0x37;
  assign isAuipc = opcode == 0x17;
  assign isJal = opcode == 0x6F;
  assign isJalr = opcode == 0x67;
  assign isBr = opcode == 0x63;
  assign isLoad = opcode == 0x03;
  assign isStore = opcode == 0x23;
  assign isCas = (opcode == 0x2F) & (f3 == 3) & (idInstr[31:27] == 5);

  wire imm : 64;
  assign imm = isStore ? immS
             : (isLui | isAuipc) ? immU
             : isJal ? immJ
             : isBr ? immB
             : immI;

  wire idWe : 1;
  wire idAluOp : 4;
  assign idWe = isOp | isOpImm | isLui | isAuipc | isJal | isJalr | isLoad | isCas
            | isDiv | isCzero;
  assign idAluOp = isOp ? {idInstr[30], f3}
                 : (isOpImm ? {(f3 == 5) & idInstr[30], f3} : 0);

  -- The register reads, each taking the retiring write ahead of the file when `byp` says the
  -- two name the same register. Without it a dependency three instructions back reads the value
  -- from before the write, since the file updates at the edge and this read happens before one.
  wire rf1 : 64;
  wire rf2 : 64;
  wire rfC : 64;
  wire idA : 64;
  wire idB : 64;
  assign rf1 = x[rs1];
  assign rf2 = x[rs2];
  -- The comparand, which `amocas.d` reads out of its *destination* register. No bypass and no
  -- forwarding: `riscvHazard` stalls a compare-and-swap until nothing in flight writes `rd`,
  -- so by the time this read happens the file is already correct.
  assign rfC = x[rd];
  assign idA = bypA ? wbVal : rf1;
  assign idB = bypB ? wbVal : rf2;

  /- ### The hazard unit -/

  wire fwdA : 2;
  wire fwdB : 2;
  wire bypA : 1;
  wire bypB : 1;
  wire stall : 1;
  wire flushIF : 1;
  wire flushID : 1;
  (hz) hzu (.id_rs1(rs1), .id_rs2(rs2), .id_rd(rd), .id_isCas(isCas),
            .de_rs1(de_rs1), .de_rs2(de_rs2), .de_rd(de_rd),
            .de_valid(de_valid), .de_we(de_we), .de_isLoad(de_isLoad),
            .em_rd(em_rd), .em_we(em_we), .em_valid(em_valid),
            .mw_rd(mw_rd), .mw_we(mw_we), .mw_valid(mw_valid),
            .ex_taken(taken),
            .fwdA(fwdA), .fwdB(fwdB), .bypA(bypA), .bypB(bypB),
            .stall(stall), .flushIF(flushIF), .flushID(flushID));

  /- ### EX -- forward, compute, and resolve control flow. -/

  -- What the instruction in MEM will write back. A load is absent from this by construction:
  -- its value is still arriving on `drdata`, and the interlock keeps any consumer out of EX.
  wire emFwd : 64;
  assign emFwd = em_isLink ? em_link : em_aluY;

  wire exA : 64;
  wire exB : 64;
  assign exA = (fwdA == 1) ? emFwd : ((fwdA == 2) ? wbVal : de_a);
  assign exB = (fwdB == 1) ? emFwd : ((fwdB == 2) ? wbVal : de_b);

  wire aluA : 64;
  wire aluB : 64;
  wire aluY : 64;
  assign aluA = de_isLui ? 0 : (de_isAuipc ? de_pc : exA);
  assign aluB = de_isOp ? exB : de_imm;
  riscvAlu alu (.op(de_aluOp), .a(aluA), .b(aluB), .y(aluY));

  wire cmpOp : 4;
  wire cmpY : 64;
  wire lt : 1;
  wire eq : 1;
  wire brTaken : 1;
  assign cmpOp = de_f3[1] ? 3 : 2;
  riscvAlu cmp (.op(cmpOp), .a(exA), .b(exB), .y(cmpY));
  assign lt = cmpY[0];
  assign eq = exA == exB;
  assign brTaken = (de_f3 == 0) ? eq : ((de_f3 == 1) ? ~eq : (de_f3[0] ? ~lt : lt));

  -- `amocas.d` addresses `rs1` with no offset; the AMO encoding has no immediate, so `de_imm`
  -- over those bits is the funct7 and `rs2` fields read as a number.
  wire exAddr : 64;
  assign exAddr = de_isCas ? exA : aluY;

  /- ### The divider, and the stall it owns

  A division occupies EX for sixty-five cycles beyond the one every instruction spends there.
  `exBusy` is that occupancy, and it is **owned by the datapath rather than by `riscvHazard`**
  for the reason `memBusy` is: it is a structural busy, decided by whether a unit has finished,
  where the hazard unit decides *policy*. Routing it through the unit would widen that unit's
  ports and the exhaustive survey in `CircuitHdlTest/Riscv/Hazard.lean` with it, to express a
  fact the policy has no say in.

  It is one stage shallower than `memBusy`: EX holds, so EX/MEM takes a bubble, where a busy
  MEM holds EX/MEM too and bubbles MEM/WB.

  `take` tells the divider its answer has been consumed, which is the cycle EX actually
  advances. Nothing else can tell it -- see the handshake section of
  `CircuitHdl/Examples/Riscv/Div.lean` for the two simpler protocols that break, one of them
  only when a division and an atomic are in flight together. -/

  wire divReq : 1;
  wire divDone : 1;
  wire divY : 64;
  wire divTake : 1;
  wire exBusy : 1;
  assign divReq = de_valid & de_isDiv;
  assign exBusy = divReq & ~divDone;
  assign divTake = ~memBusy & ~exBusy;
  riscvDiv dvu (.clk(clk), .rst(rst), .req(divReq), .take(divTake),
                .sgn(~de_f3[0]), .remSel(de_f3[1]), .a(exA), .b(exB),
                .done(divDone), .y(divY));

  /- ### Zicond

  `czero.eqz rd, rs1, rs2` writes zero when `rs2` is zero and copies `rs1` otherwise;
  `czero.nez` is the same test negated. One comparison serves both, with `de_f3[1]` inverting
  the sense, which is why the decode carries a single bit for the pair. -/

  wire czeroZero : 1;
  wire czeroY : 64;
  assign czeroZero = (exB == 0) ^ de_f3[1];
  assign czeroY = czeroZero ? 0 : exA;

  -- What EX hands on. The three are mutually exclusive by decode: an instruction is at most
  -- one of a division, a conditional zero and an atomic.
  wire exY : 64;
  assign exY = de_isDiv ? divY : (de_isCzero ? czeroY : exAddr);

  -- The two hold conditions the edge works in terms of. `holdF` covers the fetch pointer and
  -- IF/ID, `holdD` covers ID/EX; EX/MEM holds on `memBusy` alone and takes a bubble on
  -- `exBusy`, because a busy EX has produced nothing for it yet.
  wire holdF : 1;
  wire holdD : 1;
  assign holdF = stall | memBusy | exBusy;
  assign holdD = memBusy | exBusy;

  wire taken : 1;
  wire target : 64;
  wire exLink : 64;
  assign taken = de_valid & (de_isJal | de_isJalr | (de_isBr & brTaken));
  assign target = de_isJalr ? (aluY & 0xFFFFFFFFFFFFFFFE) : (de_pc + de_imm);
  assign exLink = de_pc + 4;

  /- ### MEM -/

  /- An atomic occupies MEM for two cycles, which is the whole of what `amocas.d` costs the
  pipeline. The address goes out in the first and the loaded word arrives in the second -- a
  synchronous memory answers a cycle late -- so the comparison can only happen in the second,
  and the conditional write is presented there, to the same address. There is no cycle in which
  a single-cycle MEM stage could both know the comparison's result and present a write, which
  is why this stage had to grow a state bit rather than a wider multiplexer.

  `memBusy` is the first cycle, and it holds everything behind: an atomic is the only
  instruction here that does not leave MEM on the tick it enters. -/
  wire memBusy : 1;
  wire casHit : 1;
  assign memBusy = em_valid & em_isCas & ~casPhase;
  assign casHit = drdata == em_c;

  assign daddr = em_aluY;
  assign dwdata = em_sdata;
  assign dwrite = (em_valid & em_isStore) | (em_valid & em_isCas & casPhase & casHit);

  -- A load's value is taken off the port in WB, a cycle after MEM. An atomic's cannot be: by
  -- WB the port is answering the *write* this stage just presented, so the loaded word is
  -- captured here instead and `mw_isLoad` is held low to say so.
  wire memVal : 64;
  assign memVal = em_isCas ? drdata : (em_isLink ? em_link : em_aluY);

  /- ### WB

  A load's value arrives one cycle after its address, which is to say in WB rather than in MEM,
  so the MEM/WB register cannot hold it and `wbVal` takes it off the port instead. `mw_isLoad`
  is what distinguishes the two, and it is the only new register the change needs. Everything
  that consumed `mw_val` -- the register write, both forwarding paths and the ID bypass --
  consumes `wbVal` now, because a stale `mw_val` for a load is whatever the ALU computed, which
  is the address. -/

  wire wbVal : 64;
  assign wbVal = mw_isLoad ? drdata : mw_val;

  /- ### The edge

  Every pipeline register takes a bubble rather than a value when the stage ahead of it is
  killed, and holds rather than advances when the front end is stalled. A bubble is `valid = 0`
  with the payload left at whatever it held: nothing downstream reads a payload whose `valid` is
  low, and clearing it would be work for no observable difference. -/

  always @(posedge clk) {
    -- A taken branch redirects; a stall holds the fetch pointer so the same instruction is
    -- fetched again next tick.
    assign pc = rst ? 0 : (taken ? target : (holdF ? pc : pc + 4));

    -- `flushIF` rather than `taken`: the policy unit decides which stages a redirect kills, and
    -- reading `taken` here instead would leave that decision stated in two places. It was
    -- written that way first, and the `.flushOne` control was *clean* as a result -- the unit's
    -- `flushIF` output had no reader, so breaking it changed nothing. A control that cannot
    -- fail is what found it.
    assign fd_valid = rst ? 0 : (flushIF ? 0 : (holdF ? fd_valid : 1));
    assign fd_pc = (rst | holdF) ? fd_pc : pc;
    -- The buffer catches whatever is on the port while ID is stalled, and `fd_held` routes ID
    -- to it next cycle. `idInstr` rather than `instr` so a stall lasting two cycles keeps the
    -- word it started with.
    assign fd_instr = idInstr;
    assign fd_held = rst ? 0 : (flushIF ? 0 : holdF);

    -- ID/EX takes a bubble on a flush *and* on a stall: the stalled instruction stays in ID, so
    -- EX has nothing to do next tick.
    assign de_valid = rst ? 0 : (holdD ? de_valid : ((flushID | stall) ? 0 : fd_valid));
    assign de_pc = holdD ? de_pc : (fd_pc);
    assign de_rs1 = holdD ? de_rs1 : (rs1);
    assign de_rs2 = holdD ? de_rs2 : (rs2);
    assign de_rd = holdD ? de_rd : (rd);
    assign de_a = holdD ? de_a : (idA);
    assign de_b = holdD ? de_b : (idB);
    assign de_imm = holdD ? de_imm : (imm);
    assign de_aluOp = holdD ? de_aluOp : (idAluOp);
    assign de_f3 = holdD ? de_f3 : (f3);
    assign de_isOp = holdD ? de_isOp : (isOp);
    assign de_isLui = holdD ? de_isLui : (isLui);
    assign de_isAuipc = holdD ? de_isAuipc : (isAuipc);
    assign de_isJal = holdD ? de_isJal : (isJal);
    assign de_isJalr = holdD ? de_isJalr : (isJalr);
    assign de_isBr = holdD ? de_isBr : (isBr);
    assign de_isLoad = holdD ? de_isLoad : (isLoad);
    assign de_isStore = holdD ? de_isStore : (isStore);
    assign de_isCas = holdD ? de_isCas : (isCas);
    assign de_isDiv = holdD ? de_isDiv : (isDiv);
    assign de_isCzero = holdD ? de_isCzero : (isCzero);
    assign de_c = holdD ? de_c : (x[rd]);
    assign de_we = holdD ? de_we : (idWe);

    assign em_valid = rst ? 0 : (memBusy ? em_valid : (exBusy ? 0 : de_valid));
    assign em_pc = holdD ? em_pc : (de_pc);
    assign em_rd = holdD ? em_rd : (de_rd);
    assign em_we = holdD ? em_we : (de_we);
    assign em_isLoad = holdD ? em_isLoad : (de_isLoad);
    assign em_isStore = holdD ? em_isStore : (de_isStore);
    assign em_isCas = holdD ? em_isCas : (de_isCas);
    assign em_c = holdD ? em_c : (de_c);
    assign em_isLink = holdD ? em_isLink : (de_isJal | de_isJalr);
    assign em_aluY = holdD ? em_aluY : (exY);
    assign em_link = holdD ? em_link : (exLink);
    assign em_sdata = holdD ? em_sdata : (exB);

    assign mw_valid = rst ? 0 : (memBusy ? 0 : em_valid);
    assign mw_pc = em_pc;
    assign mw_rd = em_rd;
    assign mw_we = em_we;
    assign mw_val = memVal;
    assign mw_isLoad = em_isLoad & ~em_isCas;
    -- One tick in phase zero, then back, so an atomic takes exactly two.
    assign casPhase = rst ? 0 : memBusy;

    for i < 32 {
      if #(i == 0) {
        -- `x0` reads as zero in every state, including after a write addressed to it.
        assign x[i] = 0;
      } else {
        assign x[i] = rst ? 0 : ((mw_valid & mw_we & (mw_rd == i)) ? wbVal : x[i]);
      }
    }
  }
}

/-- The five-stage core. -/
def riscvPipelined : Module := riscvPipelinedWith riscvHazard

end CircuitHdl
