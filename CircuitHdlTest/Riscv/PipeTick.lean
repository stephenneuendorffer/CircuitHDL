-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.KernelRfl
import CircuitHdl.Semantics
import CircuitHdl.Examples.Riscv.Pipelined

/-!
One clock tick of `riscvPipelined`, the five-stage core, under `Module.stepClock` and the
fixed-point settle, is proved equal to one step of a typed model, for every input and every
register value, by the kernel.

The arrangement is `CircuitHdlTest/Riscv/DivTick.lean`'s, and the text below is
`scripts/RenderModel.lean`'s output for the design, unedited: `Inputs`, `Regs` and `Wires` hold
one field per signal, `comb` computes the 127 wires as a `let` chain and `next` the 90 registers
after an edge. The thirty-two entry register file is `x_0` to `x_31`, one field per element, and
a read of it at a computed index is `List.getD` over those fields. Nothing here trusts the
renderer: `tick` compares the model with the design by reduction, so a rendering error fails the
build.

The design is flattened from three instances -- the hazard unit, the ALU and the divider -- so
what is reduced is the same `Module.stepClock` every other result in the package is stated
against, not a hand-simplified core.

### What the kernel needed

Two changes to the library, each found by a probe that reduced one piece of the settle in
isolation:

- **A dynamic array read keeps a constant width.** `Expr.eval` reads `x[rs1]` as the element at
  the index's offset when every index is narrow enough to stay in range, which is what a
  register file's five-bit index is. The earlier path read a `Value` out of the cell and compared
  its width afterwards, which at a symbolic index is a comparison the kernel cannot decide.
- **`Expr.rename` recurses structurally.** Through `List.map` it compiled by well-founded
  recursion, which the kernel does not unfold, so every expression of a flattened instance was
  stuck -- 93 of the core's 127 combinational blocks.

### Cost

The kernel spends about 93 s on `tick`, of which about 75 s is building the settle plan:
`sccs` and `stableOrder` index arrays, and a kernel `Array` is a list, so each access is linear.
The two settles of a tick share the one plan. That is most of the per-module budget, and the
reason this module holds the tick alone.

### Trust

`propext`, `Classical.choice` and `Quot.sound` alone, pinned below.
-/

namespace PipeTick

open CircuitHdl

structure Inputs where
  rst : BitVec 1
  instr : BitVec 32
  drdata : BitVec 64

structure Regs where
  pc : BitVec 64
  fd_valid : BitVec 1
  fd_pc : BitVec 64
  fd_instr : BitVec 32
  fd_held : BitVec 1
  de_valid : BitVec 1
  de_pc : BitVec 64
  de_rs1 : BitVec 5
  de_rs2 : BitVec 5
  de_rd : BitVec 5
  de_a : BitVec 64
  de_b : BitVec 64
  de_imm : BitVec 64
  de_aluOp : BitVec 4
  de_f3 : BitVec 3
  de_isOp : BitVec 1
  de_isLui : BitVec 1
  de_isAuipc : BitVec 1
  de_isJal : BitVec 1
  de_isJalr : BitVec 1
  de_isBr : BitVec 1
  de_isLoad : BitVec 1
  de_isStore : BitVec 1
  de_isCas : BitVec 1
  de_isDiv : BitVec 1
  de_isCzero : BitVec 1
  de_c : BitVec 64
  de_we : BitVec 1
  em_valid : BitVec 1
  em_pc : BitVec 64
  em_rd : BitVec 5
  em_we : BitVec 1
  em_isLoad : BitVec 1
  em_isStore : BitVec 1
  em_isCas : BitVec 1
  em_c : BitVec 64
  em_isLink : BitVec 1
  em_aluY : BitVec 64
  em_link : BitVec 64
  em_sdata : BitVec 64
  mw_valid : BitVec 1
  mw_pc : BitVec 64
  mw_rd : BitVec 5
  mw_we : BitVec 1
  mw_val : BitVec 64
  mw_isLoad : BitVec 1
  casPhase : BitVec 1
  dvu_num : BitVec 64
  dvu_rem : BitVec 65
  dvu_dvsr : BitVec 65
  dvu_cnt : BitVec 7
  dvu_busy : BitVec 1
  dvu_doneR : BitVec 1
  dvu_negQ : BitVec 1
  dvu_negR : BitVec 1
  dvu_byZero : BitVec 1
  dvu_dvnd : BitVec 64
  dvu_wantRem : BitVec 1
  x_0 : BitVec 64
  x_1 : BitVec 64
  x_2 : BitVec 64
  x_3 : BitVec 64
  x_4 : BitVec 64
  x_5 : BitVec 64
  x_6 : BitVec 64
  x_7 : BitVec 64
  x_8 : BitVec 64
  x_9 : BitVec 64
  x_10 : BitVec 64
  x_11 : BitVec 64
  x_12 : BitVec 64
  x_13 : BitVec 64
  x_14 : BitVec 64
  x_15 : BitVec 64
  x_16 : BitVec 64
  x_17 : BitVec 64
  x_18 : BitVec 64
  x_19 : BitVec 64
  x_20 : BitVec 64
  x_21 : BitVec 64
  x_22 : BitVec 64
  x_23 : BitVec 64
  x_24 : BitVec 64
  x_25 : BitVec 64
  x_26 : BitVec 64
  x_27 : BitVec 64
  x_28 : BitVec 64
  x_29 : BitVec 64
  x_30 : BitVec 64
  x_31 : BitVec 64

structure Wires where
  iaddr : BitVec 64
  daddr : BitVec 64
  dwdata : BitVec 64
  dwrite : BitVec 1
  idInstr : BitVec 32
  opcode : BitVec 7
  rd : BitVec 5
  f3 : BitVec 3
  rs1 : BitVec 5
  rs2 : BitVec 5
  immI : BitVec 64
  immS : BitVec 64
  immB : BitVec 64
  immU : BitVec 64
  immJ : BitVec 64
  isOp : BitVec 1
  isOpImm : BitVec 1
  isLui : BitVec 1
  isAuipc : BitVec 1
  isJal : BitVec 1
  isJalr : BitVec 1
  isBr : BitVec 1
  isLoad : BitVec 1
  isStore : BitVec 1
  isCas : BitVec 1
  isM : BitVec 1
  isDiv : BitVec 1
  isZicond : BitVec 1
  isCzero : BitVec 1
  imm : BitVec 64
  idWe : BitVec 1
  idAluOp : BitVec 4
  rf1 : BitVec 64
  rf2 : BitVec 64
  rfC : BitVec 64
  idA : BitVec 64
  idB : BitVec 64
  fwdA : BitVec 2
  fwdB : BitVec 2
  bypA : BitVec 1
  bypB : BitVec 1
  stall : BitVec 1
  flushIF : BitVec 1
  flushID : BitVec 1
  hzu_deLive : BitVec 1
  hzu_emLive : BitVec 1
  hzu_mwLive : BitVec 1
  hzu_emHitA : BitVec 1
  hzu_emHitB : BitVec 1
  hzu_mwHitA : BitVec 1
  hzu_mwHitB : BitVec 1
  hzu_useA : BitVec 1
  hzu_useB : BitVec 1
  hzu_loadUse : BitVec 1
  hzu_casWait : BitVec 1
  emFwd : BitVec 64
  exA : BitVec 64
  exB : BitVec 64
  aluA : BitVec 64
  aluB : BitVec 64
  aluY : BitVec 64
  alu_l0 : BitVec 64
  alu_l1 : BitVec 64
  alu_l2 : BitVec 64
  alu_l3 : BitVec 64
  alu_l4 : BitVec 64
  alu_l5 : BitVec 64
  alu_fill : BitVec 1
  alu_r0 : BitVec 64
  alu_r1 : BitVec 64
  alu_r2 : BitVec 64
  alu_r3 : BitVec 64
  alu_r4 : BitVec 64
  alu_r5 : BitVec 64
  alu_lts : BitVec 1
  alu_ltu : BitVec 1
  cmpOp : BitVec 4
  cmpY : BitVec 64
  lt : BitVec 1
  eq : BitVec 1
  brTaken : BitVec 1
  cmp_l0 : BitVec 64
  cmp_l1 : BitVec 64
  cmp_l2 : BitVec 64
  cmp_l3 : BitVec 64
  cmp_l4 : BitVec 64
  cmp_l5 : BitVec 64
  cmp_fill : BitVec 1
  cmp_r0 : BitVec 64
  cmp_r1 : BitVec 64
  cmp_r2 : BitVec 64
  cmp_r3 : BitVec 64
  cmp_r4 : BitVec 64
  cmp_r5 : BitVec 64
  cmp_lts : BitVec 1
  cmp_ltu : BitVec 1
  exAddr : BitVec 64
  divReq : BitVec 1
  divDone : BitVec 1
  divY : BitVec 64
  divTake : BitVec 1
  exBusy : BitVec 1
  dvu_sgn : BitVec 1
  dvu_remSel : BitVec 1
  dvu_aNeg : BitVec 1
  dvu_bNeg : BitVec 1
  dvu_ua : BitVec 64
  dvu_ub : BitVec 64
  dvu_start : BitVec 1
  dvu_last : BitVec 1
  dvu_t : BitVec 65
  dvu_ge : BitVec 1
  dvu_qbit : BitVec 1
  dvu_quo : BitVec 64
  dvu_rmd : BitVec 64
  czeroZero : BitVec 1
  czeroY : BitVec 64
  exY : BitVec 64
  holdF : BitVec 1
  holdD : BitVec 1
  taken : BitVec 1
  target : BitVec 64
  exLink : BitVec 64
  memBusy : BitVec 1
  casHit : BitVec 1
  memVal : BitVec 64
  wbVal : BitVec 64

def comb (i : Inputs) (r : Regs) : Wires :=
  let iaddr := r.pc
  let idInstr := (if r.fd_held = 1#1 then r.fd_instr else i.instr)
  let opcode := (BitVec.extractLsb 6 0 idInstr)
  let rd := (BitVec.extractLsb 11 7 idInstr)
  let f3 := (BitVec.extractLsb 14 12 idInstr)
  let rs1 := (BitVec.extractLsb 19 15 idInstr)
  let rs2 := (BitVec.extractLsb 24 20 idInstr)
  let immI := (((BitVec.ofNat 52 0) ++ (BitVec.extractLsb 31 20 idInstr)) ||| (if (BitVec.extractLsb 31 31 idInstr) = 1#1 then (BitVec.ofNat 64 18446744073709547520) else (BitVec.ofNat 64 0)))
  let immS := (((BitVec.ofNat 52 0) ++ ((BitVec.extractLsb 31 25 idInstr) ++ (BitVec.extractLsb 11 7 idInstr))) ||| (if (BitVec.extractLsb 31 31 idInstr) = 1#1 then (BitVec.ofNat 64 18446744073709547520) else (BitVec.ofNat 64 0)))
  let immB := (((BitVec.ofNat 51 0) ++ ((BitVec.extractLsb 31 31 idInstr) ++ ((BitVec.extractLsb 7 7 idInstr) ++ ((BitVec.extractLsb 30 25 idInstr) ++ ((BitVec.extractLsb 11 8 idInstr) ++ (BitVec.ofNat 1 0)))))) ||| (if (BitVec.extractLsb 31 31 idInstr) = 1#1 then (BitVec.ofNat 64 18446744073709543424) else (BitVec.ofNat 64 0)))
  let immU := (((BitVec.ofNat 32 0) ++ ((BitVec.extractLsb 31 12 idInstr) ++ (BitVec.ofNat 12 0))) ||| (if (BitVec.extractLsb 31 31 idInstr) = 1#1 then (BitVec.ofNat 64 18446744069414584320) else (BitVec.ofNat 64 0)))
  let immJ := (((BitVec.ofNat 43 0) ++ ((BitVec.extractLsb 31 31 idInstr) ++ ((BitVec.extractLsb 19 12 idInstr) ++ ((BitVec.extractLsb 20 20 idInstr) ++ ((BitVec.extractLsb 30 21 idInstr) ++ (BitVec.ofNat 1 0)))))) ||| (if (BitVec.extractLsb 31 31 idInstr) = 1#1 then (BitVec.ofNat 64 18446744073707454464) else (BitVec.ofNat 64 0)))
  let isM := ((BitVec.ofBool (opcode == (BitVec.ofNat 7 51))) &&& (BitVec.ofBool ((BitVec.extractLsb 31 25 idInstr) == (BitVec.ofNat 7 1))))
  let isDiv := (isM &&& (BitVec.extractLsb 2 2 f3))
  let isZicond := ((BitVec.ofBool (opcode == (BitVec.ofNat 7 51))) &&& (BitVec.ofBool ((BitVec.extractLsb 31 25 idInstr) == (BitVec.ofNat 7 7))))
  let isCzero := ((isZicond &&& (BitVec.extractLsb 2 2 f3)) &&& (BitVec.extractLsb 0 0 f3))
  let isOp := (((BitVec.ofBool (opcode == (BitVec.ofNat 7 51))) &&& (BitVec.not isM)) &&& (BitVec.not isZicond))
  let isOpImm := (BitVec.ofBool (opcode == (BitVec.ofNat 7 19)))
  let isLui := (BitVec.ofBool (opcode == (BitVec.ofNat 7 55)))
  let isAuipc := (BitVec.ofBool (opcode == (BitVec.ofNat 7 23)))
  let isJal := (BitVec.ofBool (opcode == (BitVec.ofNat 7 111)))
  let isJalr := (BitVec.ofBool (opcode == (BitVec.ofNat 7 103)))
  let isBr := (BitVec.ofBool (opcode == (BitVec.ofNat 7 99)))
  let isLoad := (BitVec.ofBool (opcode == (BitVec.ofNat 7 3)))
  let isStore := (BitVec.ofBool (opcode == (BitVec.ofNat 7 35)))
  let isCas := (((BitVec.ofBool (opcode == (BitVec.ofNat 7 47))) &&& (BitVec.ofBool (f3 == (BitVec.ofNat 3 3)))) &&& (BitVec.ofBool ((BitVec.extractLsb 31 27 idInstr) == (BitVec.ofNat 5 5))))
  let imm := (if isStore = 1#1 then immS else (if (isLui ||| isAuipc) = 1#1 then immU else (if isJal = 1#1 then immJ else (if isBr = 1#1 then immB else immI))))
  let idWe := (((((((((isOp ||| isOpImm) ||| isLui) ||| isAuipc) ||| isJal) ||| isJalr) ||| isLoad) ||| isCas) ||| isDiv) ||| isCzero)
  let idAluOp := (if isOp = 1#1 then ((BitVec.extractLsb 30 30 idInstr) ++ f3) else (if isOpImm = 1#1 then (((BitVec.ofBool (f3 == (BitVec.ofNat 3 5))) &&& (BitVec.extractLsb 30 30 idInstr)) ++ f3) else (BitVec.ofNat 4 0)))
  let rf1 := (List.getD [r.x_0, r.x_1, r.x_2, r.x_3, r.x_4, r.x_5, r.x_6, r.x_7, r.x_8, r.x_9, r.x_10, r.x_11, r.x_12, r.x_13, r.x_14, r.x_15, r.x_16, r.x_17, r.x_18, r.x_19, r.x_20, r.x_21, r.x_22, r.x_23, r.x_24, r.x_25, r.x_26, r.x_27, r.x_28, r.x_29, r.x_30, r.x_31] (rowMajorOffset [32] [BitVec.toNat rs1]) 0)
  let rf2 := (List.getD [r.x_0, r.x_1, r.x_2, r.x_3, r.x_4, r.x_5, r.x_6, r.x_7, r.x_8, r.x_9, r.x_10, r.x_11, r.x_12, r.x_13, r.x_14, r.x_15, r.x_16, r.x_17, r.x_18, r.x_19, r.x_20, r.x_21, r.x_22, r.x_23, r.x_24, r.x_25, r.x_26, r.x_27, r.x_28, r.x_29, r.x_30, r.x_31] (rowMajorOffset [32] [BitVec.toNat rs2]) 0)
  let rfC := (List.getD [r.x_0, r.x_1, r.x_2, r.x_3, r.x_4, r.x_5, r.x_6, r.x_7, r.x_8, r.x_9, r.x_10, r.x_11, r.x_12, r.x_13, r.x_14, r.x_15, r.x_16, r.x_17, r.x_18, r.x_19, r.x_20, r.x_21, r.x_22, r.x_23, r.x_24, r.x_25, r.x_26, r.x_27, r.x_28, r.x_29, r.x_30, r.x_31] (rowMajorOffset [32] [BitVec.toNat rd]) 0)
  let hzu_deLive := ((r.de_valid &&& r.de_we) &&& (BitVec.not (BitVec.ofBool (r.de_rd == (BitVec.ofNat 5 0)))))
  let hzu_emLive := ((r.em_valid &&& r.em_we) &&& (BitVec.not (BitVec.ofBool (r.em_rd == (BitVec.ofNat 5 0)))))
  let hzu_mwLive := ((r.mw_valid &&& r.mw_we) &&& (BitVec.not (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 0)))))
  let hzu_emHitA := (hzu_emLive &&& (BitVec.ofBool (r.em_rd == r.de_rs1)))
  let hzu_emHitB := (hzu_emLive &&& (BitVec.ofBool (r.em_rd == r.de_rs2)))
  let hzu_mwHitA := (hzu_mwLive &&& (BitVec.ofBool (r.mw_rd == r.de_rs1)))
  let hzu_mwHitB := (hzu_mwLive &&& (BitVec.ofBool (r.mw_rd == r.de_rs2)))
  let fwdA := (if hzu_emHitA = 1#1 then (BitVec.ofNat 2 1) else (if hzu_mwHitA = 1#1 then (BitVec.ofNat 2 2) else (BitVec.ofNat 2 0)))
  let fwdB := (if hzu_emHitB = 1#1 then (BitVec.ofNat 2 1) else (if hzu_mwHitB = 1#1 then (BitVec.ofNat 2 2) else (BitVec.ofNat 2 0)))
  let bypA := (hzu_mwLive &&& (BitVec.ofBool (r.mw_rd == rs1)))
  let bypB := (hzu_mwLive &&& (BitVec.ofBool (r.mw_rd == rs2)))
  let hzu_useA := (BitVec.ofBool (r.de_rd == rs1))
  let hzu_useB := (BitVec.ofBool (r.de_rd == rs2))
  let hzu_loadUse := (((r.de_valid &&& r.de_isLoad) &&& (BitVec.not (BitVec.ofBool (r.de_rd == (BitVec.ofNat 5 0))))) &&& (hzu_useA ||| hzu_useB))
  let hzu_casWait := ((isCas &&& (BitVec.not (BitVec.ofBool (rd == (BitVec.ofNat 5 0))))) &&& (((hzu_deLive &&& (BitVec.ofBool (r.de_rd == rd))) ||| (hzu_emLive &&& (BitVec.ofBool (r.em_rd == rd)))) ||| (hzu_mwLive &&& (BitVec.ofBool (r.mw_rd == rd)))))
  let stall := (hzu_loadUse ||| hzu_casWait)
  let emFwd := (if r.em_isLink = 1#1 then r.em_link else r.em_aluY)
  let cmpOp := (if (BitVec.extractLsb 1 1 r.de_f3) = 1#1 then (BitVec.ofNat 4 3) else (BitVec.ofNat 4 2))
  let divReq := (r.de_valid &&& r.de_isDiv)
  let dvu_sgn := (BitVec.not (BitVec.extractLsb 0 0 r.de_f3))
  let dvu_remSel := (BitVec.extractLsb 1 1 r.de_f3)
  let dvu_start := ((divReq &&& (BitVec.not r.dvu_busy)) &&& (BitVec.not r.dvu_doneR))
  let dvu_last := (r.dvu_busy &&& (BitVec.ofBool (r.dvu_cnt == (BitVec.ofNat 7 1))))
  let dvu_t := ((BitVec.extractLsb 63 0 r.dvu_rem) ++ (BitVec.extractLsb 63 63 r.dvu_num))
  let dvu_ge := (BitVec.ofBool (BitVec.ule r.dvu_dvsr dvu_t))
  let dvu_qbit := dvu_ge
  let dvu_quo := (if r.dvu_negQ = 1#1 then ((BitVec.ofNat 64 0) - r.dvu_num) else r.dvu_num)
  let dvu_rmd := (if r.dvu_negR = 1#1 then ((BitVec.ofNat 64 0) - (BitVec.extractLsb 63 0 r.dvu_rem)) else (BitVec.extractLsb 63 0 r.dvu_rem))
  let divDone := r.dvu_doneR
  let exBusy := (divReq &&& (BitVec.not divDone))
  let divY := (if r.dvu_wantRem = 1#1 then (if r.dvu_byZero = 1#1 then r.dvu_dvnd else dvu_rmd) else (if r.dvu_byZero = 1#1 then (BitVec.ofNat 64 18446744073709551615) else dvu_quo))
  let exLink := (r.de_pc + (BitVec.ofNat 64 4))
  let memBusy := ((r.em_valid &&& r.em_isCas) &&& (BitVec.not r.casPhase))
  let divTake := ((BitVec.not memBusy) &&& (BitVec.not exBusy))
  let holdF := ((stall ||| memBusy) ||| exBusy)
  let holdD := (memBusy ||| exBusy)
  let casHit := (BitVec.ofBool (i.drdata == r.em_c))
  let daddr := r.em_aluY
  let dwdata := r.em_sdata
  let dwrite := ((r.em_valid &&& r.em_isStore) ||| (((r.em_valid &&& r.em_isCas) &&& r.casPhase) &&& casHit))
  let memVal := (if r.em_isCas = 1#1 then i.drdata else (if r.em_isLink = 1#1 then r.em_link else r.em_aluY))
  let wbVal := (if r.mw_isLoad = 1#1 then i.drdata else r.mw_val)
  let idA := (if bypA = 1#1 then wbVal else rf1)
  let idB := (if bypB = 1#1 then wbVal else rf2)
  let exA := (if (BitVec.ofBool (fwdA == (BitVec.ofNat 2 1))) = 1#1 then emFwd else (if (BitVec.ofBool (fwdA == (BitVec.ofNat 2 2))) = 1#1 then wbVal else r.de_a))
  let exB := (if (BitVec.ofBool (fwdB == (BitVec.ofNat 2 1))) = 1#1 then emFwd else (if (BitVec.ofBool (fwdB == (BitVec.ofNat 2 2))) = 1#1 then wbVal else r.de_b))
  let aluA := (if r.de_isLui = 1#1 then (BitVec.ofNat 64 0) else (if r.de_isAuipc = 1#1 then r.de_pc else exA))
  let aluB := (if r.de_isOp = 1#1 then exB else r.de_imm)
  let alu_l0 := (if (BitVec.extractLsb 0 0 aluB) = 1#1 then (BitVec.shiftLeft aluA 1) else aluA)
  let alu_l1 := (if (BitVec.extractLsb 1 1 aluB) = 1#1 then (BitVec.shiftLeft alu_l0 2) else alu_l0)
  let alu_l2 := (if (BitVec.extractLsb 2 2 aluB) = 1#1 then (BitVec.shiftLeft alu_l1 4) else alu_l1)
  let alu_l3 := (if (BitVec.extractLsb 3 3 aluB) = 1#1 then (BitVec.shiftLeft alu_l2 8) else alu_l2)
  let alu_l4 := (if (BitVec.extractLsb 4 4 aluB) = 1#1 then (BitVec.shiftLeft alu_l3 16) else alu_l3)
  let alu_l5 := (if (BitVec.extractLsb 5 5 aluB) = 1#1 then (BitVec.shiftLeft alu_l4 32) else alu_l4)
  let alu_fill := ((BitVec.extractLsb 3 3 r.de_aluOp) &&& (BitVec.extractLsb 63 63 aluA))
  let alu_r0 := (if (BitVec.extractLsb 0 0 aluB) = 1#1 then ((BitVec.ushiftRight aluA 1) ||| (if alu_fill = 1#1 then (BitVec.ofNat 64 9223372036854775808) else (BitVec.ofNat 64 0))) else aluA)
  let alu_r1 := (if (BitVec.extractLsb 1 1 aluB) = 1#1 then ((BitVec.ushiftRight alu_r0 2) ||| (if alu_fill = 1#1 then (BitVec.ofNat 64 13835058055282163712) else (BitVec.ofNat 64 0))) else alu_r0)
  let alu_r2 := (if (BitVec.extractLsb 2 2 aluB) = 1#1 then ((BitVec.ushiftRight alu_r1 4) ||| (if alu_fill = 1#1 then (BitVec.ofNat 64 17293822569102704640) else (BitVec.ofNat 64 0))) else alu_r1)
  let alu_r3 := (if (BitVec.extractLsb 3 3 aluB) = 1#1 then ((BitVec.ushiftRight alu_r2 8) ||| (if alu_fill = 1#1 then (BitVec.ofNat 64 18374686479671623680) else (BitVec.ofNat 64 0))) else alu_r2)
  let alu_r4 := (if (BitVec.extractLsb 4 4 aluB) = 1#1 then ((BitVec.ushiftRight alu_r3 16) ||| (if alu_fill = 1#1 then (BitVec.ofNat 64 18446462598732840960) else (BitVec.ofNat 64 0))) else alu_r3)
  let alu_r5 := (if (BitVec.extractLsb 5 5 aluB) = 1#1 then ((BitVec.ushiftRight alu_r4 32) ||| (if alu_fill = 1#1 then (BitVec.ofNat 64 18446744069414584320) else (BitVec.ofNat 64 0))) else alu_r4)
  let alu_lts := (if ((BitVec.extractLsb 63 63 aluA) ^^^ (BitVec.extractLsb 63 63 aluB)) = 1#1 then (BitVec.extractLsb 63 63 aluA) else (BitVec.ofBool (BitVec.ult aluA aluB)))
  let alu_ltu := (BitVec.ofBool (BitVec.ult aluA aluB))
  let aluY := (if (BitVec.ofBool (r.de_aluOp == (BitVec.ofNat 4 0))) = 1#1 then (aluA + aluB) else (if (BitVec.ofBool (r.de_aluOp == (BitVec.ofNat 4 8))) = 1#1 then (aluA - aluB) else (if (BitVec.ofBool (r.de_aluOp == (BitVec.ofNat 4 1))) = 1#1 then alu_l5 else (if (BitVec.ofBool (r.de_aluOp == (BitVec.ofNat 4 2))) = 1#1 then ((BitVec.ofNat 63 0) ++ alu_lts) else (if (BitVec.ofBool (r.de_aluOp == (BitVec.ofNat 4 3))) = 1#1 then ((BitVec.ofNat 63 0) ++ alu_ltu) else (if (BitVec.ofBool (r.de_aluOp == (BitVec.ofNat 4 4))) = 1#1 then (aluA ^^^ aluB) else (if (BitVec.ofBool (r.de_aluOp == (BitVec.ofNat 4 5))) = 1#1 then alu_r5 else (if (BitVec.ofBool (r.de_aluOp == (BitVec.ofNat 4 13))) = 1#1 then alu_r5 else (if (BitVec.ofBool (r.de_aluOp == (BitVec.ofNat 4 6))) = 1#1 then (aluA ||| aluB) else (aluA &&& aluB))))))))))
  let cmp_l0 := (if (BitVec.extractLsb 0 0 exB) = 1#1 then (BitVec.shiftLeft exA 1) else exA)
  let cmp_l1 := (if (BitVec.extractLsb 1 1 exB) = 1#1 then (BitVec.shiftLeft cmp_l0 2) else cmp_l0)
  let cmp_l2 := (if (BitVec.extractLsb 2 2 exB) = 1#1 then (BitVec.shiftLeft cmp_l1 4) else cmp_l1)
  let cmp_l3 := (if (BitVec.extractLsb 3 3 exB) = 1#1 then (BitVec.shiftLeft cmp_l2 8) else cmp_l2)
  let cmp_l4 := (if (BitVec.extractLsb 4 4 exB) = 1#1 then (BitVec.shiftLeft cmp_l3 16) else cmp_l3)
  let cmp_l5 := (if (BitVec.extractLsb 5 5 exB) = 1#1 then (BitVec.shiftLeft cmp_l4 32) else cmp_l4)
  let cmp_fill := ((BitVec.extractLsb 3 3 cmpOp) &&& (BitVec.extractLsb 63 63 exA))
  let cmp_r0 := (if (BitVec.extractLsb 0 0 exB) = 1#1 then ((BitVec.ushiftRight exA 1) ||| (if cmp_fill = 1#1 then (BitVec.ofNat 64 9223372036854775808) else (BitVec.ofNat 64 0))) else exA)
  let cmp_r1 := (if (BitVec.extractLsb 1 1 exB) = 1#1 then ((BitVec.ushiftRight cmp_r0 2) ||| (if cmp_fill = 1#1 then (BitVec.ofNat 64 13835058055282163712) else (BitVec.ofNat 64 0))) else cmp_r0)
  let cmp_r2 := (if (BitVec.extractLsb 2 2 exB) = 1#1 then ((BitVec.ushiftRight cmp_r1 4) ||| (if cmp_fill = 1#1 then (BitVec.ofNat 64 17293822569102704640) else (BitVec.ofNat 64 0))) else cmp_r1)
  let cmp_r3 := (if (BitVec.extractLsb 3 3 exB) = 1#1 then ((BitVec.ushiftRight cmp_r2 8) ||| (if cmp_fill = 1#1 then (BitVec.ofNat 64 18374686479671623680) else (BitVec.ofNat 64 0))) else cmp_r2)
  let cmp_r4 := (if (BitVec.extractLsb 4 4 exB) = 1#1 then ((BitVec.ushiftRight cmp_r3 16) ||| (if cmp_fill = 1#1 then (BitVec.ofNat 64 18446462598732840960) else (BitVec.ofNat 64 0))) else cmp_r3)
  let cmp_r5 := (if (BitVec.extractLsb 5 5 exB) = 1#1 then ((BitVec.ushiftRight cmp_r4 32) ||| (if cmp_fill = 1#1 then (BitVec.ofNat 64 18446744069414584320) else (BitVec.ofNat 64 0))) else cmp_r4)
  let cmp_lts := (if ((BitVec.extractLsb 63 63 exA) ^^^ (BitVec.extractLsb 63 63 exB)) = 1#1 then (BitVec.extractLsb 63 63 exA) else (BitVec.ofBool (BitVec.ult exA exB)))
  let cmp_ltu := (BitVec.ofBool (BitVec.ult exA exB))
  let cmpY := (if (BitVec.ofBool (cmpOp == (BitVec.ofNat 4 0))) = 1#1 then (exA + exB) else (if (BitVec.ofBool (cmpOp == (BitVec.ofNat 4 8))) = 1#1 then (exA - exB) else (if (BitVec.ofBool (cmpOp == (BitVec.ofNat 4 1))) = 1#1 then cmp_l5 else (if (BitVec.ofBool (cmpOp == (BitVec.ofNat 4 2))) = 1#1 then ((BitVec.ofNat 63 0) ++ cmp_lts) else (if (BitVec.ofBool (cmpOp == (BitVec.ofNat 4 3))) = 1#1 then ((BitVec.ofNat 63 0) ++ cmp_ltu) else (if (BitVec.ofBool (cmpOp == (BitVec.ofNat 4 4))) = 1#1 then (exA ^^^ exB) else (if (BitVec.ofBool (cmpOp == (BitVec.ofNat 4 5))) = 1#1 then cmp_r5 else (if (BitVec.ofBool (cmpOp == (BitVec.ofNat 4 13))) = 1#1 then cmp_r5 else (if (BitVec.ofBool (cmpOp == (BitVec.ofNat 4 6))) = 1#1 then (exA ||| exB) else (exA &&& exB))))))))))
  let lt := (BitVec.extractLsb 0 0 cmpY)
  let eq := (BitVec.ofBool (exA == exB))
  let brTaken := (if (BitVec.ofBool (r.de_f3 == (BitVec.ofNat 3 0))) = 1#1 then eq else (if (BitVec.ofBool (r.de_f3 == (BitVec.ofNat 3 1))) = 1#1 then (BitVec.not eq) else (if (BitVec.extractLsb 0 0 r.de_f3) = 1#1 then (BitVec.not lt) else lt)))
  let exAddr := (if r.de_isCas = 1#1 then exA else aluY)
  let dvu_aNeg := (dvu_sgn &&& (BitVec.extractLsb 63 63 exA))
  let dvu_bNeg := (dvu_sgn &&& (BitVec.extractLsb 63 63 exB))
  let dvu_ua := (if dvu_aNeg = 1#1 then ((BitVec.ofNat 64 0) - exA) else exA)
  let dvu_ub := (if dvu_bNeg = 1#1 then ((BitVec.ofNat 64 0) - exB) else exB)
  let czeroZero := ((BitVec.ofBool (exB == (BitVec.ofNat 64 0))) ^^^ (BitVec.extractLsb 1 1 r.de_f3))
  let czeroY := (if czeroZero = 1#1 then (BitVec.ofNat 64 0) else exA)
  let exY := (if r.de_isDiv = 1#1 then divY else (if r.de_isCzero = 1#1 then czeroY else exAddr))
  let taken := (r.de_valid &&& ((r.de_isJal ||| r.de_isJalr) ||| (r.de_isBr &&& brTaken)))
  let flushID := taken
  let flushIF := taken
  let target := (if r.de_isJalr = 1#1 then (aluY &&& (BitVec.ofNat 64 18446744073709551614)) else (r.de_pc + r.de_imm))
  { iaddr := iaddr, daddr := daddr, dwdata := dwdata, dwrite := dwrite, idInstr := idInstr, opcode := opcode, rd := rd, f3 := f3, rs1 := rs1, rs2 := rs2, immI := immI, immS := immS, immB := immB, immU := immU, immJ := immJ, isOp := isOp, isOpImm := isOpImm, isLui := isLui, isAuipc := isAuipc, isJal := isJal, isJalr := isJalr, isBr := isBr, isLoad := isLoad, isStore := isStore, isCas := isCas, isM := isM, isDiv := isDiv, isZicond := isZicond, isCzero := isCzero, imm := imm, idWe := idWe, idAluOp := idAluOp, rf1 := rf1, rf2 := rf2, rfC := rfC, idA := idA, idB := idB, fwdA := fwdA, fwdB := fwdB, bypA := bypA, bypB := bypB, stall := stall, flushIF := flushIF, flushID := flushID, hzu_deLive := hzu_deLive, hzu_emLive := hzu_emLive, hzu_mwLive := hzu_mwLive, hzu_emHitA := hzu_emHitA, hzu_emHitB := hzu_emHitB, hzu_mwHitA := hzu_mwHitA, hzu_mwHitB := hzu_mwHitB, hzu_useA := hzu_useA, hzu_useB := hzu_useB, hzu_loadUse := hzu_loadUse, hzu_casWait := hzu_casWait, emFwd := emFwd, exA := exA, exB := exB, aluA := aluA, aluB := aluB, aluY := aluY, alu_l0 := alu_l0, alu_l1 := alu_l1, alu_l2 := alu_l2, alu_l3 := alu_l3, alu_l4 := alu_l4, alu_l5 := alu_l5, alu_fill := alu_fill, alu_r0 := alu_r0, alu_r1 := alu_r1, alu_r2 := alu_r2, alu_r3 := alu_r3, alu_r4 := alu_r4, alu_r5 := alu_r5, alu_lts := alu_lts, alu_ltu := alu_ltu, cmpOp := cmpOp, cmpY := cmpY, lt := lt, eq := eq, brTaken := brTaken, cmp_l0 := cmp_l0, cmp_l1 := cmp_l1, cmp_l2 := cmp_l2, cmp_l3 := cmp_l3, cmp_l4 := cmp_l4, cmp_l5 := cmp_l5, cmp_fill := cmp_fill, cmp_r0 := cmp_r0, cmp_r1 := cmp_r1, cmp_r2 := cmp_r2, cmp_r3 := cmp_r3, cmp_r4 := cmp_r4, cmp_r5 := cmp_r5, cmp_lts := cmp_lts, cmp_ltu := cmp_ltu, exAddr := exAddr, divReq := divReq, divDone := divDone, divY := divY, divTake := divTake, exBusy := exBusy, dvu_sgn := dvu_sgn, dvu_remSel := dvu_remSel, dvu_aNeg := dvu_aNeg, dvu_bNeg := dvu_bNeg, dvu_ua := dvu_ua, dvu_ub := dvu_ub, dvu_start := dvu_start, dvu_last := dvu_last, dvu_t := dvu_t, dvu_ge := dvu_ge, dvu_qbit := dvu_qbit, dvu_quo := dvu_quo, dvu_rmd := dvu_rmd, czeroZero := czeroZero, czeroY := czeroY, exY := exY, holdF := holdF, holdD := holdD, taken := taken, target := target, exLink := exLink, memBusy := memBusy, casHit := casHit, memVal := memVal, wbVal := wbVal }

def next (i : Inputs) (r : Regs) : Regs :=
  let w := comb i r
  {
    pc := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if w.taken = 1#1 then w.target else (if w.holdF = 1#1 then r.pc else (r.pc + (BitVec.ofNat 64 4))))),
    fd_valid := (if i.rst = 1#1 then (BitVec.ofNat 1 0) else (if w.flushIF = 1#1 then (BitVec.ofNat 1 0) else (if w.holdF = 1#1 then r.fd_valid else (BitVec.ofNat 1 1)))),
    fd_pc := (if (i.rst ||| w.holdF) = 1#1 then r.fd_pc else r.pc),
    fd_instr := w.idInstr,
    fd_held := (if i.rst = 1#1 then (BitVec.ofNat 1 0) else (if w.flushIF = 1#1 then (BitVec.ofNat 1 0) else w.holdF)),
    de_valid := (if i.rst = 1#1 then (BitVec.ofNat 1 0) else (if w.holdD = 1#1 then r.de_valid else (if (w.flushID ||| w.stall) = 1#1 then (BitVec.ofNat 1 0) else r.fd_valid))),
    de_pc := (if w.holdD = 1#1 then r.de_pc else r.fd_pc),
    de_rs1 := (if w.holdD = 1#1 then r.de_rs1 else w.rs1),
    de_rs2 := (if w.holdD = 1#1 then r.de_rs2 else w.rs2),
    de_rd := (if w.holdD = 1#1 then r.de_rd else w.rd),
    de_a := (if w.holdD = 1#1 then r.de_a else w.idA),
    de_b := (if w.holdD = 1#1 then r.de_b else w.idB),
    de_imm := (if w.holdD = 1#1 then r.de_imm else w.imm),
    de_aluOp := (if w.holdD = 1#1 then r.de_aluOp else w.idAluOp),
    de_f3 := (if w.holdD = 1#1 then r.de_f3 else w.f3),
    de_isOp := (if w.holdD = 1#1 then r.de_isOp else w.isOp),
    de_isLui := (if w.holdD = 1#1 then r.de_isLui else w.isLui),
    de_isAuipc := (if w.holdD = 1#1 then r.de_isAuipc else w.isAuipc),
    de_isJal := (if w.holdD = 1#1 then r.de_isJal else w.isJal),
    de_isJalr := (if w.holdD = 1#1 then r.de_isJalr else w.isJalr),
    de_isBr := (if w.holdD = 1#1 then r.de_isBr else w.isBr),
    de_isLoad := (if w.holdD = 1#1 then r.de_isLoad else w.isLoad),
    de_isStore := (if w.holdD = 1#1 then r.de_isStore else w.isStore),
    de_isCas := (if w.holdD = 1#1 then r.de_isCas else w.isCas),
    de_isDiv := (if w.holdD = 1#1 then r.de_isDiv else w.isDiv),
    de_isCzero := (if w.holdD = 1#1 then r.de_isCzero else w.isCzero),
    de_c := (if w.holdD = 1#1 then r.de_c else (List.getD [r.x_0, r.x_1, r.x_2, r.x_3, r.x_4, r.x_5, r.x_6, r.x_7, r.x_8, r.x_9, r.x_10, r.x_11, r.x_12, r.x_13, r.x_14, r.x_15, r.x_16, r.x_17, r.x_18, r.x_19, r.x_20, r.x_21, r.x_22, r.x_23, r.x_24, r.x_25, r.x_26, r.x_27, r.x_28, r.x_29, r.x_30, r.x_31] (rowMajorOffset [32] [BitVec.toNat w.rd]) 0)),
    de_we := (if w.holdD = 1#1 then r.de_we else w.idWe),
    em_valid := (if i.rst = 1#1 then (BitVec.ofNat 1 0) else (if w.memBusy = 1#1 then r.em_valid else (if w.exBusy = 1#1 then (BitVec.ofNat 1 0) else r.de_valid))),
    em_pc := (if w.holdD = 1#1 then r.em_pc else r.de_pc),
    em_rd := (if w.holdD = 1#1 then r.em_rd else r.de_rd),
    em_we := (if w.holdD = 1#1 then r.em_we else r.de_we),
    em_isLoad := (if w.holdD = 1#1 then r.em_isLoad else r.de_isLoad),
    em_isStore := (if w.holdD = 1#1 then r.em_isStore else r.de_isStore),
    em_isCas := (if w.holdD = 1#1 then r.em_isCas else r.de_isCas),
    em_c := (if w.holdD = 1#1 then r.em_c else r.de_c),
    em_isLink := (if w.holdD = 1#1 then r.em_isLink else (r.de_isJal ||| r.de_isJalr)),
    em_aluY := (if w.holdD = 1#1 then r.em_aluY else w.exY),
    em_link := (if w.holdD = 1#1 then r.em_link else w.exLink),
    em_sdata := (if w.holdD = 1#1 then r.em_sdata else w.exB),
    mw_valid := (if i.rst = 1#1 then (BitVec.ofNat 1 0) else (if w.memBusy = 1#1 then (BitVec.ofNat 1 0) else r.em_valid)),
    mw_pc := r.em_pc,
    mw_rd := r.em_rd,
    mw_we := r.em_we,
    mw_val := w.memVal,
    mw_isLoad := (r.em_isLoad &&& (BitVec.not r.em_isCas)),
    casPhase := (if i.rst = 1#1 then (BitVec.ofNat 1 0) else w.memBusy),
    dvu_num := (if w.dvu_start = 1#1 then w.dvu_ua else (if r.dvu_busy = 1#1 then ((BitVec.extractLsb 62 0 r.dvu_num) ++ w.dvu_qbit) else r.dvu_num)),
    dvu_rem := (if w.dvu_start = 1#1 then (BitVec.ofNat 65 0) else (if r.dvu_busy = 1#1 then (if w.dvu_ge = 1#1 then (w.dvu_t - r.dvu_dvsr) else w.dvu_t) else r.dvu_rem)),
    dvu_dvsr := (if w.dvu_start = 1#1 then ((BitVec.ofNat 1 0) ++ w.dvu_ub) else r.dvu_dvsr),
    dvu_cnt := (if i.rst = 1#1 then (BitVec.ofNat 7 0) else (if w.dvu_start = 1#1 then (BitVec.ofNat 7 64) else (if r.dvu_busy = 1#1 then (r.dvu_cnt - (BitVec.ofNat 7 1)) else r.dvu_cnt))),
    dvu_busy := (if i.rst = 1#1 then (BitVec.ofNat 1 0) else (if w.dvu_start = 1#1 then (BitVec.ofNat 1 1) else (if w.dvu_last = 1#1 then (BitVec.ofNat 1 0) else r.dvu_busy))),
    dvu_doneR := (if i.rst = 1#1 then (BitVec.ofNat 1 0) else (if w.dvu_last = 1#1 then (BitVec.ofNat 1 1) else (if (w.divTake &&& r.dvu_doneR) = 1#1 then (BitVec.ofNat 1 0) else r.dvu_doneR))),
    dvu_negQ := (if w.dvu_start = 1#1 then (w.dvu_aNeg ^^^ w.dvu_bNeg) else r.dvu_negQ),
    dvu_negR := (if w.dvu_start = 1#1 then w.dvu_aNeg else r.dvu_negR),
    dvu_byZero := (if w.dvu_start = 1#1 then (BitVec.ofBool (w.exB == (BitVec.ofNat 64 0))) else r.dvu_byZero),
    dvu_dvnd := (if w.dvu_start = 1#1 then w.exA else r.dvu_dvnd),
    dvu_wantRem := (if w.dvu_start = 1#1 then w.dvu_remSel else r.dvu_wantRem),
    x_0 := (BitVec.ofNat 64 0),
    x_1 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 1)))) = 1#1 then w.wbVal else r.x_1)),
    x_2 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 2)))) = 1#1 then w.wbVal else r.x_2)),
    x_3 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 3)))) = 1#1 then w.wbVal else r.x_3)),
    x_4 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 4)))) = 1#1 then w.wbVal else r.x_4)),
    x_5 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 5)))) = 1#1 then w.wbVal else r.x_5)),
    x_6 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 6)))) = 1#1 then w.wbVal else r.x_6)),
    x_7 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 7)))) = 1#1 then w.wbVal else r.x_7)),
    x_8 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 8)))) = 1#1 then w.wbVal else r.x_8)),
    x_9 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 9)))) = 1#1 then w.wbVal else r.x_9)),
    x_10 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 10)))) = 1#1 then w.wbVal else r.x_10)),
    x_11 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 11)))) = 1#1 then w.wbVal else r.x_11)),
    x_12 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 12)))) = 1#1 then w.wbVal else r.x_12)),
    x_13 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 13)))) = 1#1 then w.wbVal else r.x_13)),
    x_14 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 14)))) = 1#1 then w.wbVal else r.x_14)),
    x_15 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 15)))) = 1#1 then w.wbVal else r.x_15)),
    x_16 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 16)))) = 1#1 then w.wbVal else r.x_16)),
    x_17 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 17)))) = 1#1 then w.wbVal else r.x_17)),
    x_18 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 18)))) = 1#1 then w.wbVal else r.x_18)),
    x_19 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 19)))) = 1#1 then w.wbVal else r.x_19)),
    x_20 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 20)))) = 1#1 then w.wbVal else r.x_20)),
    x_21 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 21)))) = 1#1 then w.wbVal else r.x_21)),
    x_22 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 22)))) = 1#1 then w.wbVal else r.x_22)),
    x_23 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 23)))) = 1#1 then w.wbVal else r.x_23)),
    x_24 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 24)))) = 1#1 then w.wbVal else r.x_24)),
    x_25 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 25)))) = 1#1 then w.wbVal else r.x_25)),
    x_26 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 26)))) = 1#1 then w.wbVal else r.x_26)),
    x_27 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 27)))) = 1#1 then w.wbVal else r.x_27)),
    x_28 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 28)))) = 1#1 then w.wbVal else r.x_28)),
    x_29 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 29)))) = 1#1 then w.wbVal else r.x_29)),
    x_30 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 30)))) = 1#1 then w.wbVal else r.x_30)),
    x_31 := (if i.rst = 1#1 then (BitVec.ofNat 64 0) else (if ((r.mw_valid &&& r.mw_we) &&& (BitVec.ofBool (r.mw_rd == (BitVec.ofNat 5 31)))) = 1#1 then w.wbVal else r.x_31)) }

def toState (c : BitVec 1) (i : Inputs) (r : Regs) (w : Wires) : State :=
  [(`clk, .sig ⟨1, c⟩),
   (`rst, .sig ⟨1, i.rst⟩),
   (`instr, .sig ⟨32, i.instr⟩),
   (`drdata, .sig ⟨64, i.drdata⟩),
   (`iaddr, .sig ⟨64, w.iaddr⟩),
   (`daddr, .sig ⟨64, w.daddr⟩),
   (`dwdata, .sig ⟨64, w.dwdata⟩),
   (`dwrite, .sig ⟨1, w.dwrite⟩),
   (`pc, .sig ⟨64, r.pc⟩),
   (`fd_valid, .sig ⟨1, r.fd_valid⟩),
   (`fd_pc, .sig ⟨64, r.fd_pc⟩),
   (`fd_instr, .sig ⟨32, r.fd_instr⟩),
   (`fd_held, .sig ⟨1, r.fd_held⟩),
   (`de_valid, .sig ⟨1, r.de_valid⟩),
   (`de_pc, .sig ⟨64, r.de_pc⟩),
   (`de_rs1, .sig ⟨5, r.de_rs1⟩),
   (`de_rs2, .sig ⟨5, r.de_rs2⟩),
   (`de_rd, .sig ⟨5, r.de_rd⟩),
   (`de_a, .sig ⟨64, r.de_a⟩),
   (`de_b, .sig ⟨64, r.de_b⟩),
   (`de_imm, .sig ⟨64, r.de_imm⟩),
   (`de_aluOp, .sig ⟨4, r.de_aluOp⟩),
   (`de_f3, .sig ⟨3, r.de_f3⟩),
   (`de_isOp, .sig ⟨1, r.de_isOp⟩),
   (`de_isLui, .sig ⟨1, r.de_isLui⟩),
   (`de_isAuipc, .sig ⟨1, r.de_isAuipc⟩),
   (`de_isJal, .sig ⟨1, r.de_isJal⟩),
   (`de_isJalr, .sig ⟨1, r.de_isJalr⟩),
   (`de_isBr, .sig ⟨1, r.de_isBr⟩),
   (`de_isLoad, .sig ⟨1, r.de_isLoad⟩),
   (`de_isStore, .sig ⟨1, r.de_isStore⟩),
   (`de_isCas, .sig ⟨1, r.de_isCas⟩),
   (`de_isDiv, .sig ⟨1, r.de_isDiv⟩),
   (`de_isCzero, .sig ⟨1, r.de_isCzero⟩),
   (`de_c, .sig ⟨64, r.de_c⟩),
   (`de_we, .sig ⟨1, r.de_we⟩),
   (`em_valid, .sig ⟨1, r.em_valid⟩),
   (`em_pc, .sig ⟨64, r.em_pc⟩),
   (`em_rd, .sig ⟨5, r.em_rd⟩),
   (`em_we, .sig ⟨1, r.em_we⟩),
   (`em_isLoad, .sig ⟨1, r.em_isLoad⟩),
   (`em_isStore, .sig ⟨1, r.em_isStore⟩),
   (`em_isCas, .sig ⟨1, r.em_isCas⟩),
   (`em_c, .sig ⟨64, r.em_c⟩),
   (`em_isLink, .sig ⟨1, r.em_isLink⟩),
   (`em_aluY, .sig ⟨64, r.em_aluY⟩),
   (`em_link, .sig ⟨64, r.em_link⟩),
   (`em_sdata, .sig ⟨64, r.em_sdata⟩),
   (`mw_valid, .sig ⟨1, r.mw_valid⟩),
   (`mw_pc, .sig ⟨64, r.mw_pc⟩),
   (`mw_rd, .sig ⟨5, r.mw_rd⟩),
   (`mw_we, .sig ⟨1, r.mw_we⟩),
   (`mw_val, .sig ⟨64, r.mw_val⟩),
   (`mw_isLoad, .sig ⟨1, r.mw_isLoad⟩),
   (`casPhase, .sig ⟨1, r.casPhase⟩),
   (`idInstr, .sig ⟨32, w.idInstr⟩),
   (`opcode, .sig ⟨7, w.opcode⟩),
   (`rd, .sig ⟨5, w.rd⟩),
   (`f3, .sig ⟨3, w.f3⟩),
   (`rs1, .sig ⟨5, w.rs1⟩),
   (`rs2, .sig ⟨5, w.rs2⟩),
   (`immI, .sig ⟨64, w.immI⟩),
   (`immS, .sig ⟨64, w.immS⟩),
   (`immB, .sig ⟨64, w.immB⟩),
   (`immU, .sig ⟨64, w.immU⟩),
   (`immJ, .sig ⟨64, w.immJ⟩),
   (`isOp, .sig ⟨1, w.isOp⟩),
   (`isOpImm, .sig ⟨1, w.isOpImm⟩),
   (`isLui, .sig ⟨1, w.isLui⟩),
   (`isAuipc, .sig ⟨1, w.isAuipc⟩),
   (`isJal, .sig ⟨1, w.isJal⟩),
   (`isJalr, .sig ⟨1, w.isJalr⟩),
   (`isBr, .sig ⟨1, w.isBr⟩),
   (`isLoad, .sig ⟨1, w.isLoad⟩),
   (`isStore, .sig ⟨1, w.isStore⟩),
   (`isCas, .sig ⟨1, w.isCas⟩),
   (`isM, .sig ⟨1, w.isM⟩),
   (`isDiv, .sig ⟨1, w.isDiv⟩),
   (`isZicond, .sig ⟨1, w.isZicond⟩),
   (`isCzero, .sig ⟨1, w.isCzero⟩),
   (`imm, .sig ⟨64, w.imm⟩),
   (`idWe, .sig ⟨1, w.idWe⟩),
   (`idAluOp, .sig ⟨4, w.idAluOp⟩),
   (`rf1, .sig ⟨64, w.rf1⟩),
   (`rf2, .sig ⟨64, w.rf2⟩),
   (`rfC, .sig ⟨64, w.rfC⟩),
   (`idA, .sig ⟨64, w.idA⟩),
   (`idB, .sig ⟨64, w.idB⟩),
   (`fwdA, .sig ⟨2, w.fwdA⟩),
   (`fwdB, .sig ⟨2, w.fwdB⟩),
   (`bypA, .sig ⟨1, w.bypA⟩),
   (`bypB, .sig ⟨1, w.bypB⟩),
   (`stall, .sig ⟨1, w.stall⟩),
   (`flushIF, .sig ⟨1, w.flushIF⟩),
   (`flushID, .sig ⟨1, w.flushID⟩),
   (`hzu.deLive, .sig ⟨1, w.hzu_deLive⟩),
   (`hzu.emLive, .sig ⟨1, w.hzu_emLive⟩),
   (`hzu.mwLive, .sig ⟨1, w.hzu_mwLive⟩),
   (`hzu.emHitA, .sig ⟨1, w.hzu_emHitA⟩),
   (`hzu.emHitB, .sig ⟨1, w.hzu_emHitB⟩),
   (`hzu.mwHitA, .sig ⟨1, w.hzu_mwHitA⟩),
   (`hzu.mwHitB, .sig ⟨1, w.hzu_mwHitB⟩),
   (`hzu.useA, .sig ⟨1, w.hzu_useA⟩),
   (`hzu.useB, .sig ⟨1, w.hzu_useB⟩),
   (`hzu.loadUse, .sig ⟨1, w.hzu_loadUse⟩),
   (`hzu.casWait, .sig ⟨1, w.hzu_casWait⟩),
   (`emFwd, .sig ⟨64, w.emFwd⟩),
   (`exA, .sig ⟨64, w.exA⟩),
   (`exB, .sig ⟨64, w.exB⟩),
   (`aluA, .sig ⟨64, w.aluA⟩),
   (`aluB, .sig ⟨64, w.aluB⟩),
   (`aluY, .sig ⟨64, w.aluY⟩),
   (`alu.l0, .sig ⟨64, w.alu_l0⟩),
   (`alu.l1, .sig ⟨64, w.alu_l1⟩),
   (`alu.l2, .sig ⟨64, w.alu_l2⟩),
   (`alu.l3, .sig ⟨64, w.alu_l3⟩),
   (`alu.l4, .sig ⟨64, w.alu_l4⟩),
   (`alu.l5, .sig ⟨64, w.alu_l5⟩),
   (`alu.fill, .sig ⟨1, w.alu_fill⟩),
   (`alu.r0, .sig ⟨64, w.alu_r0⟩),
   (`alu.r1, .sig ⟨64, w.alu_r1⟩),
   (`alu.r2, .sig ⟨64, w.alu_r2⟩),
   (`alu.r3, .sig ⟨64, w.alu_r3⟩),
   (`alu.r4, .sig ⟨64, w.alu_r4⟩),
   (`alu.r5, .sig ⟨64, w.alu_r5⟩),
   (`alu.lts, .sig ⟨1, w.alu_lts⟩),
   (`alu.ltu, .sig ⟨1, w.alu_ltu⟩),
   (`cmpOp, .sig ⟨4, w.cmpOp⟩),
   (`cmpY, .sig ⟨64, w.cmpY⟩),
   (`lt, .sig ⟨1, w.lt⟩),
   (`eq, .sig ⟨1, w.eq⟩),
   (`brTaken, .sig ⟨1, w.brTaken⟩),
   (`cmp.l0, .sig ⟨64, w.cmp_l0⟩),
   (`cmp.l1, .sig ⟨64, w.cmp_l1⟩),
   (`cmp.l2, .sig ⟨64, w.cmp_l2⟩),
   (`cmp.l3, .sig ⟨64, w.cmp_l3⟩),
   (`cmp.l4, .sig ⟨64, w.cmp_l4⟩),
   (`cmp.l5, .sig ⟨64, w.cmp_l5⟩),
   (`cmp.fill, .sig ⟨1, w.cmp_fill⟩),
   (`cmp.r0, .sig ⟨64, w.cmp_r0⟩),
   (`cmp.r1, .sig ⟨64, w.cmp_r1⟩),
   (`cmp.r2, .sig ⟨64, w.cmp_r2⟩),
   (`cmp.r3, .sig ⟨64, w.cmp_r3⟩),
   (`cmp.r4, .sig ⟨64, w.cmp_r4⟩),
   (`cmp.r5, .sig ⟨64, w.cmp_r5⟩),
   (`cmp.lts, .sig ⟨1, w.cmp_lts⟩),
   (`cmp.ltu, .sig ⟨1, w.cmp_ltu⟩),
   (`exAddr, .sig ⟨64, w.exAddr⟩),
   (`divReq, .sig ⟨1, w.divReq⟩),
   (`divDone, .sig ⟨1, w.divDone⟩),
   (`divY, .sig ⟨64, w.divY⟩),
   (`divTake, .sig ⟨1, w.divTake⟩),
   (`exBusy, .sig ⟨1, w.exBusy⟩),
   (`dvu.sgn, .sig ⟨1, w.dvu_sgn⟩),
   (`dvu.remSel, .sig ⟨1, w.dvu_remSel⟩),
   (`dvu.num, .sig ⟨64, r.dvu_num⟩),
   (`dvu.rem, .sig ⟨65, r.dvu_rem⟩),
   (`dvu.dvsr, .sig ⟨65, r.dvu_dvsr⟩),
   (`dvu.cnt, .sig ⟨7, r.dvu_cnt⟩),
   (`dvu.busy, .sig ⟨1, r.dvu_busy⟩),
   (`dvu.doneR, .sig ⟨1, r.dvu_doneR⟩),
   (`dvu.negQ, .sig ⟨1, r.dvu_negQ⟩),
   (`dvu.negR, .sig ⟨1, r.dvu_negR⟩),
   (`dvu.byZero, .sig ⟨1, r.dvu_byZero⟩),
   (`dvu.dvnd, .sig ⟨64, r.dvu_dvnd⟩),
   (`dvu.wantRem, .sig ⟨1, r.dvu_wantRem⟩),
   (`dvu.aNeg, .sig ⟨1, w.dvu_aNeg⟩),
   (`dvu.bNeg, .sig ⟨1, w.dvu_bNeg⟩),
   (`dvu.ua, .sig ⟨64, w.dvu_ua⟩),
   (`dvu.ub, .sig ⟨64, w.dvu_ub⟩),
   (`dvu.start, .sig ⟨1, w.dvu_start⟩),
   (`dvu.last, .sig ⟨1, w.dvu_last⟩),
   (`dvu.t, .sig ⟨65, w.dvu_t⟩),
   (`dvu.ge, .sig ⟨1, w.dvu_ge⟩),
   (`dvu.qbit, .sig ⟨1, w.dvu_qbit⟩),
   (`dvu.quo, .sig ⟨64, w.dvu_quo⟩),
   (`dvu.rmd, .sig ⟨64, w.dvu_rmd⟩),
   (`czeroZero, .sig ⟨1, w.czeroZero⟩),
   (`czeroY, .sig ⟨64, w.czeroY⟩),
   (`exY, .sig ⟨64, w.exY⟩),
   (`holdF, .sig ⟨1, w.holdF⟩),
   (`holdD, .sig ⟨1, w.holdD⟩),
   (`taken, .sig ⟨1, w.taken⟩),
   (`target, .sig ⟨64, w.target⟩),
   (`exLink, .sig ⟨64, w.exLink⟩),
   (`memBusy, .sig ⟨1, w.memBusy⟩),
   (`casHit, .sig ⟨1, w.casHit⟩),
   (`memVal, .sig ⟨64, w.memVal⟩),
   (`wbVal, .sig ⟨64, w.wbVal⟩),
   (`x, .mem [⟨64, r.x_0⟩, ⟨64, r.x_1⟩, ⟨64, r.x_2⟩, ⟨64, r.x_3⟩, ⟨64, r.x_4⟩, ⟨64, r.x_5⟩, ⟨64, r.x_6⟩, ⟨64, r.x_7⟩, ⟨64, r.x_8⟩, ⟨64, r.x_9⟩, ⟨64, r.x_10⟩, ⟨64, r.x_11⟩, ⟨64, r.x_12⟩, ⟨64, r.x_13⟩, ⟨64, r.x_14⟩, ⟨64, r.x_15⟩, ⟨64, r.x_16⟩, ⟨64, r.x_17⟩, ⟨64, r.x_18⟩, ⟨64, r.x_19⟩, ⟨64, r.x_20⟩, ⟨64, r.x_21⟩, ⟨64, r.x_22⟩, ⟨64, r.x_23⟩, ⟨64, r.x_24⟩, ⟨64, r.x_25⟩, ⟨64, r.x_26⟩, ⟨64, r.x_27⟩, ⟨64, r.x_28⟩, ⟨64, r.x_29⟩, ⟨64, r.x_30⟩, ⟨64, r.x_31⟩])]

def inputsOf (i : Inputs) : State :=
  [(`rst, .sig ⟨1, i.rst⟩),
   (`instr, .sig ⟨32, i.instr⟩),
   (`drdata, .sig ⟨64, i.drdata⟩)]

/-- **One tick of `riscvPipelined` is one step of the model**: from any state of the design's
shape, with any inputs driven, the settle, the edge and the second settle land on the model's
next registers and the wires those registers produce. -/
theorem tick (c : BitVec 1) (i0 i : Inputs) (r : Regs) (w : Wires) :
    riscvPipelined.stepClock `clk (toState c i0 r w) (inputsOf i) =
      .ok (toState c i (next i r) (comb i (next i r))) := by
  kernel_rfl

/-- The power-up state has the model's shape, with every field zero. -/
theorem initState_eq : riscvPipelined.initState =
    toState 0 ⟨0, 0, 0⟩
      ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  kernel_rfl

/-- info: 'PipeTick.tick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tick

/-- info: 'PipeTick.initState_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms initState_eq

end PipeTick
