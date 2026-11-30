-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

/-!
The 3x3 blur compiled to RV64I by VeIR's own backend, as `scripts/veirblur.sh` emits it.

**Generated. Do not edit.** The source is `scripts/genblur.py` and the chain that turns it into
these words is in that script's header, along with what is third-party about it and what is not.

155 instructions: a four-instruction prologue pointing the function at the testbench's frame, the
150-instruction `blur` itself, and a halt.
-/

namespace CircuitHdl

/-- The instruction image, one word per entry, as `RiscvModel.fetch` indexes it.

The disassembly beside each word is `llvm-objdump`'s, and is a comment: Lean reads the words.
A byte offset rather than a word index labels each line, since that is what the branch targets
in the listing are expressed in. -/
def veirBlurProgram : List (BitVec 32) := [
  -- _start:
  0x00000513,  --   0  li a0, 0
  0x0a000593,  --   4  li a1, 160
  0x008000ef,  --   8  jal 0x10 <blur>
  0x25c0006f,  --   c  j 0x268 <halt>
  -- blur:
  0x00000613,  --  10  li a2, 0
  0x0040006f,  --  14  j 0x18 <blur+0x8>
  0x00c046b3,  --  18  xor a3, zero, a2
  0x0016b693,  --  1c  seqz a3, a3
  0x40d006b3,  --  20  neg a3, a3
  0x00300713,  --  24  li a4, 3
  0x00c74733,  --  28  xor a4, a4, a2
  0x00173713,  --  2c  seqz a4, a4
  0x40e00733,  --  30  neg a4, a4
  0xfd850793,  --  34  addi a5, a0, -40
  0x0286f693,  --  38  andi a3, a3, 40
  0x00d786b3,  --  3c  add a3, a5, a3
  0x02850793,  --  40  addi a5, a0, 40
  0x02877713,  --  44  andi a4, a4, 40
  0x40e78733,  --  48  sub a4, a5, a4
  0x00000793,  --  4c  li a5, 0
  0x0040006f,  --  50  j 0x54 <blur+0x44>
  0xfff78813,  --  54  addi a6, a5, -1
  0x00f048b3,  --  58  xor a7, zero, a5
  0x0018b893,  --  5c  seqz a7, a7
  0x01180833,  --  60  add a6, a6, a7
  0x00178893,  --  64  addi a7, a5, 1
  0x00400293,  --  68  li t0, 4
  0x00f2c2b3,  --  6c  xor t0, t0, a5
  0x0012b293,  --  70  seqz t0, t0
  0x40588333,  --  74  sub t1, a7, t0
  0x00381293,  --  78  slli t0, a6, 3
  0x00379893,  --  7c  slli a7, a5, 3
  0x00331813,  --  80  slli a6, t1, 3
  0x00568333,  --  84  add t1, a3, t0
  0x00033303,  --  88  ld t1, 0(t1)
  0x0ff37393,  --  8c  andi t2, t1, 255
  0x00835e13,  --  90  srli t3, t1, 8
  0x0ffe7e13,  --  94  andi t3, t3, 255
  0x01035313,  --  98  srli t1, t1, 16
  0x0ff37313,  --  9c  andi t1, t1, 255
  0x01168eb3,  --  a0  add t4, a3, a7
  0x000ebe83,  --  a4  ld t4, 0(t4)
  0x0ffeff13,  --  a8  andi t5, t4, 255
  0x001f1f13,  --  ac  slli t5, t5, 1
  0x01e383b3,  --  b0  add t2, t2, t5
  0x008edf13,  --  b4  srli t5, t4, 8
  0x0fff7f13,  --  b8  andi t5, t5, 255
  0x001f1f13,  --  bc  slli t5, t5, 1
  0x01ee0e33,  --  c0  add t3, t3, t5
  0x010ede93,  --  c4  srli t4, t4, 16
  0x0ffefe93,  --  c8  andi t4, t4, 255
  0x001e9e93,  --  cc  slli t4, t4, 1
  0x01d30333,  --  d0  add t1, t1, t4
  0x01068eb3,  --  d4  add t4, a3, a6
  0x000ebe83,  --  d8  ld t4, 0(t4)
  0x0ffeff13,  --  dc  andi t5, t4, 255
  0x01e383b3,  --  e0  add t2, t2, t5
  0x008edf13,  --  e4  srli t5, t4, 8
  0x0fff7f13,  --  e8  andi t5, t5, 255
  0x01ee0e33,  --  ec  add t3, t3, t5
  0x010ede93,  --  f0  srli t4, t4, 16
  0x0ffefe93,  --  f4  andi t4, t4, 255
  0x01d30333,  --  f8  add t1, t1, t4
  0x00550eb3,  --  fc  add t4, a0, t0
  0x000ebe83,  -- 100  ld t4, 0(t4)
  0x0ffeff13,  -- 104  andi t5, t4, 255
  0x001f1f13,  -- 108  slli t5, t5, 1
  0x01e383b3,  -- 10c  add t2, t2, t5
  0x008edf13,  -- 110  srli t5, t4, 8
  0x0fff7f13,  -- 114  andi t5, t5, 255
  0x001f1f13,  -- 118  slli t5, t5, 1
  0x01ee0e33,  -- 11c  add t3, t3, t5
  0x010ede93,  -- 120  srli t4, t4, 16
  0x0ffefe93,  -- 124  andi t4, t4, 255
  0x001e9e93,  -- 128  slli t4, t4, 1
  0x01d30333,  -- 12c  add t1, t1, t4
  0x01150eb3,  -- 130  add t4, a0, a7
  0x000ebe83,  -- 134  ld t4, 0(t4)
  0x0ffeff13,  -- 138  andi t5, t4, 255
  0x002f1f13,  -- 13c  slli t5, t5, 2
  0x01e383b3,  -- 140  add t2, t2, t5
  0x008edf13,  -- 144  srli t5, t4, 8
  0x0fff7f13,  -- 148  andi t5, t5, 255
  0x002f1f13,  -- 14c  slli t5, t5, 2
  0x01ee0e33,  -- 150  add t3, t3, t5
  0x010ede93,  -- 154  srli t4, t4, 16
  0x0ffefe93,  -- 158  andi t4, t4, 255
  0x002e9e93,  -- 15c  slli t4, t4, 2
  0x01d30333,  -- 160  add t1, t1, t4
  0x01050eb3,  -- 164  add t4, a0, a6
  0x000ebe83,  -- 168  ld t4, 0(t4)
  0x0ffeff13,  -- 16c  andi t5, t4, 255
  0x001f1f13,  -- 170  slli t5, t5, 1
  0x01e383b3,  -- 174  add t2, t2, t5
  0x008edf13,  -- 178  srli t5, t4, 8
  0x0fff7f13,  -- 17c  andi t5, t5, 255
  0x001f1f13,  -- 180  slli t5, t5, 1
  0x01ee0e33,  -- 184  add t3, t3, t5
  0x010ede93,  -- 188  srli t4, t4, 16
  0x0ffefe93,  -- 18c  andi t4, t4, 255
  0x001e9e93,  -- 190  slli t4, t4, 1
  0x01d30333,  -- 194  add t1, t1, t4
  0x005702b3,  -- 198  add t0, a4, t0
  0x0002b283,  -- 19c  ld t0, 0(t0)
  0x0ff2fe93,  -- 1a0  andi t4, t0, 255
  0x01d383b3,  -- 1a4  add t2, t2, t4
  0x0082de93,  -- 1a8  srli t4, t0, 8
  0x0ffefe93,  -- 1ac  andi t4, t4, 255
  0x01de0e33,  -- 1b0  add t3, t3, t4
  0x0102d293,  -- 1b4  srli t0, t0, 16
  0x0ff2f293,  -- 1b8  andi t0, t0, 255
  0x005302b3,  -- 1bc  add t0, t1, t0
  0x011708b3,  -- 1c0  add a7, a4, a7
  0x0008b883,  -- 1c4  ld a7, 0(a7)
  0x0ff8f313,  -- 1c8  andi t1, a7, 255
  0x00131313,  -- 1cc  slli t1, t1, 1
  0x00638333,  -- 1d0  add t1, t2, t1
  0x0088d393,  -- 1d4  srli t2, a7, 8
  0x0ff3f393,  -- 1d8  andi t2, t2, 255
  0x00139393,  -- 1dc  slli t2, t2, 1
  0x007e03b3,  -- 1e0  add t2, t3, t2
  0x0108d893,  -- 1e4  srli a7, a7, 16
  0x0ff8f893,  -- 1e8  andi a7, a7, 255
  0x00189893,  -- 1ec  slli a7, a7, 1
  0x011288b3,  -- 1f0  add a7, t0, a7
  0x01070833,  -- 1f4  add a6, a4, a6
  0x00083803,  -- 1f8  ld a6, 0(a6)
  0x0ff87293,  -- 1fc  andi t0, a6, 255
  0x005302b3,  -- 200  add t0, t1, t0
  0x00885313,  -- 204  srli t1, a6, 8
  0x0ff37313,  -- 208  andi t1, t1, 255
  0x00638333,  -- 20c  add t1, t2, t1
  0x01085813,  -- 210  srli a6, a6, 16
  0x0ff87813,  -- 214  andi a6, a6, 255
  0x01088833,  -- 218  add a6, a7, a6
  0x0042d893,  -- 21c  srli a7, t0, 4
  0x00435293,  -- 220  srli t0, t1, 4
  0x00485813,  -- 224  srli a6, a6, 4
  0x00829293,  -- 228  slli t0, t0, 8
  0x0058e8b3,  -- 22c  or a7, a7, t0
  0x01081813,  -- 230  slli a6, a6, 16
  0x0108e833,  -- 234  or a6, a7, a6
  0x0105b023,  -- 238  sd a6, 0(a1)
  0x00858593,  -- 23c  addi a1, a1, 8
  0x00178793,  -- 240  addi a5, a5, 1
  0x00500813,  -- 244  li a6, 5
  0xe107e6e3,  -- 248  bltu a5, a6, 0x54 <blur+0x44>
  0x0040006f,  -- 24c  j 0x250 <blur+0x240>
  0x02850513,  -- 250  addi a0, a0, 40
  0x00160613,  -- 254  addi a2, a2, 1
  0x00400693,  -- 258  li a3, 4
  0xdad66ee3,  -- 25c  bltu a2, a3, 0x18 <blur+0x8>
  0x0040006f,  -- 260  j 0x264 <blur+0x254>
  0x00008067,  -- 264  ret
  -- halt:
  0x0000006f   -- 268  j 0x268 <halt>
  ]

end CircuitHdl
