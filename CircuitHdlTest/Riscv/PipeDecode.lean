-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.KernelRfl
import CircuitHdlTest.Riscv.PipeDiv

/-!
The five-stage core is proved to decode the instruction its program holds, and a fetched
division is proved to retire the fetched instruction's result, for every input stream, by the
kernel.

`CircuitHdlTest/Riscv/PipeDiv.lean` proves the core drives its divider correctly, and leaves
open which instruction is in ID/EX when a division starts. This module closes the second half.

**The environment is a synchronous instruction memory.** `iaddr` is the register `pc`, and the
word on `instr` during a tick is what the memory holds at the address presented on the tick
before. `Served imem a r is` says an input stream obeys the protocol for a fixed program
`imem`, with `a` the address presented before the stream starts. The protocol is the core's own
assumption, and `CircuitHdlTest/Riscv/Pipelined.lean`'s testbench drives the same one.

**The invariant is `Fetched`**, carrying the last address presented as a ghost:

- a word held in the IF/ID buffer is the program's word at `fd_pc`;
- an IF/ID slot not held was requested on the previous tick, so the word now on the port is
  the program's word at `fd_pc`;
- a valid ID/EX holds the decode of the program's word at `de_pc` -- its register numbers, its
  `funct3`, and the division flag exactly when the word is a division.

`fetched_step` preserves the invariant on every tick obeying the protocol, reset included, and
`fetched_init` establishes the invariant at power-up for any ghost address.

**The specification is the ISA's.** `divOp?` is the M extension's encoding table -- opcode
`0x33`, `funct7` 1, `funct3` 4 to 7 -- and `DivOp.eval` is veir's `div`, `divu`, `rem` and
`remu`. Neither is the design's spelling: the design tests `funct3[2]`, and `isDivBits_iff`
proves the design's spelling equal to the table.

`div_executes` composes the three results. Run the core from power-up under the protocol, and
let a tick move a division into EX. Then the word at `de_pc` is a division instruction, EX is
held at least sixty-five ticks, and EX/MEM latches the instruction's result on the operands EX
presented on the division's first tick.

What is **not** claimed: that the operands are the values of `rs1` and `rs2`. They are what
forwarding supplies, and `Decoded` gives the register numbers a forwarding invariant would start
from.

Each control was run, the field lemma adapted to the mutation so the invariant is what fails:

- `fd_pc` taking `pc` while IF/ID is held, `fd_instr` latching the port rather than the word ID
  decodes, and `de_pc` taking `pc` rather than `fd_pc` each falsify `fetched_step`.
- A memory answering the current address combinationally falsifies `idInstr_eq`.
- Decoding every M-extension word as a division falsifies `isDivBits_iff`.
- Swapping `div` and `divu` in `DivOp.eval` falsifies `spec_decoded`.
- **Leaving `fd_held` set across a flush is invisible**, and `fetched_step` proves the mutant
  correct: `fd_held` is read only under `fd_valid`, and `fd_valid` returns to 1 only on a tick
  that also clears `fd_held`. The flush's clear is redundant for decoding.
-/

open CircuitHdl

namespace PipeDecode
open PipeTick PipeDiv

/-! ### The specification side -/

inductive DivOp | div | divu | rem | remu
  deriving DecidableEq, Repr

/-- The four division instructions of the M extension, from the ISA manual's encoding table. -/
def divOp? (w : BitVec 32) : Option DivOp :=
  if w.extractLsb 6 0 = 0x33#7 ∧ w.extractLsb 31 25 = 1#7 then
    match (w.extractLsb 14 12).toNat with
    | 4 => some .div
    | 5 => some .divu
    | 6 => some .rem
    | 7 => some .remu
    | _ => none
  else none

/-- What each instruction computes from the values of `rs1` and `rs2`, by veir's model. -/
def DivOp.eval : DivOp → BitVec 64 → BitVec 64 → BitVec 64
  | .div, a, b => (Veir.Data.RISCV.div ⟨b⟩ ⟨a⟩).val
  | .divu, a, b => (Veir.Data.RISCV.divu ⟨b⟩ ⟨a⟩).val
  | .rem, a, b => (Veir.Data.RISCV.rem ⟨b⟩ ⟨a⟩).val
  | .remu, a, b => (Veir.Data.RISCV.remu ⟨b⟩ ⟨a⟩).val

/-- ID/EX holds the fields of the instruction word `w`: the three register numbers and `funct3`
at the ISA's bit positions, and the division flag exactly when `w` is a division. -/
structure Decoded (w : BitVec 32) (r : Regs) : Prop where
  rs1 : r.de_rs1 = w.extractLsb 19 15
  rs2 : r.de_rs2 = w.extractLsb 24 20
  rd : r.de_rd = w.extractLsb 11 7
  f3 : r.de_f3 = w.extractLsb 14 12
  isDiv : r.de_isDiv = 1#1 ↔ (divOp? w).isSome

/-- Under a synchronous instruction memory `imem`, with `a` the address presented on the
previous tick, the front of the pipeline holds what the program put there. -/
structure Fetched (imem : BitVec 64 → BitVec 32) (a : BitVec 64) (r : Regs) : Prop where
  held : r.fd_valid = 1#1 → r.fd_held = 1#1 → r.fd_instr = imem r.fd_pc
  arriving : r.fd_valid = 1#1 → r.fd_held = 0#1 → a = r.fd_pc
  decoded : r.de_valid = 1#1 → Decoded (imem r.de_pc) r

/-! ### The design side, field by field -/

/-- A one-bit condition that is a literal selects its arm by reduction. -/
theorem ite1 {α : Type} (a b : α) : (if (1#1 : BitVec 1) = 1#1 then a else b) = a := rfl
theorem ite0 {α : Type} (a b : α) : (if (0#1 : BitVec 1) = 1#1 then a else b) = b := rfl

theorem w_idInstr (i : Inputs) (r : Regs) :
    (comb i r).idInstr = if r.fd_held = 1#1 then r.fd_instr else i.instr := by kernel_rfl
theorem w_rs1 (i : Inputs) (r : Regs) : (comb i r).rs1 = (comb i r).idInstr.extractLsb 19 15 := by
  kernel_rfl
theorem w_rs2 (i : Inputs) (r : Regs) : (comb i r).rs2 = (comb i r).idInstr.extractLsb 24 20 := by
  kernel_rfl
theorem w_rd (i : Inputs) (r : Regs) : (comb i r).rd = (comb i r).idInstr.extractLsb 11 7 := by
  kernel_rfl
theorem w_f3 (i : Inputs) (r : Regs) : (comb i r).f3 = (comb i r).idInstr.extractLsb 14 12 := by
  kernel_rfl

/-- The design's spelling of "is a division": the M extension's opcode and `funct7`, and the
high bit of `funct3`. `w_isDiv` pins the spelling to the design and `isDivBits_iff` to `divOp?`. -/
def isDivBits (w : BitVec 32) : BitVec 1 :=
  (BitVec.ofBool (w.extractLsb 6 0 == 0x33#7) &&& BitVec.ofBool (w.extractLsb 31 25 == 1#7)) &&&
    (w.extractLsb 14 12).extractLsb 2 2

theorem w_isDiv (i : Inputs) (r : Regs) : (comb i r).isDiv = isDivBits (comb i r).idInstr := by
  kernel_rfl

theorem isDivBits_iff (w : BitVec 32) : isDivBits w = 1#1 ↔ (divOp? w).isSome := by
  unfold isDivBits divOp?
  generalize w.extractLsb 6 0 = o
  generalize w.extractLsb 31 25 = f7
  generalize w.extractLsb 14 12 = f3
  by_cases ho : o = 0x33#7
  · subst ho
    by_cases hf : f7 = 1#7
    · subst hf
      have hlt : f3.toNat < 8 := f3.isLt
      obtain ⟨n, hn, rfl⟩ : ∃ n, n < 8 ∧ f3 = BitVec.ofNat 3 n :=
        ⟨f3.toNat, hlt, BitVec.eq_of_toNat_eq (by simp <;> omega)⟩
      rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
      all_goals first | decide | omega
    · have : (f7 == 1#7) = false := by simpa using hf
      simp [this, hf]
  · have : (o == 0x33#7) = false := by simpa using ho
    simp [this, ho]

theorem nx_fd_valid (i : Inputs) (r : Regs) : (next i r).fd_valid =
    if i.rst = 1#1 then 0#1 else if (comb i r).flushIF = 1#1 then 0#1
    else if (comb i r).holdF = 1#1 then r.fd_valid else 1#1 := by kernel_rfl
theorem nx_fd_held (i : Inputs) (r : Regs) : (next i r).fd_held =
    if i.rst = 1#1 then 0#1 else if (comb i r).flushIF = 1#1 then 0#1
    else (comb i r).holdF := by kernel_rfl
theorem nx_fd_pc (i : Inputs) (r : Regs) : (next i r).fd_pc =
    if (i.rst ||| (comb i r).holdF) = 1#1 then r.fd_pc else r.pc := by kernel_rfl
theorem nx_fd_instr (i : Inputs) (r : Regs) : (next i r).fd_instr = (comb i r).idInstr := by
  kernel_rfl
theorem nx_de_valid' (i : Inputs) (r : Regs) : (next i r).de_valid =
    if i.rst = 1#1 then 0#1 else if (comb i r).holdD = 1#1 then r.de_valid
    else if ((comb i r).flushID ||| (comb i r).stall) = 1#1 then 0#1 else r.fd_valid := by
  kernel_rfl
theorem nx_de_pc (i : Inputs) (r : Regs) : (next i r).de_pc =
    if (comb i r).holdD = 1#1 then r.de_pc else r.fd_pc := by kernel_rfl
theorem nx_de_rs1 (i : Inputs) (r : Regs) : (next i r).de_rs1 =
    if (comb i r).holdD = 1#1 then r.de_rs1 else (comb i r).rs1 := by kernel_rfl
theorem nx_de_rs2 (i : Inputs) (r : Regs) : (next i r).de_rs2 =
    if (comb i r).holdD = 1#1 then r.de_rs2 else (comb i r).rs2 := by kernel_rfl
theorem nx_de_rd (i : Inputs) (r : Regs) : (next i r).de_rd =
    if (comb i r).holdD = 1#1 then r.de_rd else (comb i r).rd := by kernel_rfl
theorem nx_de_f3 (i : Inputs) (r : Regs) : (next i r).de_f3 =
    if (comb i r).holdD = 1#1 then r.de_f3 else (comb i r).f3 := by kernel_rfl
theorem nx_de_isDiv' (i : Inputs) (r : Regs) : (next i r).de_isDiv =
    if (comb i r).holdD = 1#1 then r.de_isDiv else (comb i r).isDiv := by kernel_rfl
/-- Whenever ID/EX is held, IF/ID is held too, so a held instruction cannot be overwritten from
behind. -/
theorem holdF_of_holdD (i : Inputs) (r : Regs) (h : (comb i r).holdD = 1#1) :
    (comb i r).holdF = 1#1 := by
  have e : (comb i r).holdF = ((comb i r).stall ||| (comb i r).memBusy) ||| (comb i r).exBusy := by
    kernel_rfl
  have e2 : (comb i r).holdD = (comb i r).memBusy ||| (comb i r).exBusy := by kernel_rfl
  rw [e]; rw [e2] at h
  generalize (comb i r).stall = s at *
  generalize (comb i r).memBusy = m at *
  generalize (comb i r).exBusy = x at *
  rcases bv1 s with rfl | rfl <;> rcases bv1 m with rfl | rfl <;> rcases bv1 x with rfl | rfl <;>
    simp_all <;> decide

/-- With IF/ID valid, the word ID decodes is the one the program holds at `fd_pc`. -/
theorem idInstr_eq (imem : BitVec 64 → BitVec 32) (a : BitVec 64) (i : Inputs) (r : Regs)
    (h : Fetched imem a r) (hi : i.instr = imem a) (hv : r.fd_valid = 1#1) :
    (comb i r).idInstr = imem r.fd_pc := by
  rw [w_idInstr]
  rcases bv1 r.fd_held with hh | hh
  · rw [hh, ite0, hi, h.arriving hv hh]
  · rw [hh, ite1, h.held hv hh]

/-- **The decode invariant is preserved by every tick that obeys the memory protocol.** -/
theorem fetched_step (imem : BitVec 64 → BitVec 32) (a : BitVec 64) (i : Inputs) (r : Regs)
    (h : Fetched imem a r) (hi : i.instr = imem a) : Fetched imem r.pc (next i r) := by
  have hFD := holdF_of_holdD i r
  constructor
  · intro hv hh
    rw [nx_fd_instr, nx_fd_pc]
    rw [nx_fd_valid] at hv; rw [nx_fd_held] at hh
    rcases bv1 i.rst with hr | hr <;> rcases bv1 (comb i r).flushIF with hf | hf <;>
      rcases bv1 (comb i r).holdF with hF | hF <;> simp [hr, hf, hF] at hv hh ⊢
    exact idInstr_eq imem a i r h hi hv
  · intro hv hh
    rw [nx_fd_pc]
    rw [nx_fd_valid] at hv; rw [nx_fd_held] at hh
    rcases bv1 i.rst with hr | hr <;> rcases bv1 (comb i r).flushIF with hf | hf <;>
      rcases bv1 (comb i r).holdF with hF | hF <;> simp [hr, hf, hF] at hv hh ⊢
  · intro hv
    rw [nx_de_valid'] at hv
    rw [nx_de_pc]
    rcases bv1 (comb i r).holdD with hd | hd
    · have hrv : r.fd_valid = 1#1 := by
        rcases bv1 i.rst with hr | hr <;>
          rcases bv1 ((comb i r).flushID ||| (comb i r).stall) with hs | hs <;>
          simp [hr, hd, hs] at hv <;> exact hv
      have hw := idInstr_eq imem a i r h hi hrv
      simp only [hd, ite0]
      exact ⟨by rw [nx_de_rs1, hd, ite0, w_rs1, hw],
        by rw [nx_de_rs2, hd, ite0, w_rs2, hw],
        by rw [nx_de_rd, hd, ite0, w_rd, hw],
        by rw [nx_de_f3, hd, ite0, w_f3, hw],
        by rw [nx_de_isDiv', hd, ite0, w_isDiv, hw]; exact isDivBits_iff _⟩
    · have hrv : r.de_valid = 1#1 := by
        rcases bv1 i.rst with hr | hr <;> simp [hr, hd] at hv <;> exact hv
      simp only [hd]
      have d := h.decoded hrv
      exact ⟨by rw [nx_de_rs1, hd, ite1]; exact d.rs1,
        by rw [nx_de_rs2, hd, ite1]; exact d.rs2,
        by rw [nx_de_rd, hd, ite1]; exact d.rd,
        by rw [nx_de_f3, hd, ite1]; exact d.f3,
        by rw [nx_de_isDiv', hd, ite1]; exact d.isDiv⟩

/-! ### Runs -/

theorem runC_append : ∀ (is js : List Inputs) (r : Regs), runC (is ++ js) r = runC js (runC is r)
  | [], _, _ => rfl
  | i :: is, js, r => runC_append is js (next i r)

/-- Every input of `is` carries the word `imem` holds at the address presented on the tick
before: a synchronous instruction memory holding a fixed program. `a` is the address presented
before the first. -/
def Served (imem : BitVec 64 → BitVec 32) : BitVec 64 → Regs → List Inputs → Prop
  | _, _, [] => True
  | a, r, i :: is => i.instr = imem a ∧ Served imem r.pc (next i r) is

/-- The address presented on the last tick of a run. -/
def lastAddr : BitVec 64 → Regs → List Inputs → BitVec 64
  | a, _, [] => a
  | _, r, i :: is => lastAddr r.pc (next i r) is

theorem fetched_run (imem : BitVec 64 → BitVec 32) :
    ∀ (is : List Inputs) (a : BitVec 64) (r : Regs), Fetched imem a r → Served imem a r is →
      Fetched imem (lastAddr a r is) (runC is r)
  | [], _, _, h, _ => h
  | i :: is, a, r, h, ⟨hi, hs⟩ =>
    fetched_run imem is r.pc (next i r) (fetched_step imem a i r h hi) hs

theorem fetched_init (imem : BitVec 64 → BitVec 32) (a : BitVec 64) : Fetched imem a regs0 :=
  ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

theorem served_append (imem : BitVec 64 → BitVec 32) :
    ∀ (is js : List Inputs) (a : BitVec 64) (r : Regs), Served imem a r (is ++ js) →
      Served imem a r is
  | [], _, _, _, _ => trivial
  | _ :: is, js, _, r, ⟨hi, hs⟩ => ⟨hi, served_append imem is js r.pc _ hs⟩

/-! ### The divider's operation is the instruction's -/

/-- The `funct3` of each division instruction, from the ISA manual. -/
def DivOp.funct3 : DivOp → BitVec 3
  | .div => 4#3 | .divu => 5#3 | .rem => 6#3 | .remu => 7#3

theorem funct3_of_divOp (w : BitVec 32) (op : DivOp) (h : divOp? w = some op) :
    w.extractLsb 14 12 = op.funct3 := by
  unfold divOp? at h
  generalize w.extractLsb 14 12 = f3 at h ⊢
  split at h
  · have hlt : f3.toNat < 8 := f3.isLt
    obtain ⟨n, hn, rfl⟩ : ∃ n, n < 8 ∧ f3 = BitVec.ofNat 3 n :=
      ⟨f3.toNat, hlt, BitVec.eq_of_toNat_eq (by simp <;> omega)⟩
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
    all_goals first | (cases op <;> simp_all [DivOp.funct3] <;> contradiction) | omega
  · cases h

theorem sgn_eq (i : Inputs) (r : Regs) : (divIn i r).sgn = ~~~(r.de_f3.extractLsb 0 0) := by
  kernel_rfl
theorem remSel_eq (i : Inputs) (r : Regs) : (divIn i r).remSel = r.de_f3.extractLsb 1 1 := by
  kernel_rfl

/-- With ID/EX holding a decoded division, the divider is asked for the instruction's operation. -/
theorem spec_decoded (w : BitVec 32) (op : DivOp) (i : Inputs) (r : Regs) (hd : Decoded w r)
    (hop : divOp? w = some op) :
    DivTick.spec (divIn i r) = op.eval (comb i r).exA (comb i r).exB := by
  have hf := hd.f3.trans (funct3_of_divOp w op hop)
  rw [DivTick.spec_eq_riscv, sgn_eq, remSel_eq, hf]
  cases op <;> rfl

/-- **A division fetched from the program retires the instruction's result.** Run the core from
power-up under a synchronous instruction memory holding `imem`; let the last tick move a
division into EX. Then the word at its `de_pc` is a division instruction, EX is held at least
sixty-five ticks, and EX/MEM latches the instruction's result on the operands EX presented on
the division's first tick. -/
theorem div_executes (imem : BitVec 64 → BitVec 32) (a0 : BitVec 64)
    (hist : List Inputs) (iin : Inputs) (hs : Served imem a0 regs0 (hist ++ [iin]))
    (hrin : iin.rst = 0#1) (henter : (comb iin (runC hist regs0)).holdD = 0#1)
    (r : Regs) (hrr : r = runC (hist ++ [iin]) regs0)
    (hv : r.de_valid = 1#1) (hx : r.de_isDiv = 1#1)
    (pre : List Inputs) (hne : pre ≠ []) (hr : ∀ i ∈ pre, i.rst = 0#1)
    (hheld : ∀ k (h : k < pre.length), (comb pre[k] (runC (pre.take k) r)).holdD = 1#1)
    (iadv : Inputs) (hadv : (comb iadv (runC pre r)).holdD = 0#1) :
    ∃ op, divOp? (imem r.de_pc) = some op ∧ 65 ≤ pre.length ∧
      (next iadv (runC pre r)).em_aluY =
        op.eval (comb (pre.head hne) r).exA (comb (pre.head hne) r).exB := by
  subst hrr
  have hrun : runC (hist ++ [iin]) regs0 = next iin (runC hist regs0) := by
    rw [runC_append]; rfl
  obtain ⟨hb, hd⟩ := idle_after_advance iin _ (owned_reachable hist) hrin henter
  rw [← hrun] at hb hd
  have dec := (fetched_run imem _ a0 regs0 (fetched_init imem a0) hs).decoded hv
  obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp (dec.isDiv.mp hx)
  obtain ⟨h65, hy⟩ := core_divides _ hb hd hv hx pre hne hr hheld iadv hadv
  exact ⟨op, hop, h65, hy.trans (spec_decoded _ op _ _ dec hop)⟩

/-- info: 'PipeDecode.div_executes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms div_executes

/-- info: 'PipeDecode.fetched_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fetched_step

end PipeDecode
