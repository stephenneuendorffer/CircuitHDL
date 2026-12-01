-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.FifoHarness
import CircuitHdlTest.Riscv.Model
import CircuitHdlTest.Riscv.Programs

/-!
How the three-issue core is driven, and against what: the retirement comparison, the programs
and their budgets, and nothing that runs them.

Nothing here is a check, and that is the whole reason the file exists. The results split
across `CircuitHdlTest.Riscv.Superscalar`, `CircuitHdlTest.Riscv.SuperscalarNetlist` and the
three-issue half of `CircuitHdlTest.Riscv.MemoryOrder` -- one checking
`CircuitHdl.Semantics`, one the lowered netlist under `Veir.Netlist`, one the memory ordering
over a family of hundreds -- and two modules build concurrently only if neither imports the
other. `CircuitHdlTest/Fifo/ShiftDesigns.lean` is the same arrangement for the same reason and
says more about it; as there, the cost is the package's one-test-module-per-source-module rule
and the directory is what keeps the group legible.

Nothing is `private` that another module needs. A `private` definition one module away does
not merely fail to resolve: `autoImplicit` turns the identifier into an implicit argument and
the error arrives as "expected type must not contain free variables".

### What is compared, and when

`CircuitHdlTest/Riscv/Pipelined.lean` compares the five-stage core's retirements one at a
time, which it can do because one instruction leaves WB per edge. Up to three leave together
here, so the comparison moves from a retirement to a **retiring group**, and the two halves of
it part company:

| | compared |
|---|---|
| the program counter | per instruction, in slot order, oldest first |
| the register file | per *group*, after all three writes have landed |

The second looks weaker than the scalar file's and **mostly is not**, which is worth an
argument rather than an apology. Three writes land on one edge and there is no instant between
them, so what the coarser comparison loses is any architectural state the ISA says exists
between two instructions of a group. There are three kinds of it and each is accounted for:

- the program counter, which is still compared per instruction, in slot order;
- memory, which cannot change twice in a group -- `riscvIssue` issues one memory operation per
  group, so at most one store retires per edge;
- the register file, where two slots writing the same register leave a *different final
  value* depending on which wins, so a file resolving them oldest-first would be caught by
  this comparison and not only by a finer one. `pFwdPriority`'s first two instructions both
  write `x1` and do issue together, which `riscvIssueBent .fwdSlot` is the evidence for: that
  mutation reverses the priority *within a stage* and falsifies `fwdpri` and nothing else, so
  two slots of one group writing one register is a case that program reaches.

What is genuinely invisible is a write that is dead anyway -- slot 0 writing a register slot 2
overwrites -- and that is invisible to the ISA too. So the honest statement is that the
comparison is as strong as the scalar file's *given* the one-memory-operation rule, and would
stop being so the moment that rule went.

### Three phases a tick

A compare-and-swap presents its conditional write in the second of its two MEM cycles, with
`dwrite` gated by `casHit` and `casHit` a comparison against `drdata`, so the port's write
enable depends combinationally on the word the port returned. A testbench must therefore drive
`drdata` and settle before it samples `dwrite`.

The five-stage core has the same path and got away with two phases for a while, because its
EX/MEM register carries an atomic's address for several ticks *before* the atomic is valid in
MEM -- a payload advances whether or not its valid bit does, and every atomic in the programs
of the time was preceded by a stall. The three-issue core selects the port from whichever slot
holds the memory operation, so when no slot does the address is whatever slot 2 computed and
the accident does not happen. Measured: with two phases, `cas` reports
`group ending 9 x5 90 against 123` -- a swap declining because `casHit` was computed against
the word at an unrelated address. `pCasSlot` then found the same hole in the five-stage
driver, which is why that one has three phases now too.
-/

namespace CircuitHdl

open Lean
open Veir.Data
open RiscvPrograms

/-! ### Running the design -/

/-- How many words the testbench's data memory holds, as in `CircuitHdlTest/Riscv.lean`. -/
private def dmemWords : Nat := 64

/-- One retiring group: the program counters leaving WB this edge, oldest first, and the
register file as it stands afterwards. -/
structure RetireGroup where
  pcs : List Nat
  regs : List Nat
  deriving DecidableEq, Repr

/-- The retiring groups of `n` ticks, each with the tick it happened on, and the memory the run
left behind.

`none` once the simulation has failed or a read has gone missing, which is distinguishable from
a mismatch. Ticks on which nothing retires contribute nothing, so the lengths of the groups sum
to the number of instructions the design believes it executed. -/
def groupTraceAt (s : Sim) (prog : List (BitVec 32)) (n : Nat) :
    Option (List (Nat × RetireGroup) × List Nat) :=
  go s.init (List.replicate dmemWords 0) 0 0 0 n
where
  go (σ : s.Rep) (mem : List (BitVec 64)) (prevI prevD tick : Nat) :
      Nat → Option (List (Nat × RetireGroup) × List Nat)
    | 0 => some ([], mem.map (·.toNat))
    | k + 1 => do
        -- Three words, at the address presented last tick and the two after it. At the first
        -- tick there is no previous address; the core has asked for nothing and discards
        -- whatever arrives.
        let word := fun (o : Nat) =>
          Value.ofNat 32 (RiscvModel.fetch prog (BitVec.ofNat 64 (prevI + o))).toNat
        let drive : State :=
          [ (`instr, Cell.mem [word 0, word 4, word 8]),
            (`drdata, Cell.sig (Value.ofNat 64 (mem.getD prevD 0).toNat)),
            (`rst, Cell.sig (Value.ofNat 1 0)) ]
        -- Settle with the answer *before* reading the port: `dwrite` depends on `drdata`
        -- through an atomic's `casHit`, so a tick is settle, read, step rather than read,
        -- step. The header says what sampling the other way round reports.
        let σs := s.settle σ drive
        guard (s.ok σs)
        let q := s.query σs
        let iaddr ← q.valueOf? `iaddr
        let daddr ← q.valueOf? `daddr
        let dwrite ← q.valueOf? `dwrite
        let dwdata ← q.valueOf? `dwdata
        let idx := RiscvModel.wordAt (BitVec.ofNat 64 daddr)
        -- The MEM/WB register is read **before** the edge, where it still holds the group
        -- about to retire, and the file **after**, since the write-back is what the edge does.
        let valids ← q.memOf? `mw_valid
        let pcs ← q.memOf? `mw_pc
        let σ' := s.stepClock `clk σs drive
        guard (s.ok σ')
        let mem' := if dwrite == 1 then mem.set idx (BitVec.ofNat 64 dwdata) else mem
        let retired := (List.range 3).filterMap fun j =>
          if valids.getD j 0 == 1 then some (pcs.getD j 0) else none
        let (rest, finalMem) ← go σ' mem' iaddr idx (tick + 1) k
        if retired.isEmpty then return (rest, finalMem)
        else
          let regs ← (s.query σ').memOf? `x
          return ((tick, { pcs := retired, regs := regs }) :: rest, finalMem)

/-- The model's state after `n` instructions. -/
private def modelAfter (prog : List (BitVec 32)) (n : Nat) : RiscvModel :=
  go RiscvModel.init n
where
  go (m : RiscvModel) : Nat → RiscvModel
    | 0 => m
    | k + 1 => go (m.step (RiscvModel.fetch prog m.pc)) k

/-- Walk the groups against the model: the program counter before every step, the register file
after every group. Stops at `instrs`, since a retirement past the end of the program is the
all-zero word executing as a no-op that both machines agree on. -/
private def diffGroups (prog : List (BitVec 32)) (instrs : Nat) :
    List RetireGroup → Option String :=
  go RiscvModel.init 0
where
  stepPcs (m : RiscvModel) (i : Nat) (instrs : Nat) :
      List Nat → Except String (RiscvModel × Nat)
    | [] => .ok (m, i)
    | p :: ps =>
        if i ≥ instrs then .ok (m, i)
        else if m.pc.toNat != p then .error s!"retire {i} pc {p} against {m.pc.toNat}"
        else stepPcs (m.step (RiscvModel.fetch prog m.pc)) (i + 1) instrs ps
  go (m : RiscvModel) (i : Nat) : List RetireGroup → Option String
    | [] => if i < instrs then some s!"only {i} retirements" else none
    | g :: rest =>
        match stepPcs m i instrs g.pcs with
        | .error e => some e
        | .ok (m', i') =>
            let want := m'.regs.map (·.toNat)
            if i' > i && g.regs != want then
              let bad := (List.range 32).filter fun k => g.regs.getD k 0 != want.getD k 0
              let k := bad.head?.getD 0
              some s!"group ending {i'} x{k} {g.regs.getD k 0} against {want.getD k 0}"
            else if i' ≥ instrs then none
            else go m' i' rest

/-- Run one program and say what happened, in a line naming itself. -/
def checkGroup (s : Sim) (name : String) (prog : List (BitVec 32)) (instrs ticks : Nat) :
    String :=
  match groupTraceAt s prog ticks with
  | none => s!"{name}: simulation failed"
  | some (gs, mem) =>
      match diffGroups prog instrs (gs.map Prod.snd) with
      | some d => s!"{name}: {d}"
      | none =>
          if mem != (modelAfter prog instrs).mem.map (·.toNat) then s!"{name}: memory differs"
          else s!"{name}: ok"

/-- Does this design retire exactly what the model says, over this program? The boolean form,
for callers running a *family* rather than a named handful. -/
def groupAgreesWithModel (s : Sim) (prog : List (BitVec 32)) (instrs ticks : Nat) : Bool :=
  checkGroup s "x" prog instrs ticks == "x: ok"

/-! ### Which programs this core runs

Derived from the shared list rather than transcribed, for the reason
`CircuitHdlTest/Riscv/Pipelined.lean` records: its own list and the shared one drifted apart
once and hid a real divergence between the two cores. A program here must have a budget or an
entry in `excluded`, and the guards below refuse anything that is neither. -/

/-- What each program costs the three-issue core: instructions that must retire, and a tick
budget carrying the last of them out of WB. -/
private def budgets : List (String × Nat × Nat) :=
  [ ("arith", 22, 24), ("loop", 19, 44), ("jump", 5, 24),
    ("mem", 10, 24), ("branch", 13, 30),
    ("loaduse", 8, 24), ("fwdpri", 6, 20),
    ("cas", 10, 32), ("casalias", 10, 32),
    ("mempair", 7, 24), ("casslot", 15, 32) ]

/-- Programs this core cannot run, and why. Empty, and kept rather than deleted: an empty
exclusion is the honest way to say that nothing is currently skipped. -/
private def excluded : List (String × String) :=
  []

/-- The programs this core runs, with the instruction count each must retire and the tick
budget that carries the last of them out of WB. -/
def runs : List (String × List (BitVec 32) × Nat × Nat) :=
  programs.filterMap fun (name, prog, _) =>
    (budgets.find? (fun b => b.1 == name)).map fun (_, i, t) => (name, prog, i, t)

#guard programs.all fun (name, _, _) =>
  budgets.any (fun b => b.1 == name) || excluded.any (fun e => e.1 == name)
#guard runs.length + excluded.length = programs.length

/-- The tick the `instrs`'th instruction retired on, read straight off the trace rather than
found by re-running shorter traces, which costs a run per candidate tick. -/
private def lastTick (instrs : Nat) : Nat → List (Nat × RetireGroup) → Nat
  | _, [] => 0
  | seen, (tk, g) :: rest =>
      if seen + g.pcs.length ≥ instrs then tk + 1 else lastTick instrs (seen + g.pcs.length) rest

/-- One line a program: whether it retired what the model says, and how long it took.

**One run serving both** rather than a correctness report and a timing report that each drive
every program. `AGENTS.md` records the measurement behind that idiom -- five `#guard`s over one
expensive design cost 30 s against 11 s for one `#eval` -- and here it is the difference
between eleven runs of a 366-statement design and twenty-two. -/
def reportOn (s : Sim) : String :=
  String.intercalate "\n" (runs.map fun (name, prog, instrs, ticks) =>
    match groupTraceAt s prog ticks with
    | none => s!"{name}: simulation failed"
    | some (gs, mem) =>
        let verdict :=
          match diffGroups prog instrs (gs.map Prod.snd) with
          | some d => d
          | none =>
              if mem != (modelAfter prog instrs).mem.map BitVec.toNat then "memory differs"
              else s!"ok, {instrs} instrs in {lastTick instrs 0 gs} ticks"
        s!"{name}: {verdict}")


end CircuitHdl
