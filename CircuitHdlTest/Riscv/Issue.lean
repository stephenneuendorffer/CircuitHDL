-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.FifoHarness

/-!
The three-wide issue policy, checked directly, and the bent twins the core's controls are built
from.

`CircuitHdlTest/Riscv/Superscalar.lean` runs programs and says the core retires what the ISA
says it should. That is bounded by the programs, and the issue policy is where a case nobody
wrote a program for is the case that is wrong -- it has six forwarding sources per operand
against the scalar unit's two, a rule for dependencies within a group, and two structural
limits the scalar machine does not need. This file asks whether the unit computes the policy,
over families that are exhaustive in the patterns the unit can distinguish.

### Why the sweep is families rather than one product

`CircuitHdlTest/Riscv/Hazard.lean` sweeps the scalar unit's whole input space as a product,
4096 cases, and says why that is exhaustive: the unit compares register *numbers* for equality
and does nothing else with them, so what matters is the pattern of coincidences. The same
argument applies here and the same product does not: six producers rather than two put
`4 ^ 4 * 2 ^ 4` up at `4 ^ 7 * 2 ^ 12`, and the issue decision adds six more dimensions on top.

So the sweeps are decomposed the way that file already decomposes its comparand interlock --
"one producer at a time plus the all-live case" -- and each decomposition rests on a structural
reading of the policy rather than on a product:

| family | what it is complete over | why that is enough |
|---|---|---|
| `fwdPatterns` | all 64 subsets of the six sources that **hit** | the select depends on the sources only through which of them hit, so 64 patterns cover every answer the priority chain can give |
| `fwdLive` | each source alone, over every `valid`/`we`/`x0` setting | what makes a source hit is a conjunction of three independent terms, and one source at a time covers each |
| `fwdCross` | each source against each of six distinct reader fields | catches a chain wired to the wrong slot's source, which the first two families cannot see because they drive every slot alike |
| `issueStruct` | `isMem`, `isBr` and `isCas` over all 512 combinations | three bits a slot, no register numbers involved |
| `issueRaw` | every coincidence pattern between two writers and two readers | 576 cases over a three-value world with `x0` in it |
| `issueLoadUse` | each EX slot alone against each ID slot | the interlock is a disjunction over EX slots, so one at a time covers it |
| `issueCas` | each in-flight producer alone, plus the all-live case | `CircuitHdlTest/Riscv/Hazard.lean`'s own argument for the same term |
| `issueWindow` | every window mask against both settings of `mem_busy` | eight by two |

Each of those is an argument, and an argument is wrong if someone makes the terms interact. The
mutation report at the end of this file is what says the families bite: every setting of
`IssueBug` is caught, and the counts say by how much.
-/

namespace CircuitHdl

open Lean

/-! ### Driving the unit

A combinational unit with no state is settled once from its power-up state. Every port of this
one is an array of three, so a case is a record of lists and one settle answers every output at
once -- which matters more here than in the scalar file, where a settle per output read was
affordable because the unit was a fifth of the size. -/

/-- Every input of the issue unit, each per-slot field a list of three. -/
structure IsIn where
  valid : List Nat := [0, 0, 0]
  rs1 : List Nat := [0, 0, 0]
  rs2 : List Nat := [0, 0, 0]
  rd : List Nat := [0, 0, 0]
  we : List Nat := [0, 0, 0]
  isMem : List Nat := [0, 0, 0]
  isBr : List Nat := [0, 0, 0]
  isCas : List Nat := [0, 0, 0]
  dRs1 : List Nat := [0, 0, 0]
  dRs2 : List Nat := [0, 0, 0]
  dRd : List Nat := [0, 0, 0]
  dValid : List Nat := [0, 0, 0]
  dWe : List Nat := [0, 0, 0]
  dLoad : List Nat := [0, 0, 0]
  eRd : List Nat := [0, 0, 0]
  eWe : List Nat := [0, 0, 0]
  eValid : List Nat := [0, 0, 0]
  mRd : List Nat := [0, 0, 0]
  mWe : List Nat := [0, 0, 0]
  mValid : List Nat := [0, 0, 0]
  busy : Nat := 0
  taken : Nat := 0

/-- Every output, read off one settle. -/
structure IsOut where
  nIssue : Nat
  fwdA : List Nat
  fwdB : List Nat
  bypA : List Nat
  bypB : List Nat
  flushIF : Nat
  flushID : Nat
  deriving DecidableEq, Repr

private def arr (w : Nat) (xs : List Nat) : Cell := .mem (xs.map (Value.ofNat w))

/-- Settle `s` on one input vector and read every output. The simulator is built by the caller
and reused across a whole family: a `Sim` carries its own compiled form, and rebuilding it per
case would cost more than the settles do. -/
def issOut (s : Sim) (i : IsIn) : Option IsOut :=
  let q := s.query (s.settle s.init
    [ (`id_valid, arr 1 i.valid), (`id_rs1, arr 5 i.rs1), (`id_rs2, arr 5 i.rs2),
      (`id_rd, arr 5 i.rd), (`id_we, arr 1 i.we),
      (`id_isMem, arr 1 i.isMem), (`id_isBr, arr 1 i.isBr), (`id_isCas, arr 1 i.isCas),
      (`de_rs1, arr 5 i.dRs1), (`de_rs2, arr 5 i.dRs2), (`de_rd, arr 5 i.dRd),
      (`de_valid, arr 1 i.dValid), (`de_we, arr 1 i.dWe), (`de_isLoad, arr 1 i.dLoad),
      (`em_rd, arr 5 i.eRd), (`em_we, arr 1 i.eWe), (`em_valid, arr 1 i.eValid),
      (`mw_rd, arr 5 i.mRd), (`mw_we, arr 1 i.mWe), (`mw_valid, arr 1 i.mValid),
      (`mem_busy, .sig (Value.ofNat 1 i.busy)),
      (`ex_taken, .sig (Value.ofNat 1 i.taken)) ])
  do return {
    nIssue := ← q.valueOf? `nIssue,
    fwdA := ← q.memOf? `fwdA, fwdB := ← q.memOf? `fwdB,
    bypA := ← q.memOf? `bypA, bypB := ← q.memOf? `bypB,
    flushIF := ← q.valueOf? `flushIF, flushID := ← q.valueOf? `flushID }

/-! ### The policy, written out independently of the unit

Written from the prose in `CircuitHdl/Examples/Riscv/Issue.lean` rather than from its
statements: a specification derived from the design agrees with it by construction. -/

/-- A stage holds a usable value when it is live and writing a register other than `x0`. -/
private def live (valid we rd : Nat) : Bool := valid == 1 && we == 1 && rd != 0

/-- The sources that hit `rs`, oldest first: MEM/WB slots 0 1 2 then EX/MEM slots 0 1 2,
numbered 4 5 6 and 1 2 3. The newest wins, so the answer is the last of them. -/
private def hitsOf (i : IsIn) (rs : Nat) : List Nat :=
  ((List.range 3).filterMap fun j =>
      if live (i.mValid.getD j 0) (i.mWe.getD j 0) (i.mRd.getD j 0) && i.mRd.getD j 0 == rs
      then some (4 + j) else none)
  ++ ((List.range 3).filterMap fun j =>
      if live (i.eValid.getD j 0) (i.eWe.getD j 0) (i.eRd.getD j 0) && i.eRd.getD j 0 == rs
      then some (1 + j) else none)

private def wantFwd (i : IsIn) (rs : Nat) : Nat := (hitsOf i rs).getLast?.getD 0

/-- The ID bypass sees the three retiring writes only, numbered 1 2 3. -/
private def wantByp (i : IsIn) (rs : Nat) : Nat :=
  ((List.range 3).filterMap fun j =>
      if live (i.mValid.getD j 0) (i.mWe.getD j 0) (i.mRd.getD j 0) && i.mRd.getD j 0 == rs
      then some (1 + j) else none).getLast?.getD 0

/-- Whether slot `k` may start, by the eight rules the design's header lists. -/
private def wantOk (i : IsIn) (k : Nat) : Bool :=
  let rd := fun j => i.rd.getD j 0
  let rs1 := fun j => i.rs1.getD j 0
  let rs2 := fun j => i.rs2.getD j 0
  let idWr := fun j => i.we.getD j 0 == 1 && rd j != 0
  let raw := (List.range k).any fun j => idWr j && (rd j == rs1 k || rd j == rs2 k)
  let memHit := i.isMem.getD k 0 == 1 && (List.range k).any fun j => i.isMem.getD j 0 == 1
  let brHit := (List.range k).any fun j => i.isBr.getD j 0 == 1
  let casSlot := k != 0 && i.isCas.getD k 0 == 1
  let loadUse := (List.range 3).any fun j =>
    i.dValid.getD j 0 == 1 && i.dLoad.getD j 0 == 1 && i.dRd.getD j 0 != 0
      && (i.dRd.getD j 0 == rs1 k || i.dRd.getD j 0 == rs2 k)
  let casWait := i.isCas.getD k 0 == 1 && rd k != 0 && (List.range 3).any fun j =>
    (live (i.dValid.getD j 0) (i.dWe.getD j 0) (i.dRd.getD j 0) && i.dRd.getD j 0 == rd k)
    || (live (i.eValid.getD j 0) (i.eWe.getD j 0) (i.eRd.getD j 0) && i.eRd.getD j 0 == rd k)
    || (live (i.mValid.getD j 0) (i.mWe.getD j 0) (i.mRd.getD j 0) && i.mRd.getD j 0 == rd k)
  i.valid.getD k 0 == 1 && i.busy == 0
    && !(raw || memHit || brHit || casSlot || loadUse || casWait)

/-- The leading run of issuable slots. -/
private def wantIssue (i : IsIn) : Nat :=
  if !wantOk i 0 then 0 else if !wantOk i 1 then 1 else if !wantOk i 2 then 2 else 3

private def wantOut (i : IsIn) : IsOut :=
  { nIssue := wantIssue i
    fwdA := (List.range 3).map fun k => wantFwd i (i.dRs1.getD k 0)
    fwdB := (List.range 3).map fun k => wantFwd i (i.dRs2.getD k 0)
    bypA := (List.range 3).map fun k => wantByp i (i.rs1.getD k 0)
    bypB := (List.range 3).map fun k => wantByp i (i.rs2.getD k 0)
    flushIF := i.taken, flushID := i.taken }

/-! ### The families -/

private def bits : List Nat := [0, 1]

/-- Every subset of `[0, n)` as a list of `n` bits. -/
private def masks : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (masks n).flatMap fun rest => bits.map (· :: rest)

/-- A producer triple `(valid, we, rd)` placed in EX/MEM or MEM/WB. -/
private def withEm (i : IsIn) (j : Nat) (v w rd : Nat) : IsIn :=
  { i with eValid := i.eValid.set j v, eWe := i.eWe.set j w, eRd := i.eRd.set j rd }
private def withMw (i : IsIn) (j : Nat) (v w rd : Nat) : IsIn :=
  { i with mValid := i.mValid.set j v, mWe := i.mWe.set j w, mRd := i.mRd.set j rd }

/-- Source `j` of six: 0 1 2 are MEM/WB and 3 4 5 are EX/MEM. -/
private def withSrc (i : IsIn) (j : Nat) (v w rd : Nat) : IsIn :=
  if j < 3 then withMw i j v w rd else withEm i (j - 3) v w rd

/-- All 64 patterns of which sources hit, with every reader naming register 1 and every miss a
live producer of register 2. The select depends on the sources only through this pattern, so
these 64 cover every answer the priority chain can give. -/
private def fwdPatterns : List IsIn :=
  (masks 6).map fun m =>
    (List.range 6).foldl
      (fun i j => withSrc i j 1 1 (if m.getD j 0 == 1 then 1 else 2))
      { valid := [1, 1, 1], dRs1 := [1, 1, 1], dRs2 := [1, 1, 1] }

/-- Each source alone, over every setting of its two control bits and both an `x0` and a real
destination -- the three independent terms that make a source live. -/
private def fwdLive : List IsIn :=
  (List.range 6).flatMap fun j => bits.flatMap fun v => bits.flatMap fun w => bits.map fun z =>
    withSrc { valid := [1, 1, 1], dRs1 := [1, 1, 1], dRs2 := [1, 1, 1] } j v w (if z == 0 then 0 else 1)

/-- Each source against each of six distinct reader fields, every other source naming a
register nobody reads. A chain wired to the wrong slot's source answers these wrongly and
`fwdPatterns` cannot see it, because there every slot reads the same register. -/
private def fwdCross : List IsIn :=
  (List.range 6).flatMap fun j => (List.range 6).map fun r =>
    let base : IsIn := { valid := [1, 1, 1], dRs1 := [1, 2, 3], dRs2 := [4, 5, 6] }
    let allIdle := (List.range 6).foldl (fun i t => withSrc i t 1 1 7) base
    withSrc allIdle j 1 1 (r + 1)

/-- The bypass sees three producers, so its pattern family is eight rather than sixty-four. -/
private def bypPatterns : List IsIn :=
  (masks 3).map fun m =>
    (List.range 3).foldl
      (fun i j => withMw i j 1 1 (if m.getD j 0 == 1 then 1 else 2))
      { valid := [1, 1, 1], rs1 := [1, 1, 1], rs2 := [1, 1, 1] }

private def bypLive : List IsIn :=
  (List.range 3).flatMap fun j => bits.flatMap fun v => bits.flatMap fun w => bits.map fun z =>
    withMw { valid := [1, 1, 1], rs1 := [1, 1, 1], rs2 := [1, 1, 1] } j v w (if z == 0 then 0 else 1)

private def bypCross : List IsIn :=
  (List.range 3).flatMap fun j => (List.range 6).map fun r =>
    let base : IsIn := { valid := [1, 1, 1], rs1 := [1, 2, 3], rs2 := [4, 5, 6] }
    let allIdle := (List.range 3).foldl (fun i t => withMw i t 1 1 7) base
    withMw allIdle j 1 1 (r + 1)

/-- Every window mask against both settings of `mem_busy`: the two reasons a slot is not there
to issue at all. -/
private def issueWindow : List IsIn :=
  (masks 3).flatMap fun v => bits.map fun b => ({ valid := v, busy := b } : IsIn)

/-- The three structural limits over all 512 combinations. No register number is involved in
any of them, so this family is a product and is complete. -/
private def issueStruct : List IsIn :=
  (masks 3).flatMap fun m => (masks 3).flatMap fun b => (masks 3).map fun c =>
    ({ valid := [1, 1, 1], isMem := m, isBr := b, isCas := c } : IsIn)

/-- Every coincidence pattern between the group's two possible writers and its two readers.
Slot 0 writes register 0 or 1 and slot 1 register 0 or 2, so a reader naming 1, 2 or 3 picks out
each writer, both, or neither; the write-enable bits cover the other way a writer goes quiet. -/
private def issueRaw : List IsIn :=
  bits.flatMap fun w0 => bits.flatMap fun w1 =>
  [0, 1].flatMap fun r0 => [0, 2].flatMap fun r1 =>
  [1, 3].flatMap fun a1 => [1, 3].flatMap fun b1 =>
  [1, 2, 3].flatMap fun a2 => [1, 2, 3].map fun b2 =>
    ({ valid := [1, 1, 1], we := [w0, w1, 0], rd := [r0, r1, 0],
       rs1 := [0, a1, a2], rs2 := [0, b1, b2] } : IsIn)

/-- The load-use interlock, one EX slot at a time against every pattern of ID slots reading the
register it writes. The condition is a disjunction over EX slots, so one at a time covers each
term, and the mirrored half puts the read in `rs2` rather than `rs1`. -/
private def issueLoadUse : List IsIn :=
  (List.range 3).flatMap fun j => bits.flatMap fun v => bits.flatMap fun ld =>
  bits.flatMap fun z => (masks 3).flatMap fun rs => bits.map fun second =>
    let srcs := rs.map fun b => if b == 1 then 1 else 3
    { valid := [1, 1, 1],
      rs1 := if second == 0 then srcs else [0, 0, 0],
      rs2 := if second == 0 then [0, 0, 0] else srcs,
      dValid := ([0, 0, 0] : List Nat).set j v,
      dLoad := ([0, 0, 0] : List Nat).set j ld,
      dRd := ([0, 0, 0] : List Nat).set j (if z == 0 then 0 else 1) }

/-- The comparand interlock, one in-flight producer at a time over the nine there are, plus the
case with all nine live. `CircuitHdlTest/Riscv/Hazard.lean` makes the argument for the scalar
version of this term and it is the same argument: the condition is a disjunction of independent
terms, so sweeping the product would multiply the family by nine for nothing. -/
private def issueCas : List IsIn :=
  let one := (List.range 9).flatMap fun p => bits.flatMap fun c =>
    [0, 1, 2].flatMap fun r => bits.flatMap fun v => bits.flatMap fun w => [1, 2].map fun prd =>
      let base : IsIn := { valid := [1, 1, 1], isCas := [c, 0, 0], rd := [r, 0, 0] }
      let j := p % 3
      if p < 3 then
        { base with dValid := base.dValid.set j v, dWe := base.dWe.set j w,
                    dRd := base.dRd.set j prd }
      else if p < 6 then withEm base j v w prd
      else withMw base j v w prd
  let allLive := bits.flatMap fun c => [0, 1, 2].map fun r =>
    ({ valid := [1, 1, 1], isCas := [c, 0, 0], rd := [r, 0, 0],
       dValid := [1, 1, 1], dWe := [1, 1, 1], dRd := [1, 2, 3],
       eValid := [1, 1, 1], eWe := [1, 1, 1], eRd := [1, 2, 3],
       mValid := [1, 1, 1], mWe := [1, 1, 1], mRd := [1, 2, 3] } : IsIn)
  one ++ allLive

/-- A taken branch kills everything behind it and an untaken one kills nothing. -/
private def issueFlush : List IsIn :=
  bits.map fun t => ({ valid := [1, 1, 1], taken := t } : IsIn)

/-- Every family, with the name each is reported under. -/
private def families : List (String × List IsIn) :=
  [ ("fwd", fwdPatterns), ("fwdLive", fwdLive), ("fwdCross", fwdCross),
    ("byp", bypPatterns), ("bypLive", bypLive), ("bypCross", bypCross),
    ("window", issueWindow), ("struct", issueStruct), ("raw", issueRaw),
    ("loaduse", issueLoadUse), ("cas", issueCas), ("flush", issueFlush) ]

/-! ### The check -/

/-- How many cases of each family the unit answers as the policy says, and the first it does
not.

Driven through `Module.sim`, the specification. **`Module.fastSim` was tried here and buys
nothing measurable**: serially under `taskset -c 12` the file read 70.9 s and 74.3 s with
every survey on the interpreter, and 76.1 s with fifteen of the sixteen on the compiled path.
Two readings of one configuration differing by 3.4 s is what makes that "no gain" rather than
"slower". The compiled path's gain is per *tick* on a design with many declarations, and this
is a combinational unit settled once per case from its power-up state -- what dominates is
building a twenty-entry input vector and reading seven outputs back, which both engines pay
alike. `CircuitHdlTest/Riscv/Superscalar.lean`, whose controls run tens of ticks a case, is
3.7x on the same substitution.

`surveyAgrees` below is kept anyway, because comparing the two paths over 2126 cases of a
123-statement unit is worth having whether or not either is quicker. -/
private def survey (u : Module) : String :=
  let s : Sim := u
  let lines := families.map fun (name, cases) =>
    let bad := cases.filter fun i => issOut s i != some (wantOut i)
    match bad.head? with
    | none => s!"{name}: ok ({cases.length})"
    | some i =>
        s!"{name}: {bad.length} of {cases.length} wrong, first gave {repr (issOut s i)} " ++
        s!"want {repr (wantOut i)}"
  String.intercalate "\n" lines

/-- The specification and the compiled path answer every case of every family alike, which is
what licenses the rest of this file running on the latter. `CircuitHdlTest/Plan.lean` is the
only other thing in the package that compares them, and over far smaller designs: this is 2126
settles of a 123-statement unit, each comparing seven outputs. -/
private def surveyAgrees : String :=
  let a : Sim := riscvIssue
  let b : Sim := riscvIssue.fastSim
  let n := families.foldl (fun acc (_, cases) => acc + cases.length) 0
  let bad := families.foldl
    (fun acc (_, cases) => acc + cases.countP fun i => issOut a i != issOut b i) 0
  if bad == 0 then s!"sim = fastSim: ok ({n} cases)" else s!"sim = fastSim: {bad} of {n} differ"

/--
info: sim = fastSim: ok (2126 cases)
-/
#guard_msgs in
#eval IO.println surveyAgrees

/--
info: fwd: ok (64)
fwdLive: ok (48)
fwdCross: ok (36)
byp: ok (8)
bypLive: ok (24)
bypCross: ok (18)
window: ok (16)
struct: ok (512)
raw: ok (576)
loaduse: ok (384)
cas: ok (438)
flush: ok (2)
-/
#guard_msgs in
#eval IO.println (survey riscvIssue)

/-! ### The bent twin

`riscvIssueBent .ok` is proved equal to `riscvIssue` below -- at the *datapath*, since a
`Module` carries its declaration's name and the two differ in that field alone. A change to the
policy that is not mirrored here stops the theorem closing rather than quietly leaving the
controls testing the previous design.

Each mutation is one site, which is what `blurBent` buys and what transcribing a core would
not: the forwarding mutations gate a `live` signal or reorder a loop, and every issue-rule
mutation replaces one term of `ok` with a constant.
-/

/-- Which rule this unit has had broken. -/
inductive IssueBug where
  /-- Nothing; `riscvIssueBent .ok` is `riscvIssue`. -/
  | ok
  /-- No forwarding from EX/MEM, so a value is read from the register file or MEM/WB until its
  producer retires. -/
  | noFwdEX
  /-- No forwarding from MEM/WB into EX. -/
  | noFwdMEM
  /-- MEM/WB preferred over EX/MEM, so with producers in both the *older* value is forwarded.
  The scalar unit's `fwdPriority`, which needs two writers to one register in flight. -/
  | fwdStage
  /-- Within a stage the *oldest* slot wins rather than the youngest. A hazard the scalar unit
  cannot have: it needs two writers to one register in the same stage, which only a wide
  machine has. -/
  | fwdSlot
  /-- No bypass in ID, so a read on the tick a write retires sees the value from before. -/
  | noBypass
  /-- No check on a dependency within the group, so a slot reads a register an earlier slot of
  the same group is about to write and gets the value from before it. -/
  | noRaw
  /-- **The one-memory-operation limit dropped.** Two loads or stores issue in one group and
  reach a single data port in one cycle, so one of them is lost -- which is the write-to-read
  hazard `CircuitHdlTest/Riscv/MemoryOrder.lean` states and the scalar core satisfies
  structurally. -/
  | noMemLimit
  /-- A branch is no longer the last slot of its group, so instructions fetched after it issue
  beside it and execute whether or not it is taken. -/
  | brNotLast
  /-- An atomic may issue in any slot, where only slot 0 has the comparand read port. An atomic
  elsewhere compares against whatever slot 0's destination register happened to hold. -/
  | noCasSlot
  /-- No load-use interlock, so a consumer of a load still in EX takes whatever the forwarding
  network offers rather than waiting. -/
  | noLoadUse
  /-- No interlock on a compare-and-swap's comparand. -/
  | noCasWait
  /-- `mem_busy` ignored, so the front end keeps issuing while the memory stage holds the rest
  of the pipeline -- and the groups it issues are dropped, because ID/EX is held too. -/
  | noMemBusy
  /-- The fetch window ignored, so slots holding no word issue as whatever the buffer last
  left there. -/
  | noWindow
  /-- One stage flushed after a taken branch rather than two. -/
  | flushOne
  deriving DecidableEq, Repr

private def noFwdEX? (b : IssueBug) : Bool := b == .noFwdEX
private def noFwdMEM? (b : IssueBug) : Bool := b == .noFwdMEM
private def fwdStage? (b : IssueBug) : Bool := b == .fwdStage
private def fwdSlot? (b : IssueBug) : Bool := b == .fwdSlot
private def noBypass? (b : IssueBug) : Bool := b == .noBypass
private def noRaw? (b : IssueBug) : Bool := b == .noRaw
private def noMemLimit? (b : IssueBug) : Bool := b == .noMemLimit
private def brNotLast? (b : IssueBug) : Bool := b == .brNotLast
private def noCasSlot? (b : IssueBug) : Bool := b == .noCasSlot
private def noLoadUse? (b : IssueBug) : Bool := b == .noLoadUse
private def noCasWait? (b : IssueBug) : Bool := b == .noCasWait
private def noMemBusy? (b : IssueBug) : Bool := b == .noMemBusy
private def noWindow? (b : IssueBug) : Bool := b == .noWindow
private def flushOne? (b : IssueBug) : Bool := b == .flushOne

/-- `riscvIssue`, with one thing optionally broken. Every `if` is elaboration-time -- a call in
condition position -- so exactly one arm is built and `.ok` carries no trace of the others. -/
module! riscvIssueBent #[(bug : IssueBug)]
    (id_valid[3] : 1, id_rs1[3] : 5, id_rs2[3] : 5, id_rd[3] : 5, id_we[3] : 1,
     id_isMem[3] : 1, id_isBr[3] : 1, id_isCas[3] : 1,
     de_rs1[3] : 5, de_rs2[3] : 5, de_rd[3] : 5, de_valid[3] : 1, de_we[3] : 1,
     de_isLoad[3] : 1,
     em_rd[3] : 5, em_we[3] : 1, em_valid[3] : 1,
     mw_rd[3] : 5, mw_we[3] : 1, mw_valid[3] : 1,
     mem_busy : 1, ex_taken : 1)
    -> (nIssue : 2, fwdA[3] : 3, fwdB[3] : 3, bypA[3] : 2, bypB[3] : 2,
        flushIF : 1, flushID : 1) {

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

  wire rawHit[3] : 1;
  assign rawHit[0] = 0;
  if noRaw?(bug) {
    assign rawHit[1] = 0;
    assign rawHit[2] = 0;
  } else {
    assign rawHit[1] = idWr[0] & ((id_rd[0] == id_rs1[1]) | (id_rd[0] == id_rs2[1]));
    assign rawHit[2] = (idWr[0] & ((id_rd[0] == id_rs1[2]) | (id_rd[0] == id_rs2[2])))
                     | (idWr[1] & ((id_rd[1] == id_rs1[2]) | (id_rd[1] == id_rs2[2])));
  }

  wire memBefore[3] : 1;
  wire memHit[3] : 1;
  assign memBefore[0] = 0;
  assign memBefore[1] = id_isMem[0];
  assign memBefore[2] = id_isMem[0] | id_isMem[1];
  for k < 3 {
    if noMemLimit?(bug) {
      assign memHit[k] = 0;
    } else {
      assign memHit[k] = id_isMem[k] & memBefore[k];
    }
  }

  wire brHit[3] : 1;
  assign brHit[0] = 0;
  if brNotLast?(bug) {
    assign brHit[1] = 0;
    assign brHit[2] = 0;
  } else {
    assign brHit[1] = id_isBr[0];
    assign brHit[2] = id_isBr[0] | id_isBr[1];
  }

  wire casSlot[3] : 1;
  assign casSlot[0] = 0;
  if noCasSlot?(bug) {
    assign casSlot[1] = 0;
    assign casSlot[2] = 0;
  } else {
    assign casSlot[1] = id_isCas[1];
    assign casSlot[2] = id_isCas[2];
  }

  wire luHit[3] : 1;
  always_comb {
    for k < 3 {
      luHit[k] = 0;
      if noLoadUse?(bug) {
      } else {
        for j < 3 {
          luHit[k] = luHit[k]
            | (de_valid[j] & de_isLoad[j] & (de_rd[j] != 0)
               & ((de_rd[j] == id_rs1[k]) | (de_rd[j] == id_rs2[k])));
        }
      }
    }
  }

  wire casWait[3] : 1;
  always_comb {
    for k < 3 {
      casWait[k] = 0;
      if noCasWait?(bug) {
      } else {
        for j < 3 {
          casWait[k] = casWait[k]
            | (id_isCas[k] & (id_rd[k] != 0)
               & ( (deLive[j] & (de_rd[j] == id_rd[k]))
                 | (emLive[j] & (em_rd[j] == id_rd[k]))
                 | (mwLive[j] & (mw_rd[j] == id_rd[k])) ));
        }
      }
    }
  }

  -- The window and the memory-stage hold are terms of `ok` itself, so each is a variant of
  -- the one statement rather than a wire of its own: an extra wire would leave
  -- `ssBent_ok_is_superscalar` false, the flattened parent carrying a signal the design has
  -- not got.
  wire ok[3] : 1;
  for k < 3 {
    if noWindow?(bug) {
      assign ok[k] = 1 & ~mem_busy
                   & ~(rawHit[k] | memHit[k] | brHit[k] | casSlot[k] | luHit[k] | casWait[k]);
    } else {
      if noMemBusy?(bug) {
        assign ok[k] = id_valid[k] & ~0
                     & ~(rawHit[k] | memHit[k] | brHit[k] | casSlot[k] | luHit[k] | casWait[k]);
      } else {
        assign ok[k] = id_valid[k] & ~mem_busy
                     & ~(rawHit[k] | memHit[k] | brHit[k] | casSlot[k] | luHit[k] | casWait[k]);
      }
    }
  }

  assign nIssue = ok[0] ? (ok[1] ? (ok[2] ? 3 : 2) : 1) : 0;

  -- Five spellings of the priority chain, because the four mutations of it are mutations of
  -- its *shape*. Gating a live signal would be one site rather than five and would also
  -- silence the comparand interlock, which reads the same wires.
  always_comb {
    if noFwdEX?(bug) {
      for k < 3 {
        fwdA[k] = 0;
        fwdB[k] = 0;
        for j < 3 {
          fwdA[k] = (mwLive[j] & (mw_rd[j] == de_rs1[k])) ? (4 + j) : fwdA[k];
          fwdB[k] = (mwLive[j] & (mw_rd[j] == de_rs2[k])) ? (4 + j) : fwdB[k];
        }
      }
    } else {
      if noFwdMEM?(bug) {
        for k < 3 {
          fwdA[k] = 0;
          fwdB[k] = 0;
          for j < 3 {
            fwdA[k] = (emLive[j] & (em_rd[j] == de_rs1[k])) ? (1 + j) : fwdA[k];
            fwdB[k] = (emLive[j] & (em_rd[j] == de_rs2[k])) ? (1 + j) : fwdB[k];
          }
        }
      } else {
        if fwdStage?(bug) {
          -- EX/MEM written first, so a MEM/WB match overwrites it and the older stage wins.
          for k < 3 {
            fwdA[k] = 0;
            fwdB[k] = 0;
            for j < 3 {
              fwdA[k] = (emLive[j] & (em_rd[j] == de_rs1[k])) ? (1 + j) : fwdA[k];
              fwdB[k] = (emLive[j] & (em_rd[j] == de_rs2[k])) ? (1 + j) : fwdB[k];
            }
            for j < 3 {
              fwdA[k] = (mwLive[j] & (mw_rd[j] == de_rs1[k])) ? (4 + j) : fwdA[k];
              fwdB[k] = (mwLive[j] & (mw_rd[j] == de_rs2[k])) ? (4 + j) : fwdB[k];
            }
          }
        } else {
          if fwdSlot?(bug) {
            -- Slots written youngest first within each stage, so the oldest wins.
            for k < 3 {
              fwdA[k] = 0;
              fwdB[k] = 0;
              for j < 3 {
                fwdA[k] = (mwLive[2 - j] & (mw_rd[2 - j] == de_rs1[k])) ? (6 - j) : fwdA[k];
                fwdB[k] = (mwLive[2 - j] & (mw_rd[2 - j] == de_rs2[k])) ? (6 - j) : fwdB[k];
              }
              for j < 3 {
                fwdA[k] = (emLive[2 - j] & (em_rd[2 - j] == de_rs1[k])) ? (3 - j) : fwdA[k];
                fwdB[k] = (emLive[2 - j] & (em_rd[2 - j] == de_rs2[k])) ? (3 - j) : fwdB[k];
              }
            }
          } else {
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
        }
      }
    }
  }

  always_comb {
    for k < 3 {
      bypA[k] = 0;
      bypB[k] = 0;
      if noBypass?(bug) {
      } else {
        for j < 3 {
          bypA[k] = (mwLive[j] & (mw_rd[j] == id_rs1[k])) ? (1 + j) : bypA[k];
          bypB[k] = (mwLive[j] & (mw_rd[j] == id_rs2[k])) ? (1 + j) : bypB[k];
        }
      }
    }
  }

  assign flushID = ex_taken;
  if flushOne?(bug) { assign flushIF = 0; } else { assign flushIF = ex_taken; }
}

/-- The unbent twin is the design, so every setting is a one-site change against it.

The equality is at the *datapath* for `pipeBent_ok_is_pipelined`'s reason: a `Module` carries
its declaration's name, and flattening prefixes a submodule's locals with the *instance* name
and never with the module's, so the name never reaches the parent. Checked rather than
assumed. -/
theorem ssBent_ok_is_superscalar :
    riscvSuperscalarWith (riscvIssueBent .ok) = riscvSuperscalar := by rfl

/-- Every mutation, named. Shared with `CircuitHdlTest/Riscv/Superscalar.lean`, which runs the
same list over the programs: the two reports are only comparable if they iterate one list. -/
def issueBugs : List (String × IssueBug) :=
  [ ("noFwdEX", .noFwdEX), ("noFwdMEM", .noFwdMEM), ("fwdStage", .fwdStage),
    ("fwdSlot", .fwdSlot), ("noBypass", .noBypass), ("noRaw", .noRaw),
    ("noMemLimit", .noMemLimit), ("brNotLast", .brNotLast), ("noCasSlot", .noCasSlot),
    ("noLoadUse", .noLoadUse), ("noCasWait", .noCasWait), ("noMemBusy", .noMemBusy),
    ("noWindow", .noWindow), ("flushOne", .flushOne) ]

/-- One line per mutation: which families see it and in how many cases, or `clean` for a
mutation the survey cannot distinguish from the design. -/
private def bentSurvey : String :=
  String.intercalate "\n" (issueBugs.map fun (name, b) =>
    let s : Sim := riscvIssueBent b
    let counts := families.filterMap fun (fname, cases) =>
      let n := cases.countP fun i => issOut s i != some (wantOut i)
      if n == 0 then none else some s!"{fname} {n}"
    if counts.isEmpty then s!"{name}: clean"
    else s!"{name}: {String.intercalate ", " counts}")

/-! Every setting is caught, and each by the family written for it -- which is what says the
families cover the policy rather than part of it. Four of the counts are worth reading:

- **`noFwdMEM` is caught in 7 of 64 patterns where `noFwdEX` is caught in 56.** The asymmetry
  is the priority rather than the sweep: an EX/MEM source overrides a MEM/WB one, so dropping
  MEM/WB is visible only in the 8 patterns with no EX/MEM hit, less the one with no hit at all.
  A forwarding path's *share* of the answers is not a measure of how much it matters.
- **`fwdSlot` is a hazard the scalar unit cannot have.** It needs two producers writing one
  register in the same stage, which happens only when two instructions issue together, and it
  is caught in 36 of 64. The scalar unit's `fwdPriority` is the same bug one dimension down.
- **`noMemLimit` is caught in 40 of 512 structural cases**, the fewest of the three rules
  swept there, because it needs two memory operations in one group *and* needs the second to
  be inside the leading run. It is nonetheless the mutation this whole design most needs to
  catch -- `CircuitHdlTest/Riscv/MemoryOrder.lean` is where the consequence shows -- and the
  count is a reminder that a rule can be load-bearing and rarely exercised at once.
- **`brNotLast` and `noCasSlot` are both caught in exactly 112**, which is arithmetic rather
  than a relationship: each is a bit in a slot that stops the leading run at the same places,
  and the family sweeps the two bit vectors alike.
-/

/--
info: noFwdEX: fwd 56, fwdLive 3, fwdCross 18
noFwdMEM: fwd 7, fwdLive 3, fwdCross 18
fwdStage: fwd 49
fwdSlot: fwd 36
noBypass: byp 7, bypLive 3, bypCross 18
noRaw: raw 191
noMemLimit: struct 40
brNotLast: struct 112
noCasSlot: struct 112
noLoadUse: loaduse 42
noCasWait: cas 20
noMemBusy: window 4
noWindow: window 7
flushOne: flush 1
-/
#guard_msgs in
#eval IO.println bentSurvey

end CircuitHdl
