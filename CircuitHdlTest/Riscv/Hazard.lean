-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.FifoHarness

/-!
The hazard policy, checked directly, and the bent twins the pipeline's controls are built from.

`CircuitHdlTest/Riscv/Pipelined.lean` runs seven programs and says the five-stage core retires
what the ISA says it should. That is an end-to-end claim and it is bounded by the programs: a
forwarding case no program reaches is a case nothing has looked at. This file asks the other
question -- does the policy unit compute the policy -- and asks it **exhaustively**, over every
combination of source register, destination register and valid bit the unit can distinguish.

The division is `meshRouteUnit`'s. `CircuitHdlTest/Mesh/Switch.lean` checks that the switch
computes XY routing over all 256 position-destination pairs, separately from whether the mesh
delivers packets, and `AGENTS.md` records the asymmetry that justifies it: a YX switch in an XY
mesh delivers every packet and fails the policy check. A forwarding network has the same shape.
A core whose priority is backwards runs most programs correctly.

### What makes the check exhaustive rather than merely large

The unit compares register *numbers* for equality and does nothing else with them, so its
behaviour on `(de_rs1, em_rd, mw_rd) = (7, 7, 3)` is its behaviour on `(1, 1, 2)`: what matters
is the pattern of coincidences, not the values. Four distinct values therefore cover every
pattern the register fields can make, with zero among them because `x0` is the one value
treated differently. Running all of `{0,1,2,3}` for each register field against both settings
of each control bit gives 4^4 * 2^4 = 4096 forwarding cases -- two sources and two producers,
four bits -- and 4^3 * 2^2 = 256 each for the bypass and the interlock, both of which see one
producer.

That argument is the reason the check is cheap, and it is an argument rather than a proof: it
rests on the unit comparing register numbers only for equality, which is true of the source
and would stop being true if anyone gave a register number a meaning. A `#guard` on a design
that had done so would still pass.
-/

namespace CircuitHdl

open Lean

/-! ### Driving the unit

A combinational unit with no state is settled once from its power-up state, as
`CircuitHdlTest/Mesh/Switch.lean` drives `meshRouteUnit`. -/

/-- Every input of the hazard unit, so a case reads as one line. -/
private structure HzIn where
  id_rs1 : Nat := 0
  id_rs2 : Nat := 0
  id_rd : Nat := 0
  id_isCas : Nat := 0
  de_rs1 : Nat := 0
  de_rs2 : Nat := 0
  de_rd : Nat := 0
  de_valid : Nat := 0
  de_we : Nat := 0
  de_isLoad : Nat := 0
  em_rd : Nat := 0
  em_we : Nat := 0
  em_valid : Nat := 0
  mw_rd : Nat := 0
  mw_we : Nat := 0
  mw_valid : Nat := 0
  ex_taken : Nat := 0

/-- Settle `u` on one input vector and read one output. -/
private def hzOut (u : Module) (i : HzIn) (out : Name) : Option Nat :=
  let s := u.sim
  (s.query (s.settle s.init
    [ (`id_rs1, Value.ofNat 5 i.id_rs1), (`id_rs2, Value.ofNat 5 i.id_rs2),
      (`id_rd, Value.ofNat 5 i.id_rd), (`id_isCas, Value.ofNat 1 i.id_isCas),
      (`de_we, Value.ofNat 1 i.de_we),
      (`de_rs1, Value.ofNat 5 i.de_rs1), (`de_rs2, Value.ofNat 5 i.de_rs2),
      (`de_rd, Value.ofNat 5 i.de_rd), (`de_valid, Value.ofNat 1 i.de_valid),
      (`de_isLoad, Value.ofNat 1 i.de_isLoad),
      (`em_rd, Value.ofNat 5 i.em_rd), (`em_we, Value.ofNat 1 i.em_we),
      (`em_valid, Value.ofNat 1 i.em_valid),
      (`mw_rd, Value.ofNat 5 i.mw_rd), (`mw_we, Value.ofNat 1 i.mw_we),
      (`mw_valid, Value.ofNat 1 i.mw_valid),
      (`ex_taken, Value.ofNat 1 i.ex_taken) ])).valueOf? out

/-! ### The policy, written out independently of the unit

These three functions are the specification. They are written from the prose in
`CircuitHdl/Examples/Riscv/Hazard.lean` rather than from its statements, which is the whole
point: a specification derived from the design agrees with it by construction. -/

/-- A stage can be forwarded from when it holds a live instruction writing a register other than
`x0`. -/
private def live (valid we rd : Nat) : Bool := valid == 1 && we == 1 && rd != 0

/-- The operand select: the newest producer whose destination is the source being read, and 0
when neither matches. -/
private def wantFwd (rs : Nat) (emV emW emRd mwV mwW mwRd : Nat) : Nat :=
  if live emV emW emRd && emRd == rs then 1
  else if live mwV mwW mwRd && mwRd == rs then 2
  else 0

/-- The ID bypass: taken exactly when the retiring write names the register being read. -/
private def wantByp (rs : Nat) (mwV mwW mwRd : Nat) : Nat :=
  if live mwV mwW mwRd && mwRd == rs then 1 else 0

/-- The interlock: a live load in EX whose destination is a source the instruction in ID reads,
and which is not `x0`. -/
private def wantStall (deV deLd deRd rs1 rs2 : Nat) : Nat :=
  if deV == 1 && deLd == 1 && deRd != 0 && (deRd == rs1 || deRd == rs2) then 1 else 0

/-- The comparand interlock: a compare-and-swap waits while anything in flight writes the
register it will both read and write. -/
private def wantCasWait (isCas idRd deV deW deRd emV emW emRd mwV mwW mwRd : Nat) : Nat :=
  if isCas == 1 && idRd != 0
      && (live deV deW deRd && deRd == idRd
          || live emV emW emRd && emRd == idRd
          || live mwV mwW mwRd && mwRd == idRd) then 1 else 0

/-! ### The exhaustive check

The comparand interlock is swept **one producer at a time** rather than over all three at once.
Its condition is a disjunction of three independent terms, so each term with the others idle
covers the term, and one case with all three live covers the disjunction; sweeping the product
would be 4^4 * 2^6 cases for a condition with that structure, and would triple this module for
nothing. That is an argument rather than a product, and it is the kind of argument that is
wrong if someone later makes the terms interact. -/

private def vals : List Nat := [0, 1, 2, 3]
private def bits : List Nat := [0, 1]

/-- Every forwarding case: both source registers, both producer destinations, and every setting
of the four valid and write-enable bits. -/
private def fwdCases : List (HzIn × Nat × Nat) :=
  vals.flatMap fun rs1 => vals.flatMap fun rs2 => vals.flatMap fun emRd =>
  vals.flatMap fun mwRd => bits.flatMap fun emV => bits.flatMap fun emW =>
  bits.flatMap fun mwV => bits.map fun mwW =>
    ({ de_rs1 := rs1, de_rs2 := rs2,
       em_rd := emRd, em_we := emW, em_valid := emV,
       mw_rd := mwRd, mw_we := mwW, mw_valid := mwV },
     wantFwd rs1 emV emW emRd mwV mwW mwRd,
     wantFwd rs2 emV emW emRd mwV mwW mwRd)

/-- The comparand interlock, one producer at a time plus the all-live case. -/
private def casCases : List (HzIn × Nat) :=
  let one := fun (which : Nat) =>
    vals.flatMap fun idRd => vals.flatMap fun rd => bits.flatMap fun v => bits.flatMap fun w =>
    bits.map fun isCas =>
      let i : HzIn :=
        if which == 0 then
          { id_rd := idRd, id_isCas := isCas, de_rd := rd, de_valid := v, de_we := w }
        else if which == 1 then
          { id_rd := idRd, id_isCas := isCas, em_rd := rd, em_we := w, em_valid := v }
        else
          { id_rd := idRd, id_isCas := isCas, mw_rd := rd, mw_we := w, mw_valid := v }
      (i, wantCasWait isCas idRd i.de_valid i.de_we i.de_rd
            i.em_valid i.em_we i.em_rd i.mw_valid i.mw_we i.mw_rd)
  let allLive := vals.flatMap fun idRd => bits.map fun isCas =>
    let i : HzIn :=
      { id_rd := idRd, id_isCas := isCas,
        de_rd := 1, de_valid := 1, de_we := 1,
        em_rd := 2, em_valid := 1, em_we := 1,
        mw_rd := 3, mw_valid := 1, mw_we := 1 }
    (i, wantCasWait isCas idRd 1 1 1 1 1 2 1 1 3)
  (one 0) ++ (one 1) ++ (one 2) ++ allLive

/-- Every bypass case, and every interlock case, over the same value set. -/
private def bypCases : List (HzIn × Nat × Nat) :=
  vals.flatMap fun rs1 => vals.flatMap fun rs2 => vals.flatMap fun mwRd =>
  bits.flatMap fun mwV => bits.map fun mwW =>
    ({ id_rs1 := rs1, id_rs2 := rs2, mw_rd := mwRd, mw_we := mwW, mw_valid := mwV },
     wantByp rs1 mwV mwW mwRd, wantByp rs2 mwV mwW mwRd)

private def stallCases : List (HzIn × Nat) :=
  vals.flatMap fun rs1 => vals.flatMap fun rs2 => vals.flatMap fun deRd =>
  bits.flatMap fun deV => bits.map fun deLd =>
    ({ id_rs1 := rs1, id_rs2 := rs2, de_rd := deRd, de_valid := deV, de_isLoad := deLd },
     wantStall deV deLd deRd rs1 rs2)

/-- How many of `cases` the unit answers as the policy says, and the first it does not. -/
private def survey (u : Module) : String :=
  let bad := fwdCases.filterMap (fun (i, a, b) =>
    if hzOut u i `fwdA == some a && hzOut u i `fwdB == some b then none
    else some s!"fwd de_rs1={i.de_rs1} em_rd={i.em_rd}/{i.em_valid}{i.em_we} mw_rd={i.mw_rd}/{i.mw_valid}{i.mw_we} gave {repr (hzOut u i `fwdA)} want {a}")
  let badB := bypCases.filterMap (fun (i, a, b) =>
    if hzOut u i `bypA == some a && hzOut u i `bypB == some b then none
    else some s!"byp id_rs1={i.id_rs1} mw_rd={i.mw_rd}/{i.mw_valid}{i.mw_we} gave {repr (hzOut u i `bypA)} want {a}")
  let badS := stallCases.filterMap (fun (i, a) =>
    if hzOut u i `stall == some a then none
    else some s!"stall id_rs1={i.id_rs1} de_rd={i.de_rd}/{i.de_valid} load={i.de_isLoad} gave {repr (hzOut u i `stall)} want {a}")
  let badC := casCases.filterMap (fun (i, a) =>
    if hzOut u i `stall == some a then none
    else some s!"cas id_rd={i.id_rd}/{i.id_isCas} gave {repr (hzOut u i `stall)} want {a}")
  let all := bad ++ badB ++ badS ++ badC
  match all.head? with
  | none => s!"policy: ok ({fwdCases.length} fwd, {bypCases.length} byp, {stallCases.length} stall, {casCases.length} cas)"
  | some d => s!"policy: {all.length} wrong, first: {d}"

/-- A taken branch kills both instructions behind it, and an untaken one kills neither. -/
private def flushCheck (u : Module) : String :=
  let t := ({ ex_taken := 1 } : HzIn)
  let f := ({ ex_taken := 0 } : HzIn)
  if hzOut u t `flushIF == some 1 && hzOut u t `flushID == some 1
      && hzOut u f `flushIF == some 0 && hzOut u f `flushID == some 0 then "flush: ok"
  else s!"flush: {repr (hzOut u t `flushIF)} {repr (hzOut u t `flushID)} " ++
       s!"{repr (hzOut u f `flushIF)} {repr (hzOut u f `flushID)}"

/--
info: policy: ok (4096 fwd, 256 byp, 256 stall, 392 cas)
flush: ok
-/
#guard_msgs in
#eval IO.println (survey riscvHazard ++ "\n" ++ flushCheck riscvHazard)

/-! ### The bent twin, and what each setting costs

`blurBent` transcribes `blur` once and carries eight mutations in it behind a parameter, so each
is a one-*site* change that cannot drift into testing a different design. The same treatment of
a five-stage core would transcribe two hundred and fifty lines; isolating the policy means only
this unit is copied, and `riscvPipelinedWith` is instantiated against whichever copy is wanted.

`riscvHazardBent .ok` is proved equal to `riscvHazard` below, which is what keeps the copy
honest -- a change to the policy that is not mirrored here stops the theorem closing rather than
quietly leaving the controls testing the previous design.
-/

/-- Which hazard this unit has had broken. -/
inductive PipeBug where
  /-- Nothing; `riscvHazardBent .ok` is `riscvHazard`. -/
  | ok
  /-- No forwarding from EX/MEM, so a value is read from the register file until its producer
  reaches WB. Wrong for a dependency on the immediately preceding instruction. -/
  | noFwdEX
  /-- No forwarding from MEM/WB into EX, leaving a distance-two dependency reading the file
  before the write has happened. -/
  | noFwdMEM
  /-- MEM/WB preferred over EX/MEM, so with two writers to one register in flight the *older*
  value is forwarded. Wrong only when both match. -/
  | fwdPriority
  /-- No bypass in ID, so a distance-three dependency reads the file on the tick the write
  lands and sees the value from before. -/
  | noBypass
  /-- No load-use interlock, so an instruction consuming a load's result one tick later takes
  whatever the forwarding network offers rather than waiting. -/
  | noLoadUse
  /-- One instruction flushed after a taken branch rather than two, so the instruction two
  behind the branch executes on the wrong path. -/
  | flushOne
  /-- No interlock on a compare-and-swap's comparand, so an atomic reads `rd` out of the
  register file while an instruction still in flight is about to write it. -/
  | noCasWait
  deriving DecidableEq, Repr

private def noFwdEX? (b : PipeBug) : Bool := b == .noFwdEX
private def noFwdMEM? (b : PipeBug) : Bool := b == .noFwdMEM
private def fwdPriority? (b : PipeBug) : Bool := b == .fwdPriority
private def noBypass? (b : PipeBug) : Bool := b == .noBypass
private def noLoadUse? (b : PipeBug) : Bool := b == .noLoadUse
private def flushOne? (b : PipeBug) : Bool := b == .flushOne
private def noCasWait? (b : PipeBug) : Bool := b == .noCasWait

/-- `riscvHazard`, with one thing optionally broken. Every `if` is elaboration-time -- a call in
condition position -- so exactly one arm is built and `.ok` carries no trace of the others. -/
module! riscvHazardBent #[(bug : PipeBug)]
    (id_rs1 : 5, id_rs2 : 5, id_rd : 5, id_isCas : 1,
     de_rs1 : 5, de_rs2 : 5, de_rd : 5, de_valid : 1, de_we : 1, de_isLoad : 1,
     em_rd : 5, em_we : 1, em_valid : 1,
     mw_rd : 5, mw_we : 1, mw_valid : 1,
     ex_taken : 1)
    -> (fwdA : 2, fwdB : 2, bypA : 1, bypB : 1, stall : 1, flushIF : 1, flushID : 1) {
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
  if noFwdEX?(bug) {
    assign emHitA = 0;
    assign emHitB = 0;
  } else {
    assign emHitA = emLive & (em_rd == de_rs1);
    assign emHitB = emLive & (em_rd == de_rs2);
  }
  if noFwdMEM?(bug) {
    assign mwHitA = 0;
    assign mwHitB = 0;
  } else {
    assign mwHitA = mwLive & (mw_rd == de_rs1);
    assign mwHitB = mwLive & (mw_rd == de_rs2);
  }

  if fwdPriority?(bug) {
    assign fwdA = mwHitA ? 2 : (emHitA ? 1 : 0);
    assign fwdB = mwHitB ? 2 : (emHitB ? 1 : 0);
  } else {
    assign fwdA = emHitA ? 1 : (mwHitA ? 2 : 0);
    assign fwdB = emHitB ? 1 : (mwHitB ? 2 : 0);
  }

  if noBypass?(bug) {
    assign bypA = 0;
    assign bypB = 0;
  } else {
    assign bypA = mwLive & (mw_rd == id_rs1);
    assign bypB = mwLive & (mw_rd == id_rs2);
  }

  wire useA : 1;
  wire useB : 1;
  assign useA = de_rd == id_rs1;
  assign useB = de_rd == id_rs2;
  wire loadUse : 1;
  if noLoadUse?(bug) {
    assign loadUse = 0;
  } else {
    assign loadUse = de_valid & de_isLoad & (de_rd != 0) & (useA | useB);
  }

  wire casWait : 1;
  assign casWait = id_isCas & (id_rd != 0)
                 & ( (deLive & (de_rd == id_rd))
                   | (emLive & (em_rd == id_rd))
                   | (mwLive & (mw_rd == id_rd)) );

  if noCasWait?(bug) {
    assign stall = loadUse;
  } else {
    assign stall = loadUse | casWait;
  }

  assign flushID = ex_taken;
  if flushOne?(bug) {
    assign flushIF = 0;
  } else {
    assign flushIF = ex_taken;
  }
}

/-- The unbent twin is the design, so every setting below is a one-site change against it.

The equality is at the *datapath* rather than between the two units, and that is deliberate: a
`Module` carries the declaration's own name, so `riscvHazardBent .ok` and `riscvHazard` differ in
that field and in no other -- the trap `blurBent_ok_is_blur` works around with `with name := ..`.
Instantiating both into `riscvPipelinedWith` discards the name, because flattening prefixes a
submodule's locals with the *instance* name and never with the module's. Checked rather than
assumed. -/
theorem pipeBent_ok_is_pipelined :
    riscvPipelinedWith (riscvHazardBent .ok) = riscvPipelined := by rfl

/-! ### Which settings the policy check sees

Every mutation run against the exhaustive survey. All six are caught, each in its own category,
which is what says the survey covers the policy rather than part of it. Two numbers are worth
reading off:

- **`fwdPriority` is wrong in 21 cases of 4096**, half a percent, where dropping a forwarding
  path entirely is wrong in 336 or 315. That ratio is the quantitative form of the claim that
  priority is the subtle bug: it needs two writers to one register in flight, which the other
  mutations do not.
- **`noCasWait` is caught in 12 cases of 392**, and only because the survey grew a dimension
  with the policy. Adding the comparand interlock without extending `casCases` left the
  mutation reading `clean` -- the survey had quietly stopped being exhaustive, which is the
  same drift the shared program list suffered. An exhaustive check is exhaustive over the
  inputs it sweeps and no others.
- **`flushOne` is caught by the flush check and by nothing else**, with every forwarding,
  bypass and interlock case still correct. I expected the survey to miss it altogether, on the
  grounds that a flush is about instructions behind a branch and the unit sees no instructions.
  It does not miss it, because the unit is asked for both flush outputs directly. Whether the
  *consequence* is caught -- an instruction executing on the wrong path -- is a question only
  the programs answer, and `CircuitHdlTest/Riscv/Pipelined.lean` answers it.
-/

/-- Every mutation, named. Shared with `CircuitHdlTest/Riscv/Pipelined.lean`, which runs the
same list over the programs: the two reports are only comparable if they iterate one list. -/
def bugs : List (String × PipeBug) :=
  [ ("noFwdEX", .noFwdEX), ("noFwdMEM", .noFwdMEM), ("fwdPriority", .fwdPriority),
    ("noBypass", .noBypass), ("noLoadUse", .noLoadUse), ("flushOne", .flushOne),
    ("noCasWait", .noCasWait) ]

/-- One line per mutation: how many of the 4608 cases it gets wrong, or `clean` for a mutation
the policy survey cannot distinguish from the design. -/
private def bentSurvey : String :=
  String.intercalate "\n" (bugs.map fun (name, b) =>
    let u := riscvHazardBent b
    let nf := fwdCases.countP (fun (i, a, c) =>
      !(hzOut u i `fwdA == some a && hzOut u i `fwdB == some c))
    let nb := bypCases.countP (fun (i, a, c) =>
      !(hzOut u i `bypA == some a && hzOut u i `bypB == some c))
    let ns := stallCases.countP (fun (i, a) => !(hzOut u i `stall == some a))
    let nc := casCases.countP (fun (i, a) => !(hzOut u i `stall == some a))
    let nfl := if flushCheck u == "flush: ok" then 0 else 1
    if nf + nb + ns + nc + nfl == 0 then s!"{name}: clean"
    else s!"{name}: {nf} fwd, {nb} byp, {ns} stall, {nc} cas, {nfl} flush")

/--
info: noFwdEX: 336 fwd, 0 byp, 0 stall, 0 cas, 0 flush
noFwdMEM: 315 fwd, 0 byp, 0 stall, 0 cas, 0 flush
fwdPriority: 21 fwd, 0 byp, 0 stall, 0 cas, 0 flush
noBypass: 0 fwd, 21 byp, 0 stall, 0 cas, 0 flush
noLoadUse: 0 fwd, 0 byp, 21 stall, 0 cas, 0 flush
flushOne: 0 fwd, 0 byp, 0 stall, 0 cas, 1 flush
noCasWait: 0 fwd, 0 byp, 0 stall, 12 cas, 0 flush
-/
#guard_msgs in
#eval IO.println bentSurvey

end CircuitHdl
