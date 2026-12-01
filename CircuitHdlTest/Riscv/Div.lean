-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.FifoHarness
import Veir

/-!
The divider against `../veir`'s four division functions, at every corner and over a
pseudo-random sweep.

This is the sharp check on `CircuitHdl/Examples/Riscv/Div.lean` and
`CircuitHdlTest/Riscv/Pipelined.lean` is the blunt one. A division costs sixty-six ticks of a
hundred-statement datapath there and seven ticks' worth of work here, so the operand pairs can
be chosen for what they reach rather than for what a program can be made to compute.

**The specification was written in another repository**, which is the whole value of the
result. `Veir.Data.RISCV`'s `div`, `divu`, `rem` and `remu` come from `opencompl/riscv-lean`
and are documented as equivalent to the authoritative Sail model; `CircuitHdlTest/Riscv/Alu.lean`
already stands on them. `amocas.d` is the contrast -- veir carries no memory instructions, so
the atomic can only ever be compared against a model written beside it in this package.

### What the corners are for

Four inputs decide whether a divider is right, and no amount of ordinary traffic reaches them:

| | |
|---|---|
| `b = 0` | the quotient is all ones and the remainder is the dividend -- RISC-V traps on neither |
| `a = -2^63`, `b = -1` | the one signed quotient that is unrepresentable; it wraps rather than trapping |
| either operand negative | truncation is toward zero, and the remainder takes the *dividend*'s sign |
| `b` near `2^64 - 1` | the running remainder needs its sixty-fifth bit |

The last is the one a hand-written vector set forgets. It is the reason `rem` is 65 bits wide
in the design, and a 64-bit remainder is wrong only on divisors above `2^63`.

### What is not checked here

**The lowering**, which is checked where it is reached: `CircuitHdlTest/Riscv/Pipelined.lean`
runs the division programs under `Veir.Netlist` on the lowered *core*, with this divider inside
it. Running the unit under the netlist as well would re-check the same operations at the same
widths and pay for it twice.
-/

namespace CircuitHdl

open Lean

/-! ### Driving the unit

A division is a handshake, not a settle: `req` goes up and sixty-five ticks later `done` comes
back. The loop below runs to `done` with a ceiling, so a divider that never finishes answers
`none` and is told apart from one that finishes with the wrong value. -/

/-- Run one division to completion and read the result, or `none` if `done` never arrives.

The ceiling is deliberately well above the design's sixty-five: a mutation that *lengthens* the
count should be reported as a wrong answer rather than as a timeout, and a timeout at exactly
the right latency would hide it. -/
private def divOut (s : Sim) (sgn remSel : Nat) (a b : BitVec 64) :
    Option Nat := Id.run do
  let vec (rst req : Nat) : State :=
    [ (`rst, Value.ofNat 1 rst), (`req, Value.ofNat 1 req), (`take, Value.ofNat 1 0),
      (`sgn, Value.ofNat 1 sgn), (`remSel, Value.ofNat 1 remSel),
      (`a, Value.ofNat 64 a.toNat), (`b, Value.ofNat 64 b.toNat) ]
  let mut st := s.stepClock `clk s.init (vec 1 0)
  for _ in [0:200] do
    st := s.stepClock `clk st (vec 0 1)
    if !s.ok st then return none
    if (s.query st).valueOf? `done == some 1 then
      return (s.query st).valueOf? `y
  return none

/-- How many ticks a division takes from `req` to `done`, which is the number
`CircuitHdl/Examples/Riscv/PipeTiming.lean` has to agree with. -/
private def divLatency (s : Sim) : Option Nat := Id.run do
  let vec (rst req : Nat) : State :=
    [ (`rst, Value.ofNat 1 rst), (`req, Value.ofNat 1 req), (`take, Value.ofNat 1 0),
      (`sgn, Value.ofNat 1 0), (`remSel, Value.ofNat 1 0),
      (`a, Value.ofNat 64 100), (`b, Value.ofNat 64 7) ]
  let mut st := s.stepClock `clk s.init (vec 1 0)
  for k in [0:200] do
    st := s.stepClock `clk st (vec 0 1)
    if (s.query st).valueOf? `done == some 1 then return some (k + 1)
  return none

/-! ### The specification

One line per operation, delegating entirely. Writing out what RISC-V means by a signed
remainder here would be writing a second model, and a model written beside the thing it checks
is what this file exists to avoid. -/

open Veir.Data.RISCV in
/-- What `Veir.Data.RISCV` says the result is. `sgn` and `remSel` are the design's two control
bits, which between them name the four instructions. -/
private def divSpec (sgn remSel : Nat) (a b : BitVec 64) : Nat :=
  let r : Veir.Data.RISCV.Reg :=
    if sgn == 1 then (if remSel == 1 then rem ⟨b⟩ ⟨a⟩ else div ⟨b⟩ ⟨a⟩)
    else (if remSel == 1 then remu ⟨b⟩ ⟨a⟩ else divu ⟨b⟩ ⟨a⟩)
  r.val.toNat

/-! ### The operand pairs -/

private def minInt : BitVec 64 := (1#64) <<< 63

/-- The corners, each chosen for a reason the header gives. -/
private def corners : List (BitVec 64 × BitVec 64) :=
  [ (7, 2), (100, 7), (100, 10), (1, 1), (0, 5), (14, 7),
    (5, 0), (0, 0), (minInt, 0), (-7, 0),               -- a zero divisor
    (minInt, -1), (minInt, 1), (minInt, -2),            -- the unrepresentable quotient
    (-7, 2), (7, -2), (-7, -2), (-1, -1), (-1, 2),      -- every sign combination
    (-1, minInt), (-1, -2), (minInt, minInt),           -- divisors above 2^63: the 65th bit
    (-2, -1), (12345678901234, 98765) ]

/-- A deterministic sweep, so the check covers ordinary traffic as well as its edges. An LCG
rather than anything principled: what matters is that the pairs are fixed and that nobody chose
them. -/
private def randoms : List (BitVec 64 × BitVec 64) :=
  go 12345 30
where
  step (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  go (s : Nat) : Nat → List (BitVec 64 × BitVec 64)
    | 0 => []
    | k + 1 =>
        let s1 := step s
        let s2 := step s1
        -- The divisor is narrowed on half the draws, so quotients are large often enough to
        -- matter; two uniform 64-bit draws give a quotient of 0 almost every time.
        (BitVec.ofNat 64 s1, BitVec.ofNat 64 (if k % 2 == 0 then s2 % 4294967296 else s2))
          :: go s2 k

/-- Every pair against every operation. -/
private def sweep (s : Sim) (ps : List (BitVec 64 × BitVec 64)) : Nat :=
  ps.foldl (init := 0) fun acc (a, b) =>
    acc + ([(0,0), (0,1), (1,0), (1,1)] : List (Nat × Nat)).countP fun (sgn, rs) =>
      divOut s sgn rs a b != some (divSpec sgn rs a b)

/-! ### The design -/

#guard (Module.check riscvDiv).isOk
#guard riscvDiv.settleOrder.unresolved = []

-- Eleven registers and seventy-six operations, which is what a division costs in area. The
-- core's own pin in `CircuitHdlTest/Riscv/Pipelined.lean` is this plus `de_isDiv`.
#guard ((VeirBridge.of riscvDiv).map (fun b => (b.info.regs.size, b.info.ops.size)))
         = some (11, 76)

/-! ### The mutations

Five one-site changes behind an elaboration-time knob, in `blurBent`'s arrangement. The copy
below is the design transcribed once; `divBent_ok_is_div` is what stops it drifting into a
different divider. -/

/-- One deliberate defect, or none. -/
inductive DivBug where
  /-- Nothing; `riscvDivBent .ok` is `riscvDiv`. -/
  | ok
  /-- The remainder keeps the quotient's sign rule, which is to say none at all. -/
  | noRemSign
  /-- The zero divisor is left to the loop. The loop is right about almost all of it by
  accident -- see the design's header -- so what this catches is the signed quotient of a
  negative dividend alone, where the sign fixup negates the all-ones answer to 1. The
  narrowest control here, and deliberately kept: a case worth two of eighty-eight is still a
  case nothing else covers. -/
  | noZero
  /-- `t > dvsr` for `t >= dvsr`, so a step that divides exactly fails to subtract. -/
  | strictCmp
  /-- The quotient bit is inverted on the way in. -/
  | invBit
  /-- Sixty-three iterations instead of sixty-four. -/
  | shortCount
  deriving DecidableEq, Repr

private def noRemSign? (b : DivBug) : Bool := b == .noRemSign
private def noZero? (b : DivBug) : Bool := b == .noZero
private def strictCmp? (b : DivBug) : Bool := b == .strictCmp
private def invBit? (b : DivBug) : Bool := b == .invBit
private def shortCount? (b : DivBug) : Bool := b == .shortCount

/-- `riscvDiv`, with one thing optionally broken. Every `if` is elaboration-time -- a call in
condition position -- so one arm is built and the other does not exist. -/
module! riscvDivBent #[(bug : DivBug)]
    (clk : 1, rst : 1, req : 1, take : 1, sgn : 1, remSel : 1, a : 64, b : 64)
    -> (done : 1, y : 64) {
  reg num : 64;
  reg rem : 65;
  reg dvsr : 65;
  reg cnt : 7;
  reg busy : 1;
  reg doneR : 1;

  reg negQ : 1;
  reg negR : 1;
  reg byZero : 1;
  reg dvnd : 64;
  reg wantRem : 1;

  wire aNeg : 1;
  wire bNeg : 1;
  wire ua : 64;
  wire ub : 64;
  assign aNeg = sgn & a[63];
  assign bNeg = sgn & b[63];
  assign ua = aNeg ? (0 - a) : a;
  assign ub = bNeg ? (0 - b) : b;

  wire start : 1;
  assign start = req & ~busy & ~doneR;

  wire last : 1;
  assign last = busy & (cnt == 1);

  wire t : 65;
  wire ge : 1;
  wire qbit : 1;
  assign t = {rem[63:0], num[63]};
  if strictCmp?(bug) {
    assign ge = t > dvsr;
  } else {
    assign ge = t >= dvsr;
  }
  if invBit?(bug) {
    assign qbit = ~ge;
  } else {
    assign qbit = ge;
  }

  wire quo : 64;
  wire rmd : 64;
  assign quo = negQ ? (0 - num) : num;
  if noRemSign?(bug) {
    assign rmd = rem[63:0];
  } else {
    assign rmd = negR ? (0 - rem[63:0]) : rem[63:0];
  }

  assign done = doneR;
  if noZero?(bug) {
    assign y = wantRem ? rmd : quo;
  } else {
    assign y = wantRem ? (byZero ? dvnd : rmd)
                       : (byZero ? 0xFFFFFFFFFFFFFFFF : quo);
  }

  always @(posedge clk) {
    assign busy = rst ? 0 : (start ? 1 : (last ? 0 : busy));
    if shortCount?(bug) {
      assign cnt = rst ? 0 : (start ? 63 : (busy ? cnt - 1 : cnt));
    } else {
      assign cnt = rst ? 0 : (start ? 64 : (busy ? cnt - 1 : cnt));
    }
    assign doneR = rst ? 0 : (last ? 1 : ((take & doneR) ? 0 : doneR));

    assign num = start ? ua : (busy ? {num[62:0], qbit} : num);
    assign rem = start ? 0 : (busy ? (ge ? (t - dvsr) : t) : rem);
    assign dvsr = start ? {(0 : 1), ub} : dvsr;

    assign negQ = start ? (aNeg ^ bNeg) : negQ;
    assign negR = start ? aNeg : negR;
    assign byZero = start ? (b == 0) : byZero;
    assign dvnd = start ? a : dvnd;
    assign wantRem = start ? remSel : wantRem;
  }
}

/-- The unbent twin is the design, so every setting is a one-site change against it.

`module!` records the declaration's own name in the `Module`, so the two differ in that field
and in no other -- the trap `blurBent_ok_is_blur` works around the same way. There is no
datapath to instantiate both into here, as `pipeBent_ok_is_pipelined` does, because the core
takes the divider as a fixed submodule rather than as a parameter: a mutation of a divider is
visible in the divider, and routing five of them through a sixty-six-tick core would buy
nothing the sweep below does not already say. -/
theorem divBent_ok_is_div :
    { riscvDivBent .ok with name := `riscvDiv } = riscvDiv := by rfl

-- Kernel-only, pinned rather than asserted. Nothing here runs a design, so there is no
-- `_native.*`: the two modules are equal as data.
/-- info: 'CircuitHdl.divBent_ok_is_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms divBent_ok_is_div

/-- Every mutation, named. -/
private def bugs : List (String × DivBug) :=
  [ ("noRemSign", .noRemSign), ("noZero", .noZero), ("strictCmp", .strictCmp),
    ("invBit", .invBit), ("shortCount", .shortCount) ]

/-! ### The report

The correctness sweep runs on `Module.sim`, the specification semantics, and the controls on
`Module.fastSim`, which is `CircuitHdlTest/Riscv/Issue.lean`'s division of labour and rests on
`CircuitHdlTest/Plan.lean` for the compiled path. A control is a count of failures and does not
need the specification to produce it. -/

private def report : String :=
  let s := riscvDiv.sim
  let nCorner := sweep s corners
  let nRandom := sweep s randoms
  let lat := divLatency s
  let bent := bugs.map fun (name, bg) =>
    let u := riscvDivBent bg
    let fs := Module.fastSim u
    let c := sweep fs corners
    let r := sweep fs randoms
    if c + r == 0 then s!"  {name}: CLEAN"
    else s!"  {name}: {c} of {corners.length * 4} corner, {r} of {randoms.length * 4} random"
  String.intercalate "\n"
    ([ s!"corners: {if nCorner == 0 then "ok" else toString nCorner ++ " wrong"} " ++
         s!"({corners.length * 4} divisions)",
       s!"random: {if nRandom == 0 then "ok" else toString nRandom ++ " wrong"} " ++
         s!"({randoms.length * 4} divisions)",
       s!"latency: {lat}",
       "bent:" ] ++ bent)

/--
info: corners: ok (92 divisions)
random: ok (120 divisions)
latency: (some 65)
bent:
  noRemSign: 5 of 92 corner, 14 of 120 random
  noZero: 2 of 92 corner, 0 of 120 random
  strictCmp: 32 of 92 corner, 0 of 120 random
  invBit: 38 of 92 corner, 60 of 120 random
  shortCount: 50 of 92 corner, 100 of 120 random
-/
#guard_msgs in
#eval IO.println report

end CircuitHdl
