-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.FifoHarness

/-!
Combinational blocks that read each other's outputs are tested here, against the static rules in
`CircuitHdl/CombGraph.lean` and the fixed point those rules protect, `Module.settle`.

Every wire is ⊥ when a settle starts, and the blocks run until nothing changes. Two blocks reading
each other's outputs is legal and is what a handshake is; the first half of this file checks that
such designs are accepted, settle in the number of passes the dependency chain predicts, and give
the same answer under the compiled evaluator and the netlist, which each make a single pass. The
second half checks that each way of leaving a wire ⊥ -- a loop, a latch, an undriven wire -- is
refused by `Module.check` and, separately, reported by the settle when the check is bypassed.
-/

namespace CircuitHdl

open Lean

private def bit (n : Nat) : Cell := .sig (Value.ofNat 1 n)
private def w8 (n : Nat) : Cell := .sig (Value.ofNat 8 n)

/-- What `Module.check` says, as text. -/
private def checkMsg (m : Module) : String :=
  match m.check with | .ok () => "ok" | .error e => e.render

/-- The passes each cyclic component took, or the settle's error. -/
private def passesMsg (m : Module) (ins : State) : String :=
  match m.settlePasses (m.initState.apply ins) with
  | .ok ps => s!"{ps}" | .error e => e.render

/-- The named outputs after each tick of `clk`, under one simulator. -/
private def trace (s : Sim) (outs : List Name) (ins : List State) : String :=
  let (_, acc) := ins.foldl (fun (σ, acc) i =>
    let σ' := s.stepClock `clk σ i
    (σ', acc ++ [match s.error σ' with
      | some e => s!"error: {e.render}"
      | none => s!"{outs.map fun x => (s.query σ').valueOf? x}"])) (s.init, [])
  " ".intercalate acc

/-- One line per simulator: the specification, the compiled evaluator, and the netlist. The last
two make one pass in `Module.settleOrder` and track no ⊥, so agreement here is the claim that the
order reaches the fixed point. -/
private def agree (m : Module) (outs : List Name) (ins : List State) : String :=
  let ref := trace m.sim outs ins
  let fast := trace m.fastSim outs ins
  let net := trace (lowered m) outs ins
  if ref == fast && ref == net then s!"agree {ref}"
  else s!"DISAGREE ref {ref} | fast {fast} | net {net}"

/-! ### Two blocks reading each other's outputs

The producer drives `valid` from its register and `take` from `ready`; the consumer drives `ready`
from its input and `want` from `valid`. Each block reads the other, so the block graph is a cycle,
and no signal depends on itself, so the check accepts it.

Two passes, and the count is the point. The producer runs first: `valid` comes from a register, but
`take` reads `ready`, still ⊥, so `take` is left ⊥. The consumer then defines `ready` and `want`,
and the second pass of the producer defines `take`. -/

module! blockHandshake #[] (clk : 1, rst : 1, go : 1) -> (take : 1, want : 1) {
  reg full : 1;
  wire valid : 1;
  wire ready : 1;
  always_comb {
    valid = full;
    take = valid & ready;
  }
  always_comb {
    ready = go;
    want = valid & go;
  }
  always @(posedge clk) { full = rst ? 0 : ~take; }
}

#guard blockHandshake.check.isOk

private def hsIns : List State :=
  [[(`rst, bit 1), (`go, bit 0)], [(`rst, bit 0), (`go, bit 0)], [(`rst, bit 0), (`go, bit 1)],
   [(`rst, bit 0), (`go, bit 1)], [(`rst, bit 0), (`go, bit 0)]]

/--
info: passes [2]
agree [(some 0), (some 0)] [(some 0), (some 0)] [(some 0), (some 0)] [(some 1), (some 1)] [(some 0), (some 0)]
-/
#guard_msgs in #eval do
  IO.println s!"passes {passesMsg blockHandshake [(`rst, bit 0), (`go, bit 1)]}"
  IO.println (agree blockHandshake [`take, `want] hsIns)

/-! ### The same handshake across two instances

What makes the block graph cyclic in a real design is a submodule boundary: each side is written
on its own and is obviously fine, and only the parent closes the cycle. A scalar binding is a
renaming, so the producer's block reads the consumer's `ready` directly once flattened. -/

module! hsProducer #[] (clk : 1, rst : 1, ready : 1) -> (valid : 1, data : 8, fire : 1) {
  reg full : 1;
  reg count : 8;
  always_comb {
    valid = full;
    data = count;
    fire = valid & ready;
  }
  always @(posedge clk) {
    full = rst ? 0 : 1;
    count = rst ? 0 : (fire ? count + 1 : count);
  }
}

module! hsConsumer #[] (clk : 1, rst : 1, valid : 1, data : 8, stall : 1) -> (ready : 1, sum : 8) {
  reg acc : 8;
  wire got : 1;
  always_comb {
    ready = ~stall;
    got = valid & ready;
  }
  assign sum = acc;
  always @(posedge clk) { acc = rst ? 0 : (got ? acc + data : acc); }
}

module! hsPair #[] (clk : 1, rst : 1, stall : 1) -> (sum : 8, fire : 1) {
  wire valid : 1;
  wire ready : 1;
  wire data : 8;
  hsProducer p (.clk(clk), .rst(rst), .ready(ready), .valid(valid), .data(data), .fire(fire));
  hsConsumer c (.clk(clk), .rst(rst), .valid(valid), .data(data), .stall(stall), .ready(ready),
    .sum(sum));
}

#guard hsPair.check.isOk

private def pairIns : List State :=
  [[(`rst, bit 1), (`stall, bit 0)]] ++
  ([0, 0, 1, 0, 1, 1, 0, 0].map fun s => [(`rst, bit 0), (`stall, bit s)])

-- The sum is 0 + 1 + 2 + 3 + 4 over the five unstalled beats after the first, which is when the
-- producer's register first holds a word.
/--
info: passes [2]
agree [(some 0), (some 0)] [(some 0), (some 1)] [(some 0), (some 1)] [(some 0), (some 0)] [(some 1), (some 1)] [(some 1), (some 0)] [(some 1), (some 0)] [(some 3), (some 1)] [(some 6), (some 1)]
-/
#guard_msgs in #eval do
  IO.println s!"passes {passesMsg hsPair [(`rst, bit 0), (`stall, bit 0)]}"
  IO.println (agree hsPair [`sum, `fire] pairIns)

/-! ### A ring of three blocks, against the visiting order

Each block reads the next one's output, and the dependency chain runs *against* source order:
`a` needs `b`, `b` needs `c`, and `c` needs only the register. Visiting the blocks as written, each
pass defines one more link, so the chain of three takes three passes. `c2` closes the ring -- it
reads `a` -- without closing a loop, since `a` does not depend on `c2`. -/

module! ring3 #[] (clk : 1, x : 8) -> (a : 8, c2 : 8) {
  reg r : 8;
  wire b : 8;
  wire c : 8;
  always_comb { a = b + 1; }
  always_comb { b = c + 1; }
  always_comb {
    c = r;
    c2 = a + 1;
  }
  always @(posedge clk) { r = x; }
}

#guard ring3.check.isOk

/--
info: passes [3]
agree [(some 2), (some 3)] [(some 7), (some 8)]
-/
#guard_msgs in #eval do
  IO.println s!"passes {passesMsg ring3 []}"
  IO.println (agree ring3 [`a, `c2] [[(`x, w8 0)], [(`x, w8 5)]])

/-! ### A signal written twice inside a cycle

The block writes `s` twice, and the second write reads `t` from the other block, so on the first
pass it is skipped and `s` is left ⊥ -- *not* holding the first write's 1. Leaving the earlier
value standing is the mutation this pins, and it is a wrong answer rather than an error: the first
pass then ends with everything the component writes defined, the iteration stops there, and `s`
comes out 1. Measured. The monotonicity check never sees it, since no second pass runs; forcing
a second pass as well makes the settle report `'s' changed after it had a value in this tick`,
which is the evidence that check can fire at all. -/

module! twiceInCycle #[] (k : 8) -> (s : 8, o : 8) {
  wire t : 8;
  always_comb {
    s = 1;
    s = s + t;
    o = k;
  }
  assign t = o + 1;
}

#guard twiceInCycle.check.isOk

/--
info: passes [2]
s = (some 3)
-/
#guard_msgs in #eval do
  let ins : State := [(`k, w8 1)]
  IO.println s!"passes {passesMsg twiceInCycle ins}"
  IO.println s!"s = {(twiceInCycle.settle (twiceInCycle.initState.apply ins)).toOption.bind
    (State.valueOf? · `s)}"

/-! ### What is refused, and what the settle says without the check

Each design below leaves some wire ⊥ at the fixed point. `Module.check` refuses each, and the
settle -- run on the design regardless -- reports the same wires undefined. The second line is what
remains if the static check accepts everything, so it is the evidence that the check is not the only
thing standing between a design and a wrong answer. -/

/-- Two blocks, each computing its output from the other's: a real loop. -/
module! twoBlockLoop #[] (x : 1) -> (p : 1) {
  wire q : 1;
  always_comb { p = q; }
  always_comb { q = p & x; }
}

/-- A loop through a condition: `p` is chosen by `q`, and `q` is `p`. The values on both arms are
constants, so a dependency relation that followed only the assigned expressions would see no
loop. -/
module! condLoop #[] (x : 1) -> (p : 1) {
  wire q : 1;
  always_comb {
    if q { p = 1; } else { p = x; }
  }
  assign q = p;
}

/-- A latch: `y` is assigned when `c` is high and holds otherwise, which a wire cannot do. -/
module! latchy #[] (c : 1, a : 8) -> (y : 8) {
  always_comb {
    if c { y = a; } else { }
  }
}

/-- A declared wire nothing drives. -/
module! undrivenWire #[] (a : 8) -> (y : 8) {
  wire w : 8;
  assign y = a + w;
}

/--
info: twoBlockLoop: combinational loop: p -> q -> p. A wire's value cannot depend on itself within one tick; break the loop with a register
  settle: no value for 'p', 'q' after the combinational logic settled
condLoop: combinational loop: p -> q -> p. A wire's value cannot depend on itself within one tick; break the loop with a register
  settle: no value for 'p', 'q' after the combinational logic settled
latchy: 'y' is assigned on some paths through a combinational process and not others, which makes it a latch. Assign it a default before the branch
  settle: no value for 'y' after the combinational logic settled
undrivenWire: 'w' is a wire that nothing drives
  settle: no value for 'y', 'w' after the combinational logic settled
-/
#guard_msgs in #eval do
  let ins : State := [(`x, bit 1), (`c, bit 0), (`a, w8 3)]
  let designs : List (String × Module) := [("twoBlockLoop", twoBlockLoop),
    ("condLoop", condLoop), ("latchy", latchy), ("undrivenWire", undrivenWire)]
  for d in designs do
    let (nm, m) := d
    let drive := ins.filter fun (i : Name × Cell) => (Module.drivable m).contains i.1
    IO.println s!"{nm}: {checkMsg m}"
    IO.println s!"  settle: {passesMsg m drive}"

-- The latch is ⊥ only on the path that does not assign it: with `c` high the settle succeeds, so
-- what the check refuses is a property of the block, not of one input. The block counts as a
-- cycle because the arm that holds reads `y`, and it takes one pass because that pass defines
-- everything it writes.
#guard passesMsg latchy [(`c, bit 1), (`a, w8 3)] = "[1]"

end CircuitHdl
