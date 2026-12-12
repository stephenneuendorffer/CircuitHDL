-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Core
import CircuitHdl.Syntax

/-!
The same two statements, clocked and unclocked: non-blocking versus blocking assignment.

`swapSeq` and `swapComb` have identical bodies. The only difference is that one sits inside
`always @(posedge clk)` and the other does not, and that difference alone decides whether the
module swaps anything:

- In the clocked block both right-hand sides are read from the state as it stood at the edge, so
  `a` and `b` exchange values -- Verilog's non-blocking `<=`.
- In the combinational block `a = b` lands first and the second statement reads the *new* `a`, so
  `b` is assigned `b` -- Verilog's blocking `=`. That is not a swap but a wire depending on itself
  inside one block, and it has no value.

Keeping the pair together is the point: either module alone would be consistent with the wrong
semantics, and only the contrast pins it down.

**Neither swap can be tested as a circuit**, which is why `chainSeq` and `chainComb` follow them.
`swapSeq` has no input but its clock, so it powers up at zero and swaps zero with zero; a test has
to write its registers directly, which no circuit can be made to do from outside. `swapComb` is
not a circuit at all: every wire is ⊥ when a settle starts, `b` waits on itself, and `Module.check`
refuses it as the loop `b -> b`. It used to settle to whatever `b` held from the previous tick in
the evaluator and lower to two constant zeros, so the two semantics disagreed whenever the wires
did not start at zero. Both designs stay, as what they are: a swap that cannot be loaded, and the
loop every example of the static rule starts from.

The chain pair makes the same contrast with neither defect. The statements are again identical,
`a = x; b = a;`, and the only input is `x`, so every simulator can drive both and observe the
difference: clocked, `b` takes the *old* `a` and the pair is a two-stage shift register; blocking,
`b` reads the `a` the first statement just wrote and follows `x` with no delay.
-/

namespace CircuitHdl

open Lean

/-- Two registers exchanging values on a clock edge.

Verilog equivalent:

```verilog
module swapSeq(input clk, output reg a, b);
  always @(posedge clk) begin
    a <= b;
    b <= a;
  end
endmodule
```
-/
module! swapSeq #[] (clk : 1) -> (a : 1, b : 1) {
  reg a : 1;
  reg b : 1;
  always @(posedge clk) {
    a = b;
    b = a;
  }
}

/-- The same two statements with no clock, where they do *not* swap: `b = a` reads the `a`
written one line earlier, so `b` is assigned `b`. `Module.check` refuses the design as a
combinational loop.

Verilog equivalent:

```verilog
module swapComb(input clk, output logic a, b);
  always_comb begin
    a = b;
    b = a;
  end
endmodule
```

One `always_comb` block, as the Verilog is one block: two loose `assign`s would be two continuous
assignments facing each other, a different design. And `wire`, not `reg`, since nothing here is
clocked -- Verilog-2001 spelled this `output reg` because `always @*` demanded it, which is
exactly the conflation a declared kind now rules out. -/
module! swapComb #[] (clk : 1) -> (a : 1, b : 1) {
  wire a : 1;
  wire b : 1;
  always_comb {
    a = b;
    b = a;
  }
}

/-- Two registers in a chain: `b` takes the value `a` held before the edge.

Verilog equivalent:

```verilog
module chainSeq(input clk, x, output reg a, b);
  always @(posedge clk) begin
    a <= x;
    b <= a;
  end
endmodule
```

A two-stage shift register. Writing the statements in the other order changes nothing, since
every right-hand side reads the state at the edge. -/
module! chainSeq #[] (clk : 1, x : 1) -> (a : 1, b : 1) {
  reg a : 1;
  reg b : 1;
  always @(posedge clk) {
    a = x;
    b = a;
  }
}

/-- The same two statements with no clock: `b` reads the `a` just written, so both follow `x`.

Verilog equivalent:

```verilog
module chainComb(input x, output logic a, b);
  always_comb begin
    a = x;
    b = a;
  end
endmodule
```

**Here order is where this language and Verilog part company.** Verilog runs a block's blocking
assignments once, in the order written, so `b = a; a = x;` reads `a` before the block writes it
and leaves `b` holding a stale value -- a latch in simulation, and a simulation/synthesis mismatch
any lint flags. Here a read before the block writes the signal sees the block's own value from the
previous pass of the settle: the reversed block takes a second pass, `b` follows `x` either way,
and nothing is ⊥ at the end because `a` depends only on `x`. Pinned in
`CircuitHdlTest/Semantics.lean`. -/
module! chainComb #[] (x : 1) -> (a : 1, b : 1) {
  always_comb {
    a = x;
    b = a;
  }
}

end CircuitHdl
