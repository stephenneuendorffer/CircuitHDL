-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Core
import CircuitHdl.Syntax

/-!
A radix-2 integer divider, and the first operation in this package that takes more than one
cycle to compute a value.

`amocas.d` already made the MEM stage take two cycles, so the pipeline knows how to hold and
bubble. What a divider adds is the same thing in EX and at sixty-five times the depth, which is
what turns the stall machinery from a special case for one atomic into something general.

It is a unit of its own for `CircuitHdl/Examples/Riscv/Hazard.lean`'s reasons. Checking a
divider through the core costs sixty-five ticks a division on a hundred-statement datapath;
checking it here is one small module and the vectors can be chosen to hit the corners rather
than to be reachable from a program.

### What RISC-V asks for, and why nothing here had to decide it

`../veir`'s `Veir.Data.RISCV` defines `div`, `divu`, `rem` and `remu`, and **all four are
RISC-V-correct at every corner** -- checked by evaluation rather than assumed:

| | |
|---|---|
| `divu x 0`, `div x 0` | all ones |
| `remu x 0`, `rem x 0` | the dividend |
| `div (-2^63) (-1)` | `-2^63`, wrapping, with no trap |
| `rem (-2^63) (-1)` | `0` |
| `7 / -2` | `-3` -- truncation toward zero, not floor |
| `7 % -2` | `1` -- the remainder takes the *dividend*'s sign |

So this design is verified against a specification written in another repository, which is the
footing `CircuitHdlTest/Riscv/Alu.lean` has and `amocas.d` conspicuously does not: veir carries
no memory instructions, so the atomic could only ever be compared against a model written
beside it.

**The language's own `/` cannot be used for any of this**, and not only because the operation
is multi-cycle. `BinOp.apply` returns `Option` and `Expr.eval` raises `divideByZero`, so a zero
divisor is a *refusal* where RISC-V defines an answer. A design built on `/` would fail to
simulate on an input the ISA says is ordinary.

### The algorithm

Restoring shift-subtract, one quotient bit a cycle, sixty-four iterations:

```
t   = {rem[63:0], num[63]}      -- the running remainder, shifted up by one
ge  = t >= dvsr
rem = ge ? t - dvsr : t
num = {num[62:0], ge}
```

Two details are load-bearing.

**The remainder is 65 bits.** The invariant is `rem < dvsr`, and `dvsr` may be `2^64 - 1`, so
`rem` reaches `2^64 - 2` and `(rem <<< 1) ||| bit` needs the sixty-fifth. A 64-bit remainder
silently loses the top bit on the largest divisors, which is a class of input no small vector
set reaches.

**`num` is the dividend and the quotient at once.** A quotient bit is produced exactly as a
dividend bit is consumed, so the bits the dividend vacates at the bottom are where the quotient
grows. That is the standard trick and it is why there is no third 64-bit register.

### The two corners, which are not symmetric

Signed operands are negated in, the unsigned loop runs, and the results are negated out: the
quotient when the operand signs differ, the remainder with the dividend's sign.

**Overflow needs no special case, and that is worth a comment rather than a branch.**
`div (-2^63) (-1)` is the one input where the true quotient is unrepresentable. Negating
`-2^63` wraps to itself, the divisor's magnitude is `1`, so the unsigned loop answers `2^63`;
and `negQ` is `1 xor 1 = 0`, so nothing negates it back. The bit pattern `2^63` *is* `-2^63`,
which is what RISC-V asks for. The remainder is `0` and `-0` is `0`. Both fall out.

**A zero divisor needs one, and it is needed in a narrower place than it looks.** With
`dvsr = 0` every `ge` is true, so `num` fills with ones and `rem` ends holding the dividend --
the loop already answers all-ones for the quotient and the dividend for the remainder, which is
exactly what RISC-V asks for. The exception is a **signed** division of a **negative**
dividend: `negQ` is `aNeg xor bNeg`, `bNeg` is low because the divisor is zero, so the sign
fixup negates the all-ones quotient and `div (-7) 0` answers `1` instead of `-1`.

Measured, by deleting the case: it breaks the signed-quotient-by-zero divisions and nothing
else -- not the unsigned quotient, and not the remainder in any signedness.

The case is forced for both halves anyway rather than only for the quotient, because an
accident that currently holds is indistinguishable from a decision until someone changes the
loop, and the remainder's accident rests on `rem` being read back through `rem[63:0]` after
sixty-four shifts.

### The handshake, and the one simpler protocol that is wrong

`req` is a *level*: it is high while the division sits in EX. The datapath answers with `take`,
meaning the result is being consumed this cycle. Two simpler protocols suggest themselves and
**only one of them is actually wrong**, which was established by running both rather than by
reasoning about either.

- **`done` as a level cleared by `~req` is wrong.** `req` does not fall between two adjacent
  divisions -- the second raises it on the tick the first drops it -- so `done` never clears
  and the second division retires the first's result. Measured: both division programs in
  `CircuitHdlTest/Riscv/Programs.lean` fail and every other program in the suite passes.
- **`done` as a one-cycle pulse is CLEAN.** The argument against it was that EX cannot advance
  while MEM is busy, so a pulse arriving on such a tick would be lost and the division would
  silently restart. It cannot arrive on such a tick: `exBusy` bubbles EX/MEM at every edge, so
  an atomic has left MEM within one tick of a division *starting* and is sixty-four ticks gone
  by the time one finishes. Nothing in the suite catches the pulse.

`take` is kept, and what it buys is not correctness against any program here. It makes the
unit right without the second argument, which is a fact about this pipeline rather than about
this divider: a parent that could hold EX across a division's completion would break the pulse
and not this. That is the register `adaptWidth`'s widening branch is in -- unreached, kept,
and labelled as unreached rather than quietly left to look load-bearing.

It costs nothing in timing: `take` is combinational from `done`, which is a register, and it
feeds only a register's next state, so it adds no combinational path from the divider back
into itself.

### What is not here

**No early exit.** A divider that skipped leading zeros would finish small divisions in a few
cycles, which is what a real one does. It would also make the latency depend on the operand
*values*, and `CircuitHdl/Examples/Riscv/PipeTiming.lean` predicts a program's cost from its
control path with the datapath deleted -- so a data-dependent latency is exactly the thing that
model cannot see. The fixed latency -- sixty-five ticks from `req` to `done`, sixty-six cycles
of EX occupancy in the core -- is what keeps the two able to agree at all.

**No multiplier.** `funct7 = 1` with `funct3` below 4 is the M extension's multiply half, and
it stays unimplemented: the core advances past it as it does any unknown opcode.
-/

namespace CircuitHdl

open Lean

/-- A restoring radix-2 divider, sixty-four iterations.

`sgn` selects signed division and `remSel` selects the remainder over the quotient, which
between them are the four M-extension division instructions. `a` is the dividend and `b` the
divisor.

The operands are sampled on the cycle the division starts and nothing reads them afterwards.
That matters in the core, where `a` and `b` come off the forwarding network and move as the
instructions behind the division retire. -/
module! riscvDiv #[]
    (clk : 1, rst : 1, req : 1, take : 1, sgn : 1, remSel : 1, a : 64, b : 64)
    -> (done : 1, y : 64) {
  -- The dividend on the way in and the quotient on the way out; see the header.
  reg num : 64;
  reg rem : 65;
  reg dvsr : 65;
  reg cnt : 7;
  reg busy : 1;
  reg doneR : 1;

  -- Sampled at the start, because the inputs are not held for the duration.
  reg negQ : 1;
  reg negR : 1;
  reg byZero : 1;
  reg dvnd : 64;
  reg wantRem : 1;

  -- Magnitudes. `sgn` gates the sign test rather than the negation, so an unsigned division
  -- takes this path with both flags low and no second datapath is needed.
  wire aNeg : 1;
  wire bNeg : 1;
  wire ua : 64;
  wire ub : 64;
  assign aNeg = sgn & a[63];
  assign bNeg = sgn & b[63];
  assign ua = aNeg ? (0 - a) : a;
  assign ub = bNeg ? (0 - b) : b;

  -- A division starts when one is asked for and the unit is neither running nor holding an
  -- unclaimed result. The second term is what stops a result being recomputed while the MEM
  -- stage holds EX; the third is what stops the next division starting before this one's
  -- answer has been taken.
  wire start : 1;
  assign start = req & ~busy & ~doneR;

  wire last : 1;
  assign last = busy & (cnt == 1);

  -- One restoring step.
  wire t : 65;
  wire ge : 1;
  wire qbit : 1;
  assign t = {rem[63:0], num[63]};
  assign ge = t >= dvsr;
  -- The quotient bit a step produces is the comparison's answer. Named rather than used
  -- inline so that `CircuitHdlTest/Riscv/Div.lean`'s bent twin can invert it at one site.
  assign qbit = ge;

  -- The signed fixup, and then the zero divisor over the top of it.
  wire quo : 64;
  wire rmd : 64;
  assign quo = negQ ? (0 - num) : num;
  assign rmd = negR ? (0 - rem[63:0]) : rem[63:0];

  assign done = doneR;
  assign y = wantRem ? (byZero ? dvnd : rmd)
                     : (byZero ? 0xFFFFFFFFFFFFFFFF : quo);

  always @(posedge clk) {
    assign busy = rst ? 0 : (start ? 1 : (last ? 0 : busy));
    assign cnt = rst ? 0 : (start ? 64 : (busy ? cnt - 1 : cnt));
    -- Set by the last iteration and cleared by the consumer, which is the whole of the
    -- handshake the header argues for.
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

end CircuitHdl
