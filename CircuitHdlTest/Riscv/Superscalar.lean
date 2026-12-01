-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl
import CircuitHdlTest.Riscv.SuperscalarDrive
import CircuitHdlTest.Riscv.Issue

/-!
The three-issue core against the same reference machine, compared at retirement.

`CircuitHdlTest/Riscv/SuperscalarDrive.lean` is the driver and says what a retiring *group* is
and why the register file is compared once per group rather than once per instruction. This
file is the three results that run it on `CircuitHdl/Semantics.lean`: that the core retires
what the ISA says, that the compiled path agrees, and that every mutation of the issue policy
is caught by at least one program.
-/

namespace CircuitHdl

open Lean
open Veir.Data
open RiscvPrograms

/-! ### The design is well formed

`settleOrder.unresolved` matters more here than in the five-stage core. Forwarding is a
feedback path either way, and this design adds a second: the fetch window is a function of
`nIssue`, which the issue unit computes from the window's own decode. That is not a loop -- the
window ID decodes is a function of registers and the port, and `nIssue` only decides what the
*next* window is -- but it is the kind of thing that becomes one under a small edit. -/

#guard (Module.check riscvSuperscalar).isOk
#guard riscvSuperscalar.singleClocked
#guard riscvSuperscalar.settleOrder.unresolved = []
#guard riscvSuperscalar.mems = []
#guard ((riscvSuperscalar.body.filter (!Process.isSequential ·)).flatMap Process.body).length
         = 366

-- The lowered pair, pinned for the mesh's reason: the numbers may move, but not silently.
--
-- 156 `seq.firreg`s and 2759 operations, against the five-stage core's 77 and 1003. Thirty-two
-- of each core's registers are the file, so the pipeline registers are 124 against 45 -- not
-- quite three times, because the fetch buffer, `pc` and the atomic's phase bit are one of each
-- whatever the width. The operation count is a shade under three times, which is the honest
-- shape: a three-wide machine computes three times as much per cycle and the only things it
-- shares are the data port, the branch comparator and the comparand read.
#guard ((VeirBridge.of riscvSuperscalar).map (fun b => (b.info.regs.size, b.info.ops.size)))
         = some (156, 2759)

-- The issue unit stands alone as well, which is what lets `CircuitHdlTest/Riscv/Issue.lean`
-- sweep the policy without a datapath around it.
#guard (Module.check riscvIssue).isOk
#guard riscvIssue.settleOrder.unresolved = []

/-! ### The evaluator against the model, and what the width buys

A correctness report says the machine is right and says nothing about whether it is wide. The
tick count is the only number that would notice a change serialising issue without breaking
anything, and the only one that distinguishes this design from the five-stage core it is
otherwise interchangeable with.

The five-stage core's own figures are pinned in `CircuitHdlTest/Riscv/Pipelined.lean`'s
`timing`, and against them:

| | instructions | five-stage | three-issue |
|---|---|---|---|
| `arith` | 22 | 26 | **12** |
| `loop` | 19 | 31 | 30 |
| `jump` | 5 | 13 | 11 |
| `mem` | 10 | 14 | 12 |
| `branch` | 13 | 23 | 18 |
| `loaduse` | 8 | 14 | 12 |
| `fwdpri` | 6 | 10 | 7 |
| `cas` | 10 | 20 | 17 |
| `casalias` | 10 | 21 | 18 |
| `mempair` | 7 | 11 | 9 |
| `casslot` | 15 | 20 | 12 |

**`arith` is 2.2x and `loop` is 1.03x, and the pair is the whole story of in-order width.**
`pArith` is twenty-two independent instructions, so every group issues three and the machine
runs at its width less the pipeline's own fill. `pLoop`'s body is three instructions of which
the second reads what the first writes and the third is a branch, so a group is never more
than two wide and a taken branch costs the front end its refill every iteration. Nothing about
being three-wide helps a loop whose iteration is shorter than its own branch penalty, and
widening a machine that spends its time there is how a design gets slower and more expensive
at once.

`mempair` is the other end of the same observation from a different cause: four memory
operations in seven instructions, and one data port, so the width it can use is one.
-/

/--
info: arith: ok, 22 instrs in 12 ticks
loop: ok, 19 instrs in 30 ticks
jump: ok, 5 instrs in 11 ticks
mem: ok, 10 instrs in 12 ticks
branch: ok, 13 instrs in 18 ticks
loaduse: ok, 8 instrs in 12 ticks
fwdpri: ok, 6 instrs in 7 ticks
cas: ok, 10 instrs in 17 ticks
casalias: ok, 10 instrs in 18 ticks
mempair: ok, 7 instrs in 9 ticks
casslot: ok, 15 instrs in 12 ticks
-/
#guard_msgs in
#eval IO.println (reportOn riscvSuperscalar)

/-! ### The compiled path answers the same

`Module.fastSim` is a second implementation of `CircuitHdl/Semantics.lean` and nothing proves
them equal, so everything above runs on the specification. The controls below do not: fourteen
mutations over eleven programs is a hundred and fifty-four runs of a 366-statement design, and
the association-list interpreter is the wrong engine for that. This line is what licenses the
substitution, and it is the largest design the two paths have been compared on --
`CircuitHdlTest/Plan.lean`'s own comparisons are a handful of statements each.
-/

/--
info: arith: ok, 22 instrs in 12 ticks
loop: ok, 19 instrs in 30 ticks
jump: ok, 5 instrs in 11 ticks
mem: ok, 10 instrs in 12 ticks
branch: ok, 13 instrs in 18 ticks
loaduse: ok, 8 instrs in 12 ticks
fwdpri: ok, 6 instrs in 7 ticks
cas: ok, 10 instrs in 17 ticks
casalias: ok, 10 instrs in 18 ticks
mempair: ok, 7 instrs in 9 ticks
casslot: ok, 15 instrs in 12 ticks
-/
#guard_msgs in
#eval IO.println (reportOn riscvSuperscalar.fastSim)

/-! ### Negative controls

Each `IssueBug` setting instantiated into the *same* datapath, run over the same programs.
`ssBent_ok_is_superscalar` in `CircuitHdlTest/Riscv/Issue.lean` is what makes each of these a
one-site change against the design rather than a separate transcription of a core.

That file already shows every setting is wrong *as a policy*. This is the other half and not
the same question: a policy can be wrong in cases no program reaches, and the counts there say
several of these are wrong in well under a tenth of the cases swept.

**Three settings came back CLEAN on the first run, and each was worth more than the eleven
that did not.**

- **`flushOne` was clean because of a defect**, which is the third time in this pair of
  directories that has been the cause and the second time for this exact mutation. The edge
  read `taken` where it should have read the policy unit's `flushIF`, so that output had no
  reader and breaking it changed nothing. Wiring it made the mutation falsify `loop`, `jump`
  and `branch`. `AGENTS.md` records the first occurrence, in the five-stage core, and the
  lesson evidently did not transfer by being written down.
- **`noMemLimit` was clean because no program had two memory operations close enough
  together.** That is the mutation this design most needs to catch -- it is the rule the
  machine's memory ordering rests on -- and `pMemPair` exists for it. The handoff predicted
  this one; it was still worth running rather than assuming.
- **`noCasSlot` was clean, and the reason was subtler than the other two.** `pCas`'s atomic
  does land in slot 2 of its group, so the mutation does let it issue there -- and the
  comparand read, which only slot 0 has, happened to name the *same register*, because slot 0
  of that group is the `addi` that loads the comparand. `pCasSlot` is thirteen instructions of
  filler around one atomic for no other reason than to break that coincidence.

**`noWindow` fails as `simulation failed` rather than as a wrong value**, and that is worth
reading rather than skipping. Issuing a slot the fetch buffer does not hold makes `nIssue`
exceed `avail`, so `keep` underflows and the shift indexes past the buffer -- which the
evaluator refuses. The datapath's in-range argument for those indices is a consequence of the
policy being right, and this is what says so.
-/

private def bentReport : String :=
  String.intercalate "\n" (issueBugs.flatMap fun (name, b) =>
    let s : Sim := (riscvSuperscalarWith (riscvIssueBent b)).fastSim
    let bad := runs.filterMap fun (pname, prog, instrs, ticks) =>
      let r := checkGroup s pname prog instrs ticks
      if r == s!"{pname}: ok" then none else some s!"{name}/{r}"
    if bad.isEmpty then [s!"{name}: CLEAN -- no program sees it"] else bad)

/--
info: noFwdEX/arith: group ending 6 x4 0 against 305418247
noFwdEX/loop: group ending 4 x1 0 against 1
noFwdEX/mem: group ending 5 x3 0 against 90
noFwdEX/loaduse: group ending 4 x3 0 against 90
noFwdEX/fwdpri: group ending 5 x1 1 against 8
noFwdEX/cas: group ending 7 x3 0 against 90
noFwdEX/casalias: group ending 8 x3 0 against 123
noFwdEX/mempair: group ending 6 x4 0 against 11
noFwdEX/casslot: group ending 14 x3 0 against 90
noFwdMEM/arith: group ending 9 x7 0 against 305418247
noFwdMEM/loop: group ending 5 x2 1 against 2
noFwdMEM/mem: group ending 5 x3 0 against 90
noFwdMEM/loaduse: group ending 4 x3 0 against 90
noFwdMEM/mempair: group ending 7 x5 0 against 22
fwdStage/fwdpri: group ending 6 x4 7 against 8
fwdSlot/fwdpri: group ending 5 x1 6 against 8
noBypass/arith: group ending 12 x10 0 against 144115188075855871
noBypass/loop: retire 6 pc 24 against 12
noBypass/jump: retire 3 pc 0 against 4
noBypass/mem: group ending 8 x5 0 against 90
noBypass/loaduse: group ending 7 x5 91 against 181
noBypass/casalias: group ending 8 x3 0 against 123
noBypass/mempair: group ending 6 x4 0 against 11
noRaw/loop: retire 18 pc 12 against 24
noRaw/mem: group ending 5 x3 0 against 90
noRaw/loaduse: group ending 6 x3 0 against 90
noRaw/fwdpri: group ending 3 x2 0 against 7
noRaw/cas: group ending 8 x3 0 against 90
noRaw/casalias: group ending 8 x3 0 against 123
noMemLimit/mempair: group ending 7 x5 0 against 22
brNotLast/loop: retire 6 pc 24 against 12
brNotLast/jump: retire 1 pc 4 against 8
brNotLast/branch: retire 4 pc 16 against 20
noCasSlot/casslot: group ending 15 x14 90 against 123
noLoadUse/mem: group ending 8 x5 64 against 90
noLoadUse/loaduse: group ending 5 x4 65 against 91
noCasWait/cas: group ending 9 x5 90 against 123
noCasWait/casalias: group ending 8 x3 64 against 123
noMemBusy/casalias: retire 9 pc 48 against 36
noWindow/arith: simulation failed
noWindow/loop: simulation failed
noWindow/jump: simulation failed
noWindow/mem: simulation failed
noWindow/branch: simulation failed
noWindow/loaduse: simulation failed
noWindow/fwdpri: simulation failed
noWindow/cas: simulation failed
noWindow/casalias: simulation failed
noWindow/mempair: simulation failed
noWindow/casslot: simulation failed
flushOne/loop: group ending 9 x1 1 against 3
flushOne/jump: retire 3 pc 16 against 4
flushOne/branch: retire 6 pc 32 against 28
-/
#guard_msgs in
#eval IO.println bentReport

end CircuitHdl
