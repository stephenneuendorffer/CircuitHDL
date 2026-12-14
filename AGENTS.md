<!--
This file is licensed under the Apache License v2.0 with LLVM Exceptions.
See https://llvm.org/LICENSE.txt for license information.
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

(c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates
-->

# AGENTS.md — CircuitHdl

Working notes for agents. `README.md` explains the language; this file is the things that cost
time to find out, and the conventions that are not visible from one file.

## Build

```sh
lake build                  # the CircuitHdl library ONLY
lake build CircuitHdlTest   # the tests
lake test                   # both
```

**`lake build` does not check the tests.** `defaultTargets` is `["CircuitHdl"]`, so a broken
`#guard` leaves `lake build` perfectly green. Verified: adding `#guard (1 : Nat) = 2` to a test
file passes `lake build` and fails `lake test`. Use `lake test` before claiming anything works.

### The `../veir` dependency

`lakefile.toml` takes a **path** dependency on the sibling `../veir` checkout, pinned by
`lean-toolchain` to `leanprover/lean4:v4.35.0-rc4` to match it. Consequences:

- The sibling checkout's *state* is part of this build. If someone moves `../veir` to another
  commit, this package can break without anything here changing.
- The failure mode is specific and worth recognising: if `hw.module` is not a graph region in
  that checkout, every design with **register feedback** fails `Module.toVeir` with
  `comb.add: operand #0 does not dominate this use`, while designs with registers but no cycle
  (`sync2W`) still pass. Both veir changes this package needs are upstream as of
  `firtool-1.162`-era veir; if you see that error, check `git log` in `../veir` first.
- A veir rebuild is ~2.5 minutes. Budget for it.

`CircuitHdl/Circt.lean` and `CircuitHdlTest/FifoHarness.lean` import VeIR — the lowering, and the
bridge from VeIR's netlist simulator to the test harness. The rest of the package builds on core
`Lean` and `BitVec` alone — no Mathlib — and that is worth preserving. `le_of_eq` and friends do
not exist; use `Nat.le_of_eq`.

**VeIR is on the proving path.** The netlist refinement theorems execute `Veir.Netlist`, so a
change in `../veir` can turn them red, and a rebuild there is ~2.5 minutes before you see it.

### What `lake test` costs, and why the test tree is shaped the way it is

`lake` elaborates modules concurrently but a single module serially, so `lake test` costs about
what its slowest module costs. The refinement results for each FIFO therefore sit in **sibling**
modules importing a cheap `*Designs` module rather than each other: two modules elaborate
concurrently only if neither imports the other, so a two-way split where the netlist half imported
the source-level half would have bought nothing. `lake build CircuitHdlQuick` is the subset that
runs no schedule family, and is not a substitute -- `CircuitHdlQuick.lean` says what it omits.

**A per-module time taken from inside a parallel build is not a cost, it is a queueing artifact.**
Lake reports each job's *wall* time, and a module competing with ten others for cores looks slow
purely because of when it was scheduled. Two clean builds of an identical tree, back to back:
`Fifo.Verilog` 234s then 30s, `Fifo.ShiftNetlist` 29s then 263s, `Fifo.Pipe` 75s then 14s --
while the **totals agreed to 0.5%**, 297.2s against 295.7s. This is most of the "sevenfold
variance" this file used to attribute to other users on the host (`Mesh` at 688s then 98s,
`Fifo.Shift` at 31s then 233s): same effect, read off the same kind of log.

So measure the two things separately. A whole-build wall clock is reproducible and is what
`lake test` costs. A per-module cost has to be measured **serially**, one module per process with
nothing else running -- `scripts/profile.sh` does that, and repeats agree closely (`Mesh` 183s
then 180s, `Fifo.Firrtl` 218s then 219s).

Two further traps cost time here, and each produces a result that reads as success:

- `touch` invalidates nothing, since lake traces content hashes rather than mtimes.
- `lake clean` leaves `.lake/build/lib/lean/CircuitHdlTest/` in place, so a "full rebuild" can
  rebuild only the library. Lake writing to a pipe rather than a TTY prints nothing at all for the
  up-to-date modules, so the log looks plausible. Delete the test build directories explicitly and
  check the job count.
- **A failed build is a fast build.** A `lean` that dies on a missing symbol exits in a second or
  two, which reads as a spectacular improvement if the only thing recorded is the clock. A
  measurement that does not check for "Build completed successfully" has measured nothing; this
  produced a reported 43x speedup that was six builds failing in 4.4s each.
- **A stale shared object outlives a current olean.** `lake build <lib>` builds the oleans;
  the dynlibs are the `:shared` facet and are a separate target, so `.lake/build/lib/*.so` can
  be an hour older than the `.olean` beside it. That matters because `#eval` and
  `native_decide` execute the *compiled* code: `scripts/profile.sh` loads those objects and so
  ran hour-old code against freshly elaborated source, reporting a `#guard_msgs` failure on a
  module `lake test` passes -- the olean knew about two programs the shared object did not.
  The script builds `:shared` first now, and **best effort rather than fatally**: the facet
  covers every module in the library glob, including ones the umbrella does not import, so a
  file someone else is midway through editing stopped the script dead until it warned instead.
  The loud direction is the lucky one: a stale object agreeing with a stale expectation reports
  nothing.
- **Deleting an olean does not force elaboration.** Lake replays the artifact and prints "Build
  completed successfully" either way, so checking for that string is still insufficient: require
  lake's own `✔ Built <module> (Ns)` line and reject `⚠ Replayed`. Measured, `Fifo/ShiftNetlist`
  reads 39s replayed against 264s elaborated, and the 39s survived two rounds of checking before
  the per-theorem costs summed to 204s and exposed it.
- **`precompileModules` changes the build config without changing an olean**, so enabling it does
  not invalidate anything downstream. A module has to be deleted or edited to be re-elaborated,
  and a rebuild that reuses everything times as a win.

**Keep a single module under about two minutes.** Since a module is serial, the suite costs what
its slowest module costs, and the serial unit is the *declaration* -- once a theorem is over
budget on its own, no amount of splitting modules helps and the theorem itself has to get cheaper.
`scripts/profile.sh` is the instrument; its header lists the ways a per-module measurement goes
quietly wrong.

#### `native_decide` is interpreted unless the module it calls is precompiled

This was the single largest cost in the package, and nothing about it is visible in a profile --
it shows up only as an absolute number far too large for the work being done. A `State.setCell`
over a 31-element list measured **56us**, which is roughly 200x what compiled code takes.

`lakefile.toml` sets `precompileModules` on the `CircuitHdl` library for this reason. Measured on
a module holding one theorem that runs 5000 settles, identical text, forced rebuild, `lake` both
times: **42.3s to 13.2s**, and about 6.5x once the ~8s of import and lake overhead both runs pay
is taken off. It costs the library build about 45s and takes it from 212 jobs to 677.

Measure a change like this with *one* method on both sides. Half the confusion in arriving at
these numbers came from comparing a `lake` build against a bare `lean` invocation, which differ
by the dynlibs, by lake's own startup, and by what counts as a dependency rebuild.

- **The test library has it too, and getting there found a bug in VeIR.** Precompiling
  `CircuitHdlTest` first failed with `undefined symbol:
  initialize_VeIR_Veir_Interpreter_Netlist`, and then with `initialize_VeIR_Veir_Input`. Neither
  module was listed in any of VeIR's umbrellas, so neither belonged to the `Veir` library or
  appeared in `libVeIR_Veir.so` -- `import Veir` supplied a VeIR without its netlist interpreter
  or its MLIR parser. Inside VeIR only `UnitTest/Netlist.lean` imports `Veir.Interpreter.Netlist`
  directly, which is why nothing upstream noticed; this package imports both directly. Two lines
  in `../veir` fix it, and the symbol is checkable with `nm -D` on the shared object.

  What it bought, each verified by lake's own `Built` line: `Fifo/AsyncNetlist.lean` 260s to 27s,
  `Fifo/ShiftNetlist.lean` 264s to 25s, `Fifo/Verilog.lean` 236s to 23s, `Fifo/Firrtl.lean` 218s
  to 4.4s, `Mesh.lean` 178s to 37s. A clean `lake test` went from 296s to **91s**, and every
  module is inside the two-minute budget.
- **Running `lean` directly no longer measures the truth.** Lake passes `--load-dynlib` for every
  precompiled dependency, leaves-first: Coinductive, lean-ctrees, VeIR, then CircuitHdl. Without
  those flags the module still builds, about 4x slower, with no indication anything is wrong.

#### Where the per-tick cost went

`Module.sim` computes the dependency sort **once** and the closures capture it. Building the
`Sim` from `m.settle` and `m.stepClock` instead is the same simulator and re-sorts on every
settle -- three times a tick, since the harness settles once itself and `stepClock` settles on
both sides of the edge. Worth 1.7x across the evaluator-backed modules, and the three pure-netlist
modules moved less than 1%, which is what says the gain was the sort and not the host.

Per-theorem cost cannot be read off a trace profile here. A proof elaborated as an async task
blocks behind the declarations ahead of it and its trace node **spans the wait**, so the four
`native_decide` checks in `Fifo/Async.lean` each report 50.1s and each cost about 1s. Time a
theorem in its own process instead.

#### Benchmarking outside lake: two settings that are worth 36x between them

A scratch benchmark linked against `.lake/build/lib/libCircuitHdl_CircuitHdl.a` measures the
library correctly and the *driver* wrongly, because `leanc` defaults to neither optimisation nor
`NDEBUG` while lake uses `LEANC_OPTS = -O3 -DNDEBUG` from `share/lean/lean.mk`. Without `-O3` a
driver loop runs about 36x slow. Without `-DNDEBUG` every `lean_array_get_core` carries a live
`assert` and `lean_to_array` a tag check -- three redundant header compares and a
`lean_notify_assert` call per array read, visible in `objdump`. That one is worth 16% on a
tree-walking interpreter and 36% on straight-line code, so it silently flatters whichever side
has fewer array accesses.

`lake env leanc` also resolves to the **default** elan toolchain rather than the pinned one, and a
4.36 runtime against a 4.35 library fails at link time on a missing symbol rather than at run
time. Use `$(dirname $(elan which lean))/leanc`, or the explicit toolchain path.

#### Two ways a timer measures nothing, both met in one afternoon

`Bench.lean` (`lake exe bench`) times a design over a real workload, where `scripts/profile.sh`
times a module's elaboration. Both of these produced a *plausible* zero rather than an error:

- **`timed (pure e)` measures the wrapping.** `pure` stores `e` unevaluated, so the caller's first
  use pays the cost. A 64x16 frame reported 0.0 ms on every simulator inside a process that ran
  for 12.6 s. The tell was the per-tick figure **falling** as the frame grew -- a fixed overhead
  divided by a rising tick count. Force the result inside the window, and make the second clock
  reading depend on it so the match cannot be floated past it.
- **`let` is strict, so a timer opened after one is too late.** `let net := lowered m` lowers
  there and then, and a timer started afterwards reports 0.0 ms for an 11 ms lowering. `Sim` is in
  `Type 1` and cannot be returned through `IO`, so the timer cannot wrap the binding either:
  `lowerMs` builds the IR a second time inside the window and says so.

Both have the same shape as the "a failed build is a fast build" trap above: the number is small,
and small is what success looks like.

**And pin the process.** The host is two sockets and two NUMA nodes (`0-83,168-251` and
`84-167,252-335`) at 1500-3700 MHz. Unpinned, the *same binary* measured a `mesh 4 13` tick at
123 ms, 13 ms and 123 ms on three consecutive runs, while `shiftFifo` in those same runs held
7.85 us/stmt to three digits -- the swing tracks working-set size, which is what a NUMA miss looks
like. Under `taskset -c 12` the mesh figure was 123.3-125.7 ms across five runs. This is a
different effect from the queueing artifact above and needs a different remedy.

**And check the clock of the core you pin to.** On 2026-12-13 every core of socket 0 ran at
**400 MHz under load**, against 3.7 GHz on socket 1, read from `scaling_cur_freq` while a busy
loop held the core. `CircuitHdlTest/Riscv/PipeTick.lean` read 640 s on cores 12 and 20 and 102 s
on core 100 -- the same file, the same binary, and a stable figure on each side, which is what
made it look like a property of the module. Core 12 is on socket 0, so the 123 ms mesh tick above
may be this rather than NUMA; nothing recorded says what the clock was then. `scripts/profile.sh`
now spins a single pinned core for a second first and warns when it runs below half its rated
clock. Pin to a core it does not warn about, and say which core a figure came from.

Recorded figures in this file taken under `taskset -c 12` are internally comparable only if the
socket's clock did not move between them, and nothing checked that. Treat a large difference
between two of them with suspicion until both are re-measured on a core known to be at speed.

## Tests are compile-time, and a test is not a proof

A green build *is* a passing run. There is no runner. But the forms differ in what they buy:

| Form | What it is |
|---|---|
| `#guard e` | Runs `e` in the **interpreter**. A test. |
| `#guard_msgs in #eval e` | Pins output. A test, and readable documentation. |
| `theorem _ := rfl` / `by decide` | Kernel-checked proof. |
| `theorem _ := by native_decide` | Compiled; trusts the Lean compiler as well as the kernel. |
| `theorem _ := by bv_decide` | SAT over every input at a fixed width — **also compiler-trusted**. |

### Proof economics, measured

Do not try to kernel-reduce anything that evaluates a `Module`. `Module.transfer` on a two-value
stream **timed out at 4,000,000 heartbeats after 2m35s** under `rfl`. The same goal is instant
under `native_decide`, and 255 transfer runs take about five seconds. The association lists and
`Name` comparisons in `State` are what make it hopeless.

`bv_decide` is excellent for fixed-width `BitVec` facts and will prove things about real hardware
expressions — gray-code adjacency, flag correctness — in seconds. Two caveats:

- It cannot see through `.toNat`. Keep the statement in `BitVec` (`write - read = 4#3`, not
  `(write - read).toNat = 4`).
- Its LRAT certificate is checked by compiled code and asserted as a generated axiom
  (`..._native.bv_decide.ax_*`). It is *complete* at its width but not kernel-only.

**Check trust claims with `#print axioms` rather than asserting them.** `propext` and `Quot.sound`
alone means kernel-only; anything named `_native.*` means the compiler is trusted.

### One `#eval` beats twenty `#guard`s on a big design

**Every `#guard` is a separate evaluation, and a top-level `def` is not cached across commands.**
Measured on the 4x4 mesh: five `#guard`s touching one `lowered` definition cost 30s against 11s for
one, so each command pays the whole lowering again — about **4.8s**, against 0.25s for a simulated
tick. The first `CircuitHdlTest/Mesh.lean` was twenty assertions and took 204s, most of it
rebuilding the same IR.

So for anything expensive to construct, run the scenarios once inside a single `#eval` and pin a
*report* with `#guard_msgs` — the `../veir` form. Same file, 77s. Make each line name itself and
print the value it actually got, not `false`: a mutation then says which check it broke, which a
conjunction of twenty guards cannot.

## Elaboration traps

- **`autoImplicit` is on.** An identifier that does not resolve — including one that is `private`
  in another module — silently becomes an implicit argument. The error is then
  `expected type must not contain free variables`, not `unknown identifier`. If you see that, the
  real problem is usually a missing `export` or a typo.
- **Doc comments do not stack.** `/-- prose -/` immediately followed by `/-- info: … -/` is a
  parse error, and `#guard` cannot take a doc comment at all. Use `--` line comments for prose
  above a `#guard` or a `#guard_msgs`.
- **`Bool`-valued guards hide arithmetic from `omega`.** `if fifo.isFull then …` leaves `omega`
  stuck; guard on the `Nat` comparison (`if fifo.count < fifo.depth then …`) and relate the two
  with an `isFull_iff` simp lemma.

## Writing designs in `module!`

Things the surface syntax does *not* have, each of which has bitten:

- **The arithmetic is complete now.** `BinOp` is `add | sub | mul | divu | modu | and | or | xor`.
  `-` sits with `+` at 65, `*` `/` `%` at 70, as in Verilog. All of them lower to `comb` ops VeIR
  already interpreted, so nothing in `../veir` had to move for any of this. `+`, `-` and `*` wrap,
  and the two semantics agree on the wrap -- `0 - 1` is all ones and `200 * 3` is 88 at eight
  bits, under the evaluator *and* the netlist, checked directly rather than reasoned about.
  Designs used to write `+ (2 ^ w - 1)` for want of subtraction; `shiftFifo` no longer does, and
  its refinement theorems held across the change, which is what says the two spellings are the
  same hardware.
- **`BinOp.apply` returns `Option`**, because `/` and `%` are partial. It is `Option` rather than
  `Except EvalError` only because `EvalError` lives in `Width.lean`, which imports `Core.lean`;
  `Expr.eval` turns the `none` into `divideByZero` where the operator's symbol is in hand.
- **A zero divisor is the one thing `/` and `%` add to the divergence list, and it is the mildest
  entry on it.** CIRCT makes it *poison*; this evaluator has no poison and refuses. Both sides
  therefore fail -- the netlist because the bridge cannot decode poison -- where the array and
  memory divergences each produce a *wrong value* on one side. Nothing carries on with an invented
  number. Pinned in `CircuitHdlTest/Circt.lean`.
- **Signed operations are deliberately absent.** VeIR has `divs`, `mods`, `shrs` and the `slt`/
  `sle` predicates, but Verilog decides signedness from operand *declarations* and this language
  has no such notion, so a signed form would mean inventing syntax for a case no design here
  needs. `CmpOp` stays unsigned, matching Verilog's default for unsigned operands.
- **An array has a shape, and every index is checked against its own dimension.** `reg r[4][4] :
  8;` is sixteen registers addressed `r[i][j]`, and `rowMajorStrides` is the only place the
  layout is decided -- the offset, its inverse, the evaluator's dynamic fold and the lowering's
  address arithmetic all take their strides from there.

  Per-dimension is not the same as checking the total, and that is the whole point: `r[0][7]` on
  a 5x5 is offset 7, well inside the twenty-five elements and element `[1][2]`, so a bound on the
  array as a whole accepts it and returns a neighbour's value.

  **`r[i][j]` already meant bit `j` of element `i`** and still does on a one-dimensional array.
  One rule keeps both: an array of `n` dimensions consumes the first `n` indices and the rest
  apply to the result. Dispatch by declaration, as `a[i]` already does across array, memory and
  bit select.

  **A partial index is an array**, not a value: `r[1]` is the row, a *place*, so it copies
  (`assign s = r[1];`) and binds (`.d(r[1])`). Static only -- a computed prefix is a mux per
  element and a mux is neither writable nor bindable to an output. Binding a whole array is a
  **renaming**, where an element-by-element binding has to be materialised: the prefix composes,
  so the submodule's `d[sel]` is the parent's `r[1][sel]` and `instArrays` creates nothing.

  Carrying one index per dimension makes `Expr` a *nested* inductive, and that is what stopped
  `(asyncFifo d w).check` reducing by `rfl` -- the four theorems in `CircuitHdlTest/Fifo/Async.lean`
  are `native_decide` now. The search not to repeat is written up beside them.

- **`for` exists, and the index rule is semantic.** `memory m[depth] : dw;` is one `seq.firmem`,
  and memories stay one-dimensional because a `seq.firmem` has one linear address. **An expression that reads no signal is
  computed before the design runs**, in an index and in value position alike, which is the whole
  of the escaping story: the circuit language computes with *signals*, so an expression over none
  of them is just a number. `r[i + 1]` and `assign mx[n] = n / 4;` need no escape, and the latter
  would otherwise emit a divider whose operands are both literals.

  The rule used to be syntactic -- a numeral, a loop binder or an explicit `#(..)`, with
  `r[i + 1]` **rejected** -- on the grounds that deciding `+` by inspecting leaves was too
  implicit. That reasoning does not survive contact with a hardware `/`: there is no reading of
  `n / 4` over two literals that anyone wants. `asStaticTerm?` answers both questions at once,
  since "is this an index I can compute" and "is this an expression I can compute" are the same
  question asked in two places.

  One reading changed with it: `200 + 100` at eight bits used to build an adder and wrap to 44,
  and is now `Expr.lit 8 300`, which `Module.check` rejects -- matching what a bare `300` already
  did.
- **A call is `srcIdx(x, y, 0)`, Verilog-shaped.** Nothing else in an expression is an identifier
  followed by `(`, and a signal is never applied, so a call cannot be confused with one and a bare
  identifier keeps its `unknown signal 'x'` error. Its arguments are *circuit expressions*, so a
  nested call reads the same way -- `lnkIdx(x, y, opposite(d))` -- and an argument that reads a
  signal is an error naming the function rather than a fallback to hardware, since there is no
  hardware reading of `f(wire)` to fall back to.
- **A keyword reserves its token for the whole file.** Lean's token table is not scoped to a
  syntax category, which is why a memory is `memory` and not `mem` — `asyncFifo`'s memory is
  *called* `mem`, and the keyword would have made that name unspellable. `&"mem"` does not rescue
  it: the rule then sits in the same leading-identifier group as `ident ident ( .. ) ;`, which
  commits after two identifiers, so `mem m[4]` fails at the `[`. Both measured.
- **Two rules that parse the same text leave an ambiguity node neither pattern matches.** There is
  one `for`, in `circuit_stmt`; it reaches item position through `syntax circuit_stmt :
  circuit_item`. Adding a second rule for items made every `for` outside an `always` report
  "unsupported circuit item".
- **A `for` body is `circuit_item*`, so a loop can generate instances.** Inside an `always` a body
  item that is not a statement is rejected by name. An instance in a loop needs an indexed name
  (`meshRouteUnit r[k] (..)`), since two iterations sharing one would collide on every local the
  submodule has.
- **A binding may name an array element**, which is not a name: flattening maps it through
  `BindTarget`, so a read of the bound port becomes `Expr.elem` and a write `Stmt.setElem`. This
  is what makes a mesh expressible — sixteen instances each wired to a different slice of the same
  arrays.
- **A binding may also be an expression**, and that is resolved in `Module.ofItems` rather than in
  the macro, because the macro cannot see the submodule's port list: it knows neither the port's
  width nor whether it is an *input*. An expression-bound port simply keeps the local wire it
  would have had if nothing were bound to it, and `instConnections` drives that wire — so the
  width comes from the port for free. `meshSwitch` lost its `dstx`/`dsty` arrays to this and the
  settle count did not move: the same ten wires, named by the port instead of by hand.
- **An expression may only drive an input**, and `InstInfo.check` refuses otherwise. On an output
  the port keeps its wire, the submodule drives it, and the expression drives it too — two
  drivers, which nothing else here would report, because multiple combinational drivers are legal
  (`swapComb` relies on last-write-wins). `InstInfo` carries the input list for this one question.
- **An array port is an array.** `slave i[5] : axis fw` is five wires per field at the boundary
  and **one cell** inside, selected as `i[k].valid` -- the index between the port and the field,
  because an array of interface ports is an array of bundles. So `i[sel].valid` is an ordinary
  `Expr.select`: a port array and a `wire a[5]` are the same five wires selected the same way, and
  differ only in who drives them.

  It was `n` separate ports first, erased by the macro, and the cost was not abstract: a dynamic
  index was a macro error, `Module.check` had nothing to range-check an index against, and
  `meshSwitch` carried `wire ivalid[5]`/`wire idata[5]` and a copy loop purely to get a crossbar.

  `Module.inputs` is `List Port` -- the *declaration*. `Module.flatInputs` is the boundary, which
  is what `hw.module`, the harness and `ArcCheck` want. **`Port.wires` and `Port.signals` are the
  join and must stay in step**; see the `portPick` pin below.

- **An array port of a submodule is materialised, not renamed.** `Expr.rename` maps an array by
  *name*, so a dynamically-selected port array would have to land on one array in the parent --
  and a mesh switch's five inputs come from `lvalid[37]`, `[4]`, `[27]`, `[18]` and `inj[5]`, four
  scattered slots and a different array. So `instArrays` gives the instance a prefixed local array
  and `instConnections` ties each element to what it was bound to, which is the **first binding
  whose direction matters**: an input element is driven from its binding, an output drives into it.

  The copy a design used to write by hand did not disappear; it moved here. It costs nothing in
  the IR -- a combinational `setElem` is a scope rebinding -- and that was measured rather than
  assumed: neither the mesh's register count nor its operation count moved. Both are pinned in the
  `size` line of `CircuitHdlTest/Mesh.lean`, which is where to read the current pair. What it
  costs is `settleOrder.steps`, 1600 to 1920.

- **The binding key is a `PortRef`, and making it one was worth 43x.** `.i[2].valid` is
  `PortRef.elem \`i.valid 2`, because the macro has the base, the index and the field in hand.
  The first version flattened them into the boundary name `i.2.valid` and recovered
  `(array, index)` in the flattener by building the submodule's element table -- correct, and
  `whnf` rebuilt that table *per binding*, unfolding `grayOfW` 528,288 times against 12,192 now.
  `asyncFifo_singleClocked` went 5x over its heartbeat budget. It is the same lesson as the ports
  themselves: say what you mean rather than encoding it in a name for something else to parse.

  What remains is ~18% more reduction than a pair-typed port list (300,307 `List.rec` against
  353,992), which took those two symbolic-width `rfl` proofs from under the 200,000 default to
  250,000. They are set to 400,000, with the numbers written down beside them.

- **`if isEdge(x, y, d)` is the elaboration-time conditional**, where `if c` on a signal is a mux.
  One arm is built and the other does not exist. A **call** marks it, as well as the explicit
  `#(..)`: a Lean function in condition position can only be a `Bool`, where a hardware condition
  is one bit. Arithmetic is deliberately *not* a static condition even when it reads no signal, so
  `if 1 { .. }` stays a constant mux arm and the two readings never overlap.
- **An index that reads a signal is hardware however many loop binders it mentions.**
  `idata[own[j]]` selects by a value and `j` only says which register holds it; the rule that
  rejects `r[i + 1]` has to let that through, and at first it did not.
- **A loop bound is `term:max`**, so `for i < (depth - 1)` needs its parentheses. A plain `term`
  is greedy and takes the `{` that opens the body as a structure instance — the same trap that
  tightened `assign x : w = e`.
- Binary operands must match width **exactly**. Zero-extend by concatenation: `{(0 : n), wfire}`.
- A ternary `c ? t : f` does exist (precedence 20), and is usually clearer than nested `if`.
- **An `if` around a clocked block doubles what the clock analysis has to reduce.** `Stmt.targets`
  counts *both* branches, deliberately, so `if rst { .. } else { .. }` wrapping five assignments
  yields ten targets. That is free for a fixed-size design, but `asyncFifo_singleClocked` and
  `asyncFifo_noRaces` are `rfl` at a *symbolic* width, and wrapping both of `asyncFifo`'s blocks
  put them over the 200,000-heartbeat default. Resetting per assignment (`wbin = wrst ? 0 :
  wbnext`) keeps the target list flat and the proofs at their original cost. Prefer the ternary
  wherever a proof reduces through the block. `shiftFifo` used to keep its `if` because nothing
  there was proved for all sizes; now that its depth is a parameter it resets per assignment too.

Instances are flattened by `Module.ofItems`, so the width rules and the semantics never see one —
`InstInfo` survives only so bindings can be checked.

### One driver per signal

**A loose statement is a process of its own**, an `always_comb { .. }` block is one, an `always`
block is one, and so is each connection an instance's bindings need. `Module.checkDrivers` refuses
a signal two processes drive. Repeated assignment is legal only *within* a block -- blocking in
`always_comb`, last write wins in `always`. Loose statements used to be grouped into one process,
which made `assign a = 1; assign a = a + b;` legal at module level with blocking meaning.

- **The rule is per element**, by `Signal.overlaps`: SystemVerilog's longest static prefix.
  Coarsening it to per declaration reddens the mesh, both blurs, `CircuitHdlTest/Circt.lean` and
  eight `Syntax` checks -- measured. A dynamic-index write claims the whole array.
- **Of the 22 example designs only `riscvIssue` broke**, and every case was the accumulator
  idiom -- `luHit`, `casWait`, `fwdA/B`, `bypA/B` -- now in `always_comb` blocks, with
  `riscvIssueBent` following so `ssBent_ok_is_superscalar` stays `rfl`.
- **It found a real defect.** `loopInsts` in `CircuitHdlTest/Syntax.lean` bound three instances'
  outputs to one `z` and `Module.check` passed it; the last instance flattened silently won.
  `sharedOut` pins the refusal now.
- **The lowering's `mixedDrive` and `multiplyClocked` are reachable only through arrays now**,
  and `mixedDrive` only through a hand-built module. For a scalar the single-driver rule reports
  first. For an array that rule is per element while the lowering decides wire-or-register per
  declaration, so two elements written from two clocks pass `Module.check` and are refused by the
  lowering. One combinational element beside a clocked one would be the same story, except that
  the kind rule below refuses it whichever kind the array is declared. `mixedArrMod` and
  `twoClockArrMod` in `CircuitHdlTest/Circt.lean` keep both errors reachable; the first gets past
  the check only because it is written by hand and carries no `declared` stamps.
- **The check is pairwise over processes, not a `Std.HashMap`**, because a hash map does not
  reduce in the kernel and `Module.check` is what the "provable for all sizes" ambition targets.

### A `reg` is assigned in `always`, a `wire` in `assign` or `always_comb`

`reg` and `wire` used to build the same declaration. They are `Item.reg` and `Item.wire` now, and
`Module.checkKinds` refuses a `reg` assigned outside an `always` block and a `wire` assigned
inside one. Both lower identically -- the lowering still reads a signal's role off how it is
driven -- so the declaration is a constraint rather than a choice of hardware.

- **The kind travels on the process, not in the module's table.** `Process.declared` is stamped
  by the module that wrote the statements and renamed with the process when an instance is
  flattened. Checking a flattened process against the *parent's* table is wrong in both
  directions: a parent's `wire` bound to an instance's registered output is written by a clocked
  process after flattening, which is exactly how every mesh link is wired, and an instance's own
  violation would vanish because the parent never declared `u.r`. Measured: making the check
  look kinds up in `m.kinds` instead of the stamps reddens `countWire` and `hostsBad` in
  `CircuitHdlTest/Syntax.lean`.
- **An output the body does not redeclare is a `wire`.** So an output a clocked block drives is
  redeclared `reg`, as `counter`'s `q` already was. `Item.kinds` lets a redeclaration replace the
  default rather than sit beside it.
- **A port connection is not a clocked assignment**, so an instance output bound to a parent
  `reg` is `regBoundToOutput` in `InstInfo.check`. That is the one place the rule is about the
  parent's table, and it is checked separately because the connection process carries no stamp
  for the parent's target. Turning it off reddens `countReg` alone.
- **An input is written by nothing inside its module**, and that was already enforced on every
  route before it was asked for: `Stmt.check` refuses an assignment, element write, dynamic write
  or array copy into an input, and since a binding becomes a connection process when flattened,
  an instance output bound to an input was refused as well -- as `assignToInput`, naming neither
  the instance nor the port. Probed over scalars, array elements, bundle fields both `fwd` and
  `rev`, and port-array elements. `outputBoundToInput` now reports it at the binding, and
  `intoInput` and `intoRev` in `CircuitHdlTest/Syntax.lean` redden without it.
- **Of the 22 example designs only `swapComb` broke**, declaring `reg a` for a signal that is
  never clocked -- Verilog-2001's `output reg` for an `always @*`, the very conflation the rule
  exists for. It is two `wire`s in one `always_comb` now.
- **A hand-built `Module` with no stamps is not kind-checked at all**, since `declared` defaults
  to `[]`. Everything `module!` builds is stamped; the reference modules in
  `CircuitHdlTest/Syntax.lean` carry stamps by hand so that `rfl` against the macro holds.

### `assign` is the module-level spelling

Inside `always` and `always_comb` an assignment is `x = e;`, and `assign` exists only at module
level, where it marks a continuous assignment -- a process of its own. Each spelling is refused
where the other belongs, by `wrongSpelling` in `CircuitHdl/Syntax.lean`, and
`SymCtx.inBlock` is what says which side of a block a statement is on.

**The bare forms are lowered by rebuilding the `assign` syntax and calling `elabAssign`**, so the
two spellings share one elaboration and cannot drift apart; there are four bare rules (scalar,
indexed, field of an indexed bundle, width-ascribed) matching the four `assign` rules. Every block
in the repository, Lean and Markdown, was rewritten mechanically: 331 statements in about thirty
files.

**A hardware `if` is refused outside a block as well**, and a module-level choice is a ternary.
The refusal sits in `elabAssign`'s `if` case, which only the hardware form reaches: `mkStmtList`
and `mkItemList` take `if #(..)` and `if f(..)` first, so the generate-time conditional stays legal
at module level. No design in the repository used a module-level hardware `if`, found by a
brace-matching scan rather than assumed. `ifOutside` in `CircuitHdlTest/Syntax.lean` pins the
refusal and reddens when it is disabled; `ifTernary` against `ifComb` checks the two remaining
spellings agree on all eight inputs.

## Settling is a least fixed point over the combinational blocks

At the start of every settle each **wire** is ⊥; registers, inputs and memories keep their values.
The combinational blocks -- an `always_comb`, a loose `assign`, an instance connection -- run
repeatedly, each as a unit with blocking assignment inside, until nothing changes. The lattice is
flat and every operator **strict**: a statement reading a ⊥ leaves its targets ⊥, an `if` on a ⊥
condition leaves both arms' targets ⊥. A value computed in a settle never changes, and a wire still
⊥ at the end is `undefinedAfterSettle`. `Module.settle` in `CircuitHdl/Semantics.lean` is that,
and it is the specification.

**Two blocks reading each other's outputs is legal**, and is what the iteration is for: a handshake
drives `valid` one way and `ready` the other. What cannot settle is a *wire* depending on itself.
**The visiting order is an optimisation**: blocks are grouped into the strongly connected
components of "B reads what A writes" and visited in topological order, ties broken by source
order as `SettleOrder.of` breaks them, so only a cyclic component iterates. `Module.settlePasses`
reports how many passes each one took, and `CircuitHdlTest/CombGraph.lean` pins 2 for a handshake
and 3 for a three-block ring whose dependencies run against source order.

**`Module.check` refuses the three ways a wire stays ⊥**, from a per-block dependency summary in
`CircuitHdl/CombGraph.lean` -- which output depends on which input, following the block's blocking
assignments:

- **a loop**, reported as its path (`combinational loop: p -> q -> p`);
- **a latch**, a wire some path through its block does not assign;
- **an undriven wire**, read or declared, element by element for an array.

Two further refusals keep the single pass in step with the fixed point rather than keeping a wire
defined. **A read after a write on some paths only** -- `if c { s = 1; } y = s; s = 2;` -- sees
the conditional write when `c` is high and the final `s = 2` when it is low; the fixed point
computes that mixture and no statement order does, so the netlist read 0 where the reference read
2. And **a memory written outside an `always` block** is refused by the check in the lowering's
words, since a store persists past the settle that made it.

The sorter and the settle plan read the block the same way the check does, and all three were
found out of step by review, each with a measured disagreement:

- **Coverage is by what earlier writes assign on every path, together.** `a[0] = 0; a[1] = 1;
  y = a[i]; a[0] = 2;` read 0 in the reference and 2 compiled, since neither element write
  covered `a[i]` alone and the read was made to wait for `a[0] = 2`.
- **An `if` is ordered by what its arms read from outside the arm**, `Stmt.extUses`. Counting an
  arm's read of its own earlier write made `if c { a = x; y = a; } else { .. }` its own
  predecessor, accepted by the check and refused as a loop compiled.
- **The settle plan orders a block after everything it reads**, including a read whose result is
  overwritten: `y = x / z; y = 0;` still divides. Ordering by final-value dependencies alone made
  the reference report success or `divideByZero` according to source order.

**`a = b; a[0] = 0; a[1] = 1;` beside `assign b = a;` is refused as a loop, deliberately.** The
fixed point settles it, because `a = b` reads a ⊥ `b` and is skipped; a single pass cannot, since
`a = b` precedes the element writes and needs `b`, which needs `a` after them. `copyThenElems` in
`CircuitHdlTest/CombGraph.lean` pins the refusal.

With those refused, one pass in `Module.settleOrder` reaches the fixed point, which is what the
compiled evaluator and the lowering each do. They track no ⊥, so this is the claim their agreement
with `Module.settle` rests on, and both also refuse a non-empty `settleOrder.unresolved` in case the
sort and the check ever disagree about what a loop is.

Things that cost time or would have:

- **No example design has a cyclic component**, measured over all of them, so every block in every
  design runs exactly once and every design settles in one pass. The iteration is reached only by
  the purpose-built tests.
- **A `reg` a combinational block assigns is a wire** for this purpose, whatever it is declared.
  `Module.heldNames` takes the declaration only for a `reg` nothing assigns, which keeps its
  power-up value. Taking the declaration at its word made the hand-built modules in
  `CircuitHdlTest/SettleOrder.lean` -- `Item.reg` for a combinational signal -- silently untracked.
- **The mesh had 48 undriven wires per extent-4 instance of three arrays**: the dead stubs for
  directions that lead to a neighbour, which nothing reads or drives. They would be ⊥, so they are
  tied off now, and `settleOrder.steps` went 1920 to 2064. The lowered size did not move.
- **A group of writes can cover a read.** `r[0] = 0; r[1] = 0; r[i] = d;` holds every element, so
  the dynamic write's hold depends on the earlier writes and not on `r` from outside. Checking one
  write at a time reported that block as the loop `r[0] -> r[0]`.
- **A combinational memory write is not a wire.** The dependency summary treats a `store` as
  holding the memory's other words, which is a self-dependency, so memories are excluded from the
  loop graph; the lowering refuses such a write on its own account.
- **An unbound instance input is an undriven wire.** `okElem` in `CircuitHdlTest/Syntax.lean`
  bound one port of five and now ties the rest off.

**What it costs.** `Module.check` on `mesh 4 13` spends about 140 ms on the three rules, after
indexing the targets by name in a `NameMap` -- a balanced tree, not the `Std.HashMap` this file
keeps out of `check`. With list scans it was 1.2 s. Per tick, pinned under `taskset -c 12`, both
paths bound once:

| design | single pass | fixed point | |
|---|---|---|---|
| `shiftFifo 4 8` | 108 us | 119 us | 1.10x |
| `mesh 2 5` | 18.4 ms | 19.3 ms | 1.05x |
| `riscvPipelined` | 8.67 ms | 9.21 ms | 1.06x |
| `mesh 4 13` | 214 ms | 252 ms | 1.18x |

The mesh read 283 ms on a first run and 252 ms on a second, against 215 ms and 214 ms for the
single pass; quote the pair, not one figure.

Mutations, each run:

- **A skipped statement leaving its targets as they were** falsifies `twiceInCycle` alone, and as a
  wrong answer rather than an error: the first pass ends with everything defined and the
  iteration stops with `s = 1`, where 3 is right. The monotonicity check never sees it. Removing
  the early exit as well makes the settle report `nonMonotone 's'`, which is the evidence that
  check can fire at all.
- **Non-strict operators** -- every read counted as defined -- falsifies ten pins across
  `CombGraph`, `SettleOrder` and `Semantics`.
- **An `if` contributing no dependency on its condition** falsifies `condLoop`'s check line alone.
- **`Module.checkComb` accepting everything** falsifies the check pins and the `compile`/`check`
  verdicts in `CircuitHdlTest/Plan.lean`, and leaves every settle pin standing.

## Combinational order, and the loop that used to hide in it

`CircuitHdl/SettleOrder.lean` sorts a module's combinational statements into dependency order, and
the compiled evaluator and `Module.toVeir` walk that order rather than source order.
`Module.settle` walked it too until it became the fixed point above. Before it existed, source
order *was* the order, which is right exactly when the designer happened to write the datapath
front to back. Every design here did, so nothing noticed for a long time.

`mesh` is the first design for which **no source order exists**, and the reason generalises: a
switch drives `oJ.valid` downstream and reads `oJ.ready` back upstream, so for any two adjacent
switches each must come before the other. The unit of ordering was the *process*, and a flattened
instance is one process. Sorting at statement granularity fixes it.

The failure was invisible from inside either semantics, which is the part worth remembering. Under
the fixed point the first row is a ⊥ and an error, but the lowering's is unchanged:

| | undriven read returned | looks like |
|---|---|---|
| `Module.settle` | the **previous** value | works, everything a tick late |
| `Module.toVeir` | a **constant zero** (`lookupVal`'s fallback) | a disconnected wire |

So the mesh "worked" under the evaluator while the lowering produced hardware in which no flit was
ever acknowledged. Reverting `SettleOrder.of` to the identity reddens three of the mesh scenarios
(`corner-SW` delivers nothing, `contend` and `wormhole` each lose a packet) and eight checks in
`CircuitHdlTest/SettleOrder.lean` — measured, not assumed.

### The one array result that is kernel-proved

`CircuitHdl/SelectChain.lean` proves `Expr.select` equal to the mux chain over `Expr.elem`, at
every width, depth and in-range address, and `selectChain_out_of_range` proves the chain falls
through to element 0 where the read raises. `#print axioms` shows `propext`, `Classical.choice`
and `Quot.sound` and nothing else — no `native_decide`, so this sits with the mesh deadlock
theorem rather than with the refinement results.

**It is a theorem about a model of the lowering, not about the lowering.** `Circt.selectChain`
builds operations in a monad; nothing proves that it builds *this* shape, and if the two drift
the theorem stays true and stops describing anything that would be built.
`CircuitHdlTest/SelectChain.lean` closes that by running both and comparing, with a chain missing
its last arm as the control. If you change either shape, that file is what notices.

Two things the proof needed that are worth knowing before attempting another one here:

- **`Expr.eval` does not reduce by `rfl` at a symbolic width.** It is `do` notation over `Except`
  and its width checks are `dite`s, so `Nat.decEq w w` is stuck whenever `w` is not a literal.
  `SelectChain.lean` carries `bind_ok` and `Value.atWidth_mk` for exactly this, and the second is
  stated over the *constructor* because `simp` will not match a literal width against `v.width`.
- **`operands` in `Semantics.lean` is public for this reason**, not by oversight. A `private`
  definition one module away is worse than inconvenient under `autoImplicit`: the identifier
  silently becomes an implicit argument, and the error arrives as "expected type must not contain
  free variables".

### The unit of dependency is a `Signal`, not a `Name`

`Stmt.targets` and `Stmt.uses` return `Signal` — `sig x`, `elem a i`, or `whole a` for an access
whose index is a value. `Signal.overlaps` says which pairs touch, and `SettleOrder.of` counts
drivers through it rather than by hashing a name.

**An array that is one vertex in that graph is not merely conservative, it is wrong.** Weakening
`overlaps` so two elements of one array always meet — the granularity an array would have as a
single name — does *not* report a loop. It silently returns a bad order: the two-statement
`crossed` in `CircuitHdlTest/SettleOrder.lean` comes back scheduled `a[1], o, a[0]`, so `a[1]`
reads `a[0]` before anything drives it, and the module settles to `[42, 0]` instead of
`[42, 42]`. At the same time `arrLoop`, which has a real cycle, comes back with `unresolved = []`.
Too coarse breaks correct designs and blinds the loop detector at once. Measured, not assumed.

`Clocks.lean` still asks its questions by name (`Module.driversOf`, `singleClocked`), because a
clock domain is a property of the declaration: an array written from two domains is the race a
memory would be, whichever elements each one touches.

### A signal driven twice needs an edge that carries no value

`SettleOrder.of` orders by one rule -- a statement reading a signal waits for every statement
driving it -- which is right at one driver and wrong at several, since a signal written twice has
only the sequential meaning blocking assignment gives it. `for` is unrolled by the elaborator and
`Stmt` has no loop constructor, so a loop with a carried variable is where a design meets that:

```
always_comb {
  s = 0;
  for i < 2 { s = s + v[i]; }
}
```

**Only inside one block, now.** A signal has exactly one driving process and a loose statement is
a process of its own, so the same two lines written loose are refused by `Module.check`. The sort
still sees a block's statements one at a time, interleaved with the continuous assignments around
them, which is why everything below still applies -- to the inside of a block.

Each of the three drivers waited for the other two, nothing was ever ready, and `unresolved` came
back `[sig s]` -- a cycle in a design that has none. **The answer was still right**, the fallback
for a reported cycle being source order, so what was wrong was the report.

Two changes fix it, and both halves are needed:

- **write-after-write edges**, so the drivers of a signal keep their source order. Nothing flows
  along such an edge; it exists so last-write-wins means what it says;
- **a statement that drives what it reads takes no read edge for it.** The write-after-write chain
  from the previous driver is the dependency it actually has. At one driver `driving u - own` was
  already zero, so `x = x | y`, the mesh and every other design are untouched -- verified by
  checksumming the emitted order of thirteen designs either side, which is identical.

**The sharper case is a wrong answer, not a false cycle**, and it is what the edges are really
for. In `assign s = t; assign s = 1; assign t = i;` the later write waits for nothing and the
earlier one waits for `t`, so without an edge between them the sort runs `s = 1` first and lets
`s = t` land on top. Measured: `y` is 5 without the edges and 1 with them, `unresolved` empty both
times, and blocking assignment says 1. `lateWrite` in `CircuitHdlTest/SettleOrder.lean`.

**A reader between two writes sees the one before it**, which it did not until the block boundary
reached the sort. `SettleOrder.of` takes the blocks rather than a flat list, and a read in a block
with an earlier write covering it binds to the earlier writes and makes every later write in the
block wait for it -- a write-after-read edge. Any other read waits for every writer and sees the
final value, which keeps `reversed` a one-pass design. A statement writing what it reads with
nothing earlier in its block then waits for itself, and is the loop it always was.

Two mutations of that, each measured, falsify `between`'s order pin and its compiled value in
`CircuitHdlTest/SettleOrder.lean`: making every read wait for every writer again, and keeping the
binding while dropping the write-after-read edges. The second is visible only because the read
also waits for a signal driven after the block; without one the lowest-numbered tie-break runs the
read first by luck. The emitted order of eighteen designs is identical either side of the change.

#### The graph is built once, and the count comes from it

Kahn's algorithm tests `indeg = 0`, and the increment and the decrement used to decide
independently what an edge was -- a tally on one side, a rescan of the reader index on the other.
When those disagree the failure is quiet: a count left too high is a cycle that is not there, and
one left too low schedules a statement before its driver. This file carried exactly that bug once,
in the reader index, and `unresolved` stayed empty through it.

So `preds` and `succs` are built once and `indeg` is `preds.map (·.size)` -- derived from the
edges rather than restated beside them, with an edge recorded once however many signals justify
it. Adding a second kind of edge is what forced the issue: two kinds times two places is four
chances to disagree.

It is also **faster**, which was not the reason for it. The old decrement rescanned
`readers[name]` and re-tested every use on each completion, where the new one walks a successor
list. Pinned under `taskset -c 12`, the sort alone, three repeats, best of five iterations:

| | statements | tally | explicit edges |
|---|---|---|---|
| `riscv` | 70 | 13 ms | 7 ms |
| `mesh 2 5` | 492 | 423 ms | 310 ms |
| `mesh 4 13` | 1920 | 2520 ms | 2015 ms |

Unpinned, the same `mesh 4 13` figure came out 270 ms once and 2509 ms minutes later on an
unchanged binary -- the NUMA swing the benchmarking section describes, met again. Pin the process
before quoting any of these.

### A genuine loop is refused

`SettleOrder.unresolved` names the signals no order could drive before they were read. It is empty
for every design here except `swapComb`, which is not a swap: `a = b; b = a` in one block assigns
`b` its own value. `Module.check` refuses it as `b -> b`, before the sort is consulted, and the
lowering and the compiled evaluator refuse a non-empty `unresolved` behind that.
`CircuitHdlTest/SettleOrder.lean` builds two- and three-statement loops, and
`CircuitHdlTest/CombGraph.lean` loops between blocks and through an `if` condition.

**Two combinational modules facing each other is a loop even when each is obviously fine.** The
first `meshSwitch` was combinational end to end: `oJ.data` a mux over the input flits, `iK.ready`
an OR over the output readies. Both are reasonable in isolation and the switch simulated
correctly on its own. In a mesh it closed a cycle in *both* directions at once —
`(mesh 4 13).settleOrder.unresolved` had **672** signals. The fix is the one real routers use: each
output carries a one-flit register, so every path between two switches is register to register.
That took `mesh 4 13` from 160 to **320 `seq.firreg`s** and about 7200 lowered operations.
The buffer deliberately does not bypass, which caps a link at one flit every two cycles and is
what keeps `iK.ready` free of any `oJ.ready` term. Bypassing reintroduces the backward loop.

## The compiled evaluator

`CircuitHdl/Plan.lean` is a second implementation of `CircuitHdl/Semantics.lean`: `compile`
resolves every `Name` to an integer slot and every width to a mask, and `Plan.run` executes that
over one flat `Array Nat`. `Module.fastSim` is it as a `Sim`, beside `Module.sim` and `lowered`.
**`Semantics.lean` remains the specification** -- it is what the refinement results are stated
against and what a proof would reduce through -- and nothing has switched to the compiled path
yet.

Per tick, pinned, both `Sim`s bound once. Every design here holds a few dozen scalars, which is
the shape where reading a whole state is cheap; `blur` below is the shape where it is not:

| design | statements | `Module.sim` | `Module.fastSim` | |
|---|---|---|---|---|
| `shiftFifo 4 8` | 6 | 0.106 ms | 0.027 | 3.9x |
| `asyncFifo 4 8` | 13 | 0.154 | 0.051 | 3.0x |
| `mesh 2 5` | 492 | 17.5 | 1.03 | 17x |
| `mesh 4 13` | 1920 | 272 | 4.50 | 60x |

These were measured when `Module.sim` was a single pass. The fixed point costs it between 1.05x and
1.18x on top -- see the settling section -- and the mesh now carries 2064 statements, not 1920.

**The gain scales with declarations, not with ticks**, because what it removes is a list walk per
access: `State.get?` is a `List.lookup` and `State.setCell` a `List.map` over the whole state.
Measured directly -- `shiftFifo 4` and `shiftFifo 16` cost the same per statement to three digits
while holding 16 against 28 values, so it is the number of *declarations* that matters.

### A testbench reaches a design only through its inputs

`checkDriven` in `CircuitHdl/Semantics.lean` refuses a driven name that is not an input port, and
`Module.step`, `Module.sim`, `Plan.simOf` and `VeirBridge.sim` all call it before applying
anything. **Before it every simulator was a backdoor**: each applies the inputs by writing them
into its state, so a testbench could set a register or a wire. The netlist bridge was the least
obvious -- `decode` reads registers back out of the state the inputs were applied to, so driving
a register name set the `seq.firreg`.

- **Two tests depended on it**, both on the swaps. `CircuitHdlTest/Plan.lean` loaded `swapSeq`
  and `swapComb` by driving `a` and `b`. Once that was refused both evaluators failed alike, and
  `agrees` reported `ok` -- a refusal on each side reads as agreement. The mismatch control below
  it went the same way, to `mismatch: ok`. Both run the chain pair through `x` now, and the swap
  entries run from power-up.
- `CircuitHdlTest/Semantics.lean` still loads the swaps by building a state with
  `initState.apply`, which is not a testbench drive and is not refused. It is the only way to
  give `swapSeq` anything to swap, and the file says so.
- Disabling the check reddens the refusal pins in `CircuitHdlTest/Semantics.lean` and
  `CircuitHdlTest/Circt.lean`; nothing else in the suite drove a non-input.

### Order within a block, and `swapComb`

`chainSeq` and `chainComb` in `CircuitHdl/Examples/Swap.lean` are the blocking/non-blocking
contrast without the swaps' defects, and `CircuitHdlTest/Semantics.lean` runs each with its
statements reversed. Measured:

- `always`: reversing changes nothing.
- `always_comb` with no cycle: reversing changes nothing. `b = a` reads the block's own `a` from
  the previous pass, so the reversed block takes two passes and settles to the same values.
  Run once in source order, the reversed `chainComb` gives **exactly `chainSeq`'s trace** -- `b`
  lags `x` by one tick -- which is what Verilog's textual blocking order would do. That is a real
  divergence from SystemVerilog, and the one a lint calls read-before-write.
- `always_comb` around a cycle: `swapComb` and its reversal are both refused, and both settle to
  `undefinedAfterSettle`.

**The lowering and the evaluator used to disagree on `swapComb`**: the lowering read `b` before
anything defined it and emitted two constant zeros, and the evaluator settled to whatever `b`
held. Neither runs now.

### `Sim` carries its own state representation

A simulator holds its state the way its engine wants -- an association list for `Module.sim`, a
flat `Array Nat` for `Module.fastSim`, a netlist state for the VeIR bridge -- and a testbench
reads one only through `query : Rep → Query`. Nothing outside a simulator names a representation,
so converting between them never arises.

**A boundary cost is a ratio against the work it wraps, not a constant**, and that is the whole
reason for the shape. Reading or rebuilding a whole state is `O(state words)`, where a memory
contributes one word per element. At the mesh's shape -- 1920 statements against a state that is
mostly scalars -- that is a few percent of a settle. At the blur's -- 74 statements against two
memories of the image width -- it would be most of a frame.

`Module.fastSim` per tick on `blur`, pinned, median of 5:

| imgW | 4 | 16 | 64 | 128 | 256 | 512 |
|---|---|---|---|---|---|---|
| us/tick | 115 | 121 | 118 | 121 | 126 | 132 |

**Flat in the image size**, which is the thing to re-check after touching `Plan.simOf`: the
interpreter underneath is flat, so any growth with `imgW` is a whole-state read that has crept
back onto the per-tick path. A 320x240 frame is 9.9 s at 129 us/tick.

For scale, xezim -- a production SystemVerilog bytecode interpreter in Rust, driven over the same
frame through firtool-generated Verilog -- runs it in 10.2 s. Two caveats, both in xezim's favour:
it is four-state and event-driven where this is two-state and cycle-based, and its testbench is
itself interpreted, which measured at about a third of its time.

What the interface costs in care:

- **`Rep : Type` is a field**, so `Sim` is in `Type 1` and nothing else in the package is. That is
  checked rather than assumed: `native_decide` evaluates through it, `#print axioms` is unchanged
  (`propext`, `Classical.choice`, `Quot.sound`, one `_native.*`), `decide` reduces, and the
  `Module → Sim` coercion still fires. Spike it again before any similar move.
- **`Query` is a `def`, not an `abbrev`.** An `abbrev` reduces to a function type and `q.valueOf?`
  then looks for `Function.valueOf?`.
- **The driven inputs are a `List (Name × Cell)`, not a `Rep`.** An input vector is partial --
  "drive these three signals" -- where a state is total, and a flat array cannot say "absent"
  without a mask. Building one per tick would put the `O(state words)` cost back, on the input
  side.
- **Failure lives in the state**, reachable through `error`, and is sticky: a simulator returns a
  failed state unchanged, so a dead run costs a branch a tick.
- **`Layout.writeBack` has no caller.** It rebuilds a whole `State` from the array, which nothing
  on the execution path needs -- `Layout.cellAt` answers one name instead. It survives because the
  equivalence proof's plan names it, and because `CircuitHdlTest/Plan.lean` still explains the
  width-narrowing trap in its terms. Do not read it as part of how a design runs.

**A verdict has to consult `error`.** A failed state answers `none` to every query, which is also
what an abstraction function says when it cannot read a signal, so the two are told apart only by
asking. `refinesAlong` checks `m.ok` alongside the abstraction, and `failsAfter` in
`CircuitHdlTest/FifoHarness.lean` injects a failure at a chosen tick so that
`shift_failure_is_not_vacuous` requires `false` from a broken run. Its partner,
`shift_failure_control_is_tight`, places the same failure past the end of every schedule and
requires `true`, so the wrapper is not what reddens the first.

### Generating Lean source was tried and is not worth it

The obvious alternative is to emit a `def` of straight-line `let`s per design. Measured against
the interpreter over identical expression trees at mesh shape, it wins -- 0.247 us/stmt against
0.382 at 1920 statements, and 3x at 492 -- and then costs about **73 ms per statement** of
elaboration, 143 s for a design the size of `mesh 4 13`. A mesh test runs a few hundred ticks and
the break-even is around a million. It also cannot carry a theorem: "this emitted `Syntax` denotes
the same function as `m.settle`" is not statable inside Lean without a deep embedding of Lean's
own term language.

Two sub-results worth not re-deriving. A naive emitter that gives every expression node its own
slot and its own array write is *slower* than the interpreter and takes **19m58s** to compile at
mesh scale; chunking the output into bounded-depth definitions (16 statements each) takes that to
143 s and makes it linear, and keeping intermediates as Lean locals is what makes it faster at
all. And the element type decides the rest: `Array UInt64` boxes every element so each write
allocates, `Array Nat` stores small values as tagged immediates. That is 0.38 against 0.53 us/stmt
on the generated arm, and it is why the state is `Nat`.

### Things that bit

- **`Nat` subtraction truncates at zero where `BitVec` wraps**, so `sub` is `a + (2^w - b)` masked
  and never `a - b`. No design in `Examples` reaches the wrapping case -- `shiftFifo`'s
  `count - (rfire ? 1 : 0)` has `rfire` implying `count != 0` -- so a mutation run found this
  green and `planWrap` in `CircuitHdlTest/Plan.lean` exists for it.
- **Reading a slot narrows it to its declared width, which hides too-wide intermediates.**
  `Layout.valueAt` masks, so an operator that drops its own mask is invisible wherever the result
  is *stored* at the width that would have masked it anyway -- which is almost everywhere. Three
  of the six initially-green mutations were this. A probe has to put the value somewhere it
  survives: a comparison, or a wider result.
- **`BitVec.ofNat` recomputes `2 ^ w` on every call**, and at a width read from a declaration the
  compiler cannot fold it. Converting a whole mesh state cost 2.1 ms that way, more than the
  settle it accompanied, which is why `Layout.valueAt` takes the modulus as an argument and its
  callers hoist it out of their loops. It looks free when measured at a literal width, which is
  exactly how not to measure it.
- **Flattening expression trees into a contiguous op array is slower, not faster.** 0.418 us/stmt
  against 0.382: it trades 1920 array writes for 12193 and keeps the dispatch. What dominates the
  interpreter is one unpredictable indirect jump -- the jump table the `PExpr.eval` match compiles
  to -- plus one call, per node.

### How far the equivalence proof got

**The arithmetic is proved, by the kernel, at every width.** `BinOp.applyNat_eq`,
`CmpOp.applyNat_eq`, `ShiftOp.applyNat_eq`, `not_eq`, `concat_eq` and `slice_eq` say that each
`Nat` form computes the `toNat` of the `BitVec` one, so every arithmetic step `PExpr.eval` takes
is covered. `#print axioms` shows `propext`, `Classical.choice` and `Quot.sound` and nothing else,
pinned in `CircuitHdlTest/Plan.lean`. That layer is worth having on its own: the operator a test
cannot be relied on to catch is `sub`, since no design reaches its wrapping case, and a theorem
does not depend on finding a scenario that does.

**`Plan.run (compile m) = m.settle` is not proved**, so `CircuitHdlTest/Plan.lean` remains the
reason to believe the rest of the compiled path. Fifteen mutations are listed in its header;
fourteen are red and the fifteenth is expected green and says why.

What the attempt established, written up at length beside `Plan.simOf`:

- The statement that works carries the value and its width in one equation, which is what forces
  the **errors** to agree as well. A weaker statement loses that half.
- The `Conforms` hypothesis needs shapes as well as values, because `Expr.eval` refuses to read a
  memory as a scalar where a compiled slot read cannot.
- `Expr` nests `List Expr`, so the induction is `Expr.rec` with `motive_2` given explicitly. The
  `var` and `lit` cases go through.
- Taking `Expr.compile`'s `do` block apart inside each case does not scale. Characterise `compile`
  once per constructor instead.
- **`encode` should be rewritten as a fold before anything tries to prove it.** It is a `for` loop
  over `Array.set!`, which needs a loop invariant where a structural recursion would reduce.

The induction is tractable for a reason worth knowing: **no execution path in `Semantics.lean`
ever adds a name to the state or changes a value's width** -- `setChecked` and `setMem` both error
rather than extend -- so the slot layout is preserved by construction. The top-level theorem will
carry `m.check = .ok ()` as a hypothesis, because `compile` refuses a width mismatch eagerly where
`Module.settle` fails only if the statement is reached.

## Known blocker

`∀ depth dw h, (asyncFifo depth dw h).check = .ok ()` is **not** provable with current tactics,
and the reason is written up at the end of `CircuitHdlTest/Fifo/Async.lean`: `rfl` sticks on
`expectWidth` at a symbolic `Nat`, and `simp` will not evaluate `Name` equality inside a `match`
scrutinee. The fix is to make `Module.check` take an environment rather than compute one. Any
ambition to prove things about designs *for all sizes* runs into this first.

## The CIRCT backend

`CircuitHdl/Circt.lean` builds VeIR IR **directly**, operation by operation, with
`Veir.WfRewriter.createOp!` — the builder VeIR's own MLIR parser uses. It used to serialise to
MLIR text and hand that to the parser; that meant this package owned a copy of MLIR's syntax
alongside the one VeIR maintains. `Module.toMlir` is still there and is now `Veir.Printer` applied
to the result, so text is a *view* of the IR rather than the route to it (and is therefore `IO`).

Things that cost time to get right:

- **`createOp!` decides its in-bounds side conditions at run time** and returns an `Option`, so
  building IR is a loop and not a proof. The `WfRewriter.*!` variants are the ones to reach for.
- **Register feedback forces the construction order.** `hw.module` is a graph region and the
  lowering uses that: the logic computing a register's input refers to the register's own output.
  `createOp!` will not take an operand that does not exist yet, so every `seq.firreg` is created
  *first* with a placeholder `hw.constant`, the body is then built with
  `InsertPoint.before firstFirreg` so the printed order still reads body → registers →
  `hw.output`, and the placeholders are patched out with `replaceOperand!` and erased. A
  placeholder left unpatched is well-formed IR that the verifier will not complain about, which
  is why `toVeir` counts the patches.
- **`hw.constant` normalisation.** `IntegerAttr` holds the bits as MLIR reads them back, and the
  reading depends on the type: **unsigned at a signless `i1`**, signed at anything wider. So 1 at
  `i1` is `1` and 255 at `i8` is `-1`. Get it wrong and the verifier says
  `value -1 is not normalized for i1`.
- VeIR carries dialect enums as plain integers (`comb.icmp` predicate, `seq.firmem` `ruw`/`wuw`).
  This matches what CIRCT itself prints in generic form; it is not a divergence.
- `seq.firmem.read_port` takes **no** `operandSegmentSizes` — its one optional operand is last, so
  MLIR infers it, and real CIRCT rejects the attribute if present. `write_port` and
  `read_write_port` do take them. VeIR's `Seq.propertiesOf` already encodes this.

### The lowered form has its own semantics, and four layers check it

A refinement theorem about a design is a theorem about `CircuitHdl/Semantics.lean` and about
nothing that would be built. Three things close that gap, and they overlap less than they look:

| Where | What it compares | Trust |
|---|---|---|
| `CircuitHdlTest/Fifo/{Shift,Async}.lean`, final sections | the same refinement checks re-run on `lowered design` | `native_decide`, bounded by schedule |
| `CircuitHdlTest/RegFile.lean` | one scenario on both semantics, compared directly | `native_decide`, one scenario |
| `#guard_msgs` in `CircuitHdlTest/Circt.lean` | what `Veir.Printer` makes of the built IR | kernel |
| `scripts/arccheck.sh` | the **emitted MLIR** under `arcilator` vs `Veir.Netlist` | external, not a theorem |

The harness in `CircuitHdlTest/FifoHarness.lean` drives a `Sim`, not a `Module`, which is what
lets one check serve both semantics. `Module` coerces to `Sim`; `lowered m` builds the IR and
wraps `Veir.Netlist` around it.

All four rows ask whether the lowering preserves the evaluator's behaviour. None asks whether the
*models* say anything beyond what this language produces, since every design they compare was
built by `Circt.lean`. `CircuitHdlTest/Fifo/Firrtl.lean` is where that question is put, and it is
a different one -- see "A FIFO the package did not write".

**The first layer has now paid for itself twice over, on the mesh.** The `agree` line of
`CircuitHdlTest/Mesh.lean` runs one scenario on both and is the only check in the package that
compares them directly rather than running the same assertion against each. It is worth keeping
for a design of this size: the two semantics' failure modes for an unordered combinational read
are a stale value and a constant zero, and neither side can tell on its own which it is doing.

**The netlist semantics lives in `../veir`, not here.** `Veir/Interpreter/Netlist.lean` simulates
a `hw.module`; `Veir/Data/Comb/Basic.lean` and `Veir/Dialects/Comb/OpInfo.lean` say what the
operations mean. That is on purpose and it is the point: a semantics written in the same file as
the lowering agrees with it by construction and catches nothing. Keeping it upstream makes it
genuinely third-party to the thing it checks -- and it is how VeIR got a `comb`/`seq` interpreter
it did not have. **Do not reimplement any of it in this repository.**

`VeirBridge` in `CircuitHdlTest/FifoHarness.lean` is the join: it keys the simulator's state by
the source module's own names, which works because the lowering preserves them -- registers and
memories as `seq.firreg`/`seq.firmem` `name` attributes, ports as `hw.modty` port names. Unnamed
wires (`wfire`, `widx`) do not survive and nothing needs them.

**`Name.mkSimple` of a name attribute is not the inverse of writing it with `toString`**, and the
bridge used to assume it was. It got away with it only because every register in the package had
a simple name. An array element is written `a.3`, and `Name.mkSimple "a.3"` is a *single*
component containing a dot -- a name no design declares -- so every array register would have
decoded as zero and every netlist theorem about one would have compared the design against a
state it never wrote. The bridge now resolves the string against the module's own declarations.
The same hole was latent for an instance-local register (`u.q`); nothing had read one that way.

An array is also *reassembled* there: it is `count` `seq.firreg`s on one side and a single cell
on the other, which is what lets `shiftQueueAbstractionOf` be one `q.memOf? \`r`. It serves every
simulator unchanged because it is handed a `Query` and cannot tell which one produced it.

**The two layers catch disjoint things, and this was measured rather than assumed:**

| Mutation | netlist theorems | `arccheck.sh` |
|---|---|---|
| lowering emits the wrong op | **red** | green -- both sides move together |
| the netlist semantics misreads an op | green -- it agrees with itself | **red** |

So neither is redundant, and a change that makes `arccheck.sh` pass by editing `Circt.lean` has
not fixed anything.

Seven lowering mutations, all currently caught — swap `adaptWidth`'s `comb.concat` operands (2
failures in `CircuitHdlTest/Circt.lean`), force `comb.extract`'s `lowBit` to 0 (5 in `AsyncFifo`),
set `ruw = new` (7 in `AsyncFifo`), swap the `if`-reconciliation mux arms (12 in `ShiftFifo`),
lower `comb.and` as `comb.or` (11 in `ShiftFifo`), lower `comb.mul` as `comb.add` (6 of the 8
report lines in `Blur`), and make `adaptWidth`'s narrowing branch a no-op (exactly 1 line in
`Blur`). If you change the lowering, re-run them.

The last two are the blur's, and it is the only design that reaches either operation: every other
multiply in the package is static index arithmetic folded before the design runs, and every other
memory address is already the width its port takes. **`comb.mul` as `comb.add` is also the
cleanest confirmation of the table above** -- it reddens six netlist report lines and leaves all
three `blur4x3` cases of `scripts/arccheck.sh` green, because both simulators then read the
`comb.add` the lowering emitted and move together. Measured, both halves.

Two **design**-level mutations cover the array work, and the first is the more informative:

- `r[i + 1]` → `r[i]` in `shiftFifo`'s shift reddens **ten** theorems in
  `CircuitHdlTest/Fifo/Shift.lean` — the five `shiftQueueAbstractionOf` ones and their five netlist
  counterparts — and leaves the two counting-model theorems green, because `count` is still
  updated correctly and only the data lands in the wrong slot. That is the `shiftFifoOffByOne`
  signature, reached this time through the loop, and it is the evidence that parameterising the
  design by depth did not quietly stop the inherited theorems from checking it.
- Dropping the hold arm of `Stmt.setDyn`'s decoder is what `rfBroadcast` in
  `CircuitHdlTest/RegFile.lean` stands in for. **Only the second read port catches it**: a
  broadcast file answers every read with the last word written, so a scenario that read back only
  what it had just written would pass.

Skewing `selectChain`'s comparison (`addrEq addr (i + 1)`) reddens three theorems in
`CircuitHdlTest/RegFile.lean` and the in-range pin in `CircuitHdlTest/Circt.lean`.

**A convention both sides of a comparison share cannot be checked by comparing them**, and this
has now bitten twice. Reversing `Port.wires` and `Port.signals` *together* is a consistent
renaming of the boundary and leaves everything green; making the array layout column-major is a
consistent permutation of storage and did the same, because writes and reads go through the same
offset and the bridge reassembles the cell through it too. Both were measured, both times after
assuming the behavioural checks would catch it.

What catches each is a pin on the thing itself rather than on behaviour: the printed boundary in
`portPick`, and the flat cell contents in `CircuitHdlTest/Grid.lean` -- where `[1][2]` is offset
6 row-major and 9 column-major, so one line fixes the convention. **If you add a convention that
both semantics follow, pin it directly; do not expect a comparison to find it.**

**`portPick` in `CircuitHdlTest/Circt.lean` covers the one thing the netlist theorems cannot.**
An array port is one cell inside and `n` wires outside; `Port.wires` names them and
`Port.signals` says which element each is. Reversing **both** is not a defect -- the inputs and
the outputs reverse together and what is left is a consistent renaming of the boundary, and every
mesh scenario stays green. Reversing **one** is, and only `portPick` sees it: the netlist
theorems drive `Veir.Netlist` through the same `Port.signals` the lowering uses, so they agree
with it by construction whatever it says. Measured both ways.

Two mesh mutations cover the flattener's per-element connections, which replaced a renaming:
skewing one binding (`.i[0].valid(lvalid[srcIdx(x, y, 0)])` to `srcIdx(x, y, 1)`) and making
`instConnections` ignore direction each redden `CircuitHdlTest/Mesh.lean`.

**The two halves of a renaming are two code paths.** A submodule reading a bound array
*statically* goes through `BindTarget.reindex` and one selecting from it *dynamically* through
`reindexDyn`, so a test exercising only one leaves the other free to drop the prefix. Measured:
`pick3` in `CircuitHdlTest/Grid.lean` read only `d[sel]` at first, and mutating the static half
stayed green. It reads both ways now.

**What is *not* independently mutable is the out-of-range element**, and this was worth finding
out rather than assuming. "Element 0 is the chain's final else" and "element 0 is the chain's
base" are the same fact, so changing the fallback changes what `a[0]` reads as well: it reddens
the in-range theorems too, not just the divergence pin. The pin therefore records a consequence of
the chain's shape, not a behaviour that was chosen and could be chosen differently without cost.

#### What the VeIR simulator refuses

`ruw` other than `old`, `wuw` other than `port_order`, a non-zero read latency or a write latency
other than one, `seq.firmem.read_write_port`, an asynchronous reset, a `preset`, a clock that is
not a `seq.to_clock` of a block argument, a wrong number of arguments, and a **combinational
cycle**. Each is a real CIRCT behaviour it does not model, and it returns `none` rather than
simulating something else.

**An operand used before it is defined used to be on that list and is not any more.** `hw.module`
is a graph region, so a forward reference is legal and frontends emit them -- `circt-verilog` puts
`comb.and %s_valid, %6` six lines above `%6`. `Veir.Netlist.Info.of` now sorts the operations into
dependency order once, and `settle` walks that rather than program order, so a well-formed module
is simulated whatever order it was written in and only a genuine cycle -- which has no dependency
order at all -- is refused. A module already written front to back takes a linear check and keeps
its order untouched, which is every module `Circt.lean` and `firtool` produce, so nothing about
how an existing design is simulated moved.

Two details of that sort are load-bearing and easy to undo by accident. Consecutive
`seq.firmem.write_port`s are chained so the sort cannot reorder them relative to each other:
`settle` collects pending writes in the order it walks and `stepClock` applies them in that order,
which *is* `wuw = port_order`. And `seq.firreg`/`seq.firmem` results are deliberately **not**
dependencies -- a register's result is seeded from `State` before the pass -- which is exactly what
leaves register feedback acyclic and keeps one forward pass sufficient.

**`isAsync` and `preset` were listed in that paragraph before they were implemented.** The header
said they were refused; the code did not check, so a `seq.firreg` with an asynchronous reset would
have simulated as an ordinary synchronous one. Nothing caught it because nothing tested it.
`UnitTest/Netlist.lean`'s `testRefusals` does now, and pairs every case with the unaltered module
so a refusal is known to be about the thing that changed.

#### Performance, measured

Simulating VeIR IR is slower than a bespoke flat netlist would be, and two things kept it close:
`Veir.Netlist.Info` caches a flat execution plan (opcode, operands, result types) per operation so
a settle does not re-read the arena, and `settle` uses a parallel `defined : Array Bool` rather
than `Array (Option RuntimeValue)` so it does not allocate per value. Those two took one theorem
from 9.0s to 5.5s against 2.6s for the old in-repo semantics -- about 2.1x. **Do not use
`VariableState` in that loop**: it is a hash map carrying proof fields with a `Conforms` check on
every write, which is right for a rewriter and wrong for a `native_decide`.

Whole-file costs: `CircuitHdlTest/Fifo/Shift.lean` 41s → 65s, `AsyncFifo.lean` 85s → 101s.

#### Trust, checked rather than assumed

`#print axioms` on a netlist theorem should show `propext`, `Classical.choice`, `Quot.sound` and
its own `_native.native_decide.ax_*`, and **nothing else** — the same footing the in-repo
semantics had.

It did not, at first. `Veir.Netlist.settle` called the global `Veir.interpretOp'`, which is one
match over every dialect, so a FIFO theorem that never loads a byte picked up
`Veir.MemoryState.llvmLoad._native.bv_decide.ax_8` and `…loadByte64…ax_5` from the LLVM memory
model. The driver now dispatches `comb` and `hw` directly and refuses everything else, which drops
them. **If you touch that dispatch, re-run `#print axioms`** — nothing else would have noticed.

#### Two findings from the mutation run, both still live

- **`adaptWidth`'s *widening* branch is reached by no design in `CircuitHdl/Examples`.**
  `asyncFifo` slices its pointers to exactly `addrW` before indexing, so the memory-address resize
  is dead code there. Swapping its `comb.concat` operands left the whole suite green. `memAdapt`
  in `CircuitHdlTest/Circt.lean` exists only to reach it. Note what the *first* version of that
  test got wrong: it read the memory through the same adapted address it wrote through, so a
  wrong address was computed twice and the design behaved identically. **An address-computation
  test needs a read path that is not adapted the same way**, or it tests nothing.

  **The narrowing branch is reached now, by `blur` at a power-of-two image width.** The column
  counter is `Nat.log2 imgW + 1` bits and `Veir.Seq.firMemAddressWidth` is
  `Nat.log2 (imgW - 1) + 1`, so at `imgW = 4` they are 3 and 2 and the address is extracted down.
  Measured: making the branch `return v` reddens **exactly one** line of
  `CircuitHdlTest/Blur.lean`'s netlist report, `narrow-address`, and nothing else in the suite --
  not even the other lines of that report, since the 5x4 design the rest of it drives has
  `colW = addrW`. That is why `b43` is carried alongside `b54` there.

  The widening branch stays unreachable from this design and will: `Nat.log2 imgW` is never below
  `Nat.log2 (imgW - 1)`, so a column index is never *narrower* than the address it feeds.
- **Nor for an out-of-range array index.** `Expr.select` raises `indexOutOfRange` in the
  evaluator; the lowering is a chain of `comb.mux` whose final else is element 0, so it reads
  element 0 instead. A mux tree has nowhere to put an error, and spending a comparison and a
  constant to be wrong differently would not be an improvement. Pinned in
  `CircuitHdlTest/Circt.lean` beside the memory one. A *static* element index is not affected:
  `Module.check` rejects it with `elemRange` before anything runs.
- **The lowering is not behaviour-preserving for an out-of-range memory address.**
  `CircuitHdl/Semantics.lean` indexes by the address's full value and raises `indexOutOfRange`;
  a `seq.firmem` port is only `addrW` bits, so the netlist truncates and writes in range. At
  depth 4 with a 3-bit address, writing to 5 is an error in the evaluator and a write to
  address 1 in the netlist. No example design reaches it, every FIFO theorem holds under both,
  and the divergence is pinned in `CircuitHdlTest/Circt.lean` so it cannot change quietly. If
  you ever make `module!` accept an address wider than the depth needs, this becomes real.

### firtool and arcilator

Installed at `/proj/xsjhdstaff2/stephenn/tools/circt-1.113.0/firtool-1.113.0/bin`. **Do not
upgrade blindly**: CIRCT 1.123.0 and later need glibc 2.36+ (`GLIBC_ABI_DT_RELR`) and this host
is Ubuntu 22.04 with 2.35. 1.113.0 is the newest that runs here.

One command does the round trip:

```sh
firtool --format=mlir --strip-debug-info --disable-all-randomization design.mlir -o design.v
```

`circt-opt --export-verilog` also works but needs `--lower-seq-firmem --lower-seq-to-sv
--hw-memory-sim` for anything with registers or memory, and then still fails on `sv.macro.decl`
symbols that firtool's own pipeline supplies.

#### arcilator

Same directory, and it is the only external oracle in the repository:

```sh
scripts/arccheck.sh          # lake exe arccheck, then arcilator, then diff
```

There is no Verilog simulator on this host -- no `iverilog`, no `verilator` -- so this, and not a
Verilog testbench, is the way to run what the backend emits. Things that cost time to establish:

- It **JITs what `Veir.Printer` produces, unmodified** -- including the `^4` block labels and
  `%arg4_0` argument names, which are not the spelling MLIR's own printer uses. Append a
  `func.func @main` inside the `builtin.module` block and run `arcilator --run --jit-entry=main`.
  `ArcCheck.lean` generates that by dropping the printed module's last line and re-adding it.
- `arc.sim.step` fires `seq.firreg` on a **rising edge of the `i1` feeding `seq.to_clock`**. So
  one tick of clock `c` is `set_input c = 0; step; set_input c = 1; step`, and holding another
  clock still leaves its domain unadvanced -- which is how `asyncFifo`'s two domains are driven
  independently. Drive every clock low once before the first tick or the first edge is missed.
- `seq.firmem` with `read_port`/`write_port` JITs correctly, `operandSegmentSizes` and all.
- **It prints values in hex, unprefixed** (`4d`, not `77` and not `0x4d`). `arccheck.sh` converts
  with `strtonum` rather than having Lean predict the format.
- Define `hw.constant`s *outside* the `arc.sim.instantiate` region.

What it does **not** cover: `arc.sim.get_port` reads ports only, so registers and memory contents
are compared only through their effect on the outputs. The netlist theorems are what cover those.

`ArcDesign` is also shaped around a FIFO -- `srcValid`, `srcData`, `dstReady` -- so `regFile` has
no entry, and **that is a decision rather than an omission**. A dynamic array index emits
`comb.icmp` and `comb.mux` and nothing else, both of which `shiftFifo`'s ternaries and `widx == i`
comparisons already drive through arcilator. What would be new is the *arrangement* of those ops,
and an arrangement is what `Veir.Netlist` checks against the evaluator in
`CircuitHdlTest/RegFile.lean`. Generalising the driver to arbitrary inputs would be worth it for a
design that reaches an operation none of the current entries do.

**Array elements reach arcilator with a dot in the name** -- `seq.firreg` named `"r.0"` -- since
`shiftFifo` is built from an array now. Real CIRCT accepts it: all three `shiftFifo4-*` cases
agree over 171 observations. Worth knowing before anyone decides the name attribute needs
sanitising.

### Two FIFOs the package did not write

Every other design in the suite was elaborated by `module!` and lowered by `Circt.lean`, including
the netlist theorems -- which is a ceiling on what they can establish. They say the lowering
agrees with the evaluator; they cannot say whether `AbstractFifoModel` and `AbstractQueueModel`
describe FIFOs or describe what this lowering produces. `CircuitHdlTest/Fifo/Firrtl.lean` runs the
same harness, schedules, depth and models over a shift FIFO written in FIRRTL and compiled by
`firtool`, with nothing of this package on the path from source to circuit.

**Verilog needs the devcontainer, and that is why `.devcontainer/` exists.** `circt-verilog`
is built on slang and appears only in CIRCT releases from 1.123.0 on, which want glibc 2.36
(`GLIBC_ABI_DT_RELR`) and libstdc++ from GCC 13 (`GLIBCXX_3.4.31`); this host is Ubuntu 22.04 with
2.35 and 3.4.30. The releases old enough to run here were built *without* slang and contain no
`circt-verilog` at all -- measured on the full distributions of 1.113.0 and 1.122.0, which carry
only the `ImportVerilog.h` header. So no prebuilt CIRCT both runs here and reads Verilog, and
`scripts/verilog.sh` runs the compiler in the container instead. `scripts/firrtl.sh` needs no
container: `firtool` reads FIRRTL and the installed 1.113.0 is fine.

Both designs follow the Verilog in `Examples/Fifo/Shift.lean`'s docstring rather than the
`module!` source -- four separately named registers rather than an array -- which is why they
share an abstraction function of their own in `CircuitHdlTest/Fifo/Imported.lean`.

**They cover different ground and neither subsumes the other.** firtool folds `mux(rst, 0, ..)`
into a `seq.firreg` with a *synchronous reset operand*, a field `Circt.lean` never emits and
nothing else here interprets. `circt-verilog` instead emits a module body in **no dependency
order** -- `comb.and %s_valid, %6` six lines above `%6` -- which `Circt.lean` and `firtool` never
do, and which is what the topological sort in `Veir.Netlist.Info.of` exists for.

`scripts/firrtl.sh` compiles the `.fir` files and diffs against the committed `.mlir`. Those are
build products, committed because `lake test` has to work against a bare toolchain, and therefore
capable of going stale -- editing a `.fir` without regenerating leaves Lean checking the previous
circuit. Run it after touching one. Not part of `lake test`, same reason as `arccheck.sh`.

Three normalisations stand between `firtool` and `Veir.Input.parseSourceString`, none of which
touches a circuit: drop the `om.class` beside every module (object-model metadata in a dialect
VeIR does not register), print generic (VeIR reads generic MLIR only), and strip `result_locs`
with its `#loc` aliases plus the `twoState` unit attribute on `comb` operations. `twoState`
asserts an operand is never X or Z, which constrains the environment rather than describing a
computation, and `Veir.Netlist` has no X -- but VeIR's property tables reject unknown attributes
outright rather than ignoring them, so it has to go rather than being tolerated.

What this reaches that nothing else does: **`seq.firreg` with a synchronous reset operand.**
firtool recognises `mux(rst, 0, ..)` and folds it into the register; `Circt.lean` reconciles reset
into plain `comb.mux` and emits no reset operand at all, so that field had never been interpreted
by any theorem here. Likewise `comb.icmp ne`, where `Circt.lean` emits `eq` under a `comb.xor`.

**A mutation can be absorbed into a renaming, and this one was.** The off-by-one control first
spelled its bug the way the Lean design does, `node widx = count`. That makes the two names alias,
firtool resolved the alias by *renaming the register to `widx`*, and the compiled module had no
`seq.firreg` named `count` -- so the abstraction function read nothing, every schedule errored,
and **both** models rejected the design for a reason unrelated to the bug. The tell was
`firrtl_offByOne_passes_counting` coming out `false` where the Lean counterpart is `true`; without
that paired control the file would have looked like a working negative result. The bug is now
`sub(count, wf3)` for `sub(count, rf3)`, which leaves `widx` a distinct value, and `firrtlRegs`
pins the register names of both designs so a future absorption is reported as a changed pin.

`circt-lec` would settle equivalence against `lowered sfifo` outright and cannot be used: it
registers `arith`, `builtin`, `comb`, `emit`, `func`, `hw`, `llvm`, `om`, `smt` and `verif`, and
not `seq`, so a `seq.to_clock` makes it exit with "Dialect `seq' not found". It does work on
purely combinational modules -- checked both ways, two equivalent adders give `c1 == c2` and add
against sub gives `c1 != c2` -- and needs `--shared-libs=/usr/lib/x86_64-linux-gnu/libz3.so`,
without which the JIT cannot resolve Z3. `circt-bmc` *does* take `seq` and runs (`-b N`, not
`--bound=N`), so a bounded sequential property is reachable; it compares against a `verif.assert`
rather than against the Lean models, which is a different claim from the one this file makes.

## The mesh NoC, and what its tests actually catch

Three files, three different kinds of claim, and they are not interchangeable:

| File | Claim | Trust |
|---|---|---|
| `CircuitHdl/Examples/Mesh/RoutingModel.lean` | XY routing has an acyclic channel dependency graph, so it cannot deadlock — at any mesh size | **kernel** (`propext`, `Quot.sound`) |
| `CircuitHdlTest/Mesh/Switch.lean` | the hardware computes that policy, and offers no turn it forbids — all 256 (position, destination) pairs | interpreter |
| `CircuitHdlTest/Mesh.lean` | packets are delivered, to the right node, without interleaving | `native_decide` via VeIR, a handful of traffic patterns at three extents |

Both files are written in `module!` now. `mesh` generates its `n * n` instances from a `for`
over the coordinates, which needed three things the loop did not have: bodies that carry items,
instance names that index, and **bindings onto array elements** — a mesh is `n * n` instances each
wired to a different slice of the same link arrays, which name-to-name binding cannot express.
`meshSwitch` is written over its five ports the same way, which took it from 287 lines to 234.

**The mesh is parameterized by extent, and the extent reaches the switch as a coordinate width.**
`coordW n` is `Nat.log2 (n - 1) + 1`, not `Nat.log2 n + 1`, which would spend a bit at every
power of two; `meshSwitch cw fw` locates the flit header around `cw` and never takes `n`, a
switch comparing coordinates and never counting nodes. Five ports, four compass directions and
the 25-element request matrix are properties of a switch rather than of a mesh and stay fixed.

**A non-power-of-two extent makes "in bounds" a precondition rather than a consequence.** At a
power of two, `coordW n` addresses exactly `0 .. n-1`, so every destination a header can express
is a real node. At 3x3 it does not: a destination of 3 is expressible, `xyRoute` sends the flit
east past the boundary into a dead stub, and the flit is lost. `validMesh` admits such an extent
deliberately and `CircuitHdlTest/Mesh.lean` pins the loss, so the consequence cannot change
unnoticed. Extents 2, 3 and 4 are exercised; 8 elaborates and is 64 switches, too slow for the
suite.

`mesh 4 13` is 2064 combinational statements and 320 registers, lowering to 7214
operations -- and **those are pinned**, in the `size` line of the report rather than in prose
here. They were prose, and drifted by 160 without anything noticing: `flatAddr` accumulated a
flat address from a zero constant, so every one-dimensional dynamic select carried a redundant
constant and `comb.add`. The register count alone does not catch that, measured -- the drift was
entirely combinational. Both numbers are in the pin — against `asyncFifo`'s 55. A tick costs about **0.25s** on the
netlist path and about **3.5s** on the association-list evaluator, so mesh tests are a handful of
concrete traffic patterns rather than the schedule *families* the FIFOs get.

The deadlock theorem is the only headline property in this package that is kernel-proved, and it
is proved by a **rank function**, not by enumerating a graph — which is why it holds for an
arbitrary `MeshRoutingModel` rather than for a 4x4. Enumerating the ~1500 edges of a 4x4 CDG would
have been a `native_decide` over a list the kernel cannot reduce.

**One step is prose.** Relating the mesh's actual wait-for graph — which packet holds which channel
at which instant — to the model's `Depends` relation is an argument, written out at the end of
`CircuitHdlTest/Mesh/Switch.lean` and not formalised. What *is* mechanical is the part where a bug
would be: the policy the hardware computes.

### Design-level mutations, measured

All of these were re-run after the two mesh files were rewritten in `module!`, because a rewrite
that quietly stopped a mutation from biting would look exactly like a rewrite that worked.

- **YX instead of XY** (swap the two pairs of tests in `meshRouteUnit`): reddens six checks in
  `CircuitHdlTest/Mesh/Switch.lean`, including the no-forbidden-turn obligation, and leaves
  `CircuitHdlTest/Mesh.lean` **entirely green** — both halves run, not assumed. That asymmetry
  is the whole argument for the turn check: a YX switch in an XY mesh is the deadlock-introducing
  bug, it delivers every packet, and no amount of end-to-end testing would find it.
- **`rel4 = take4`** — every flit releases the ejection channel instead of only the tail, so the
  switch does per-flit rather than wormhole allocation. Now that `rel` is written in a loop the
  mutation is `if #(j == 4) { assign rel[j] = take[j]; }` -- the one place `#(..)` is still the
  shortest spelling, since `j == 4` over a loop binder is arithmetic rather than a call, so it is
  the static conditional earning its keep on a mutation rather than on a design. `wormhole-order` goes from `[1,1,1,2,2,2]` to
  `[1,2,1,2,1,2]`: **all six flits still arrive**, perfectly interleaved, and *nothing else in the
  suite moves*. That check is the only thing in the package that can see it.
- **Releasing on `take` of any flit via `alloc4`** loses the second packet outright rather than
  interleaving it, so it reddens `contend` as well. Prefer the `rel4` mutation when checking
  whether the wormhole property specifically is covered — it isolates it.
- **Reverting `SettleOrder.of` to the identity** reddens `corner-SW`, `contend` and `wormhole`,
  and eight checks in `CircuitHdlTest/SettleOrder.lean`. See the combinational-order section.

## The blur filter: a stream transformed rather than stored

`CircuitHdl/Examples/Blur.lean` is the first design here whose answer depends on a *window* of past
input rather than on what it is holding. The things that cost time to get right are not the
arithmetic.

### The flush, and why it is `imgW + 3`

Number the advances `j = 0, 1, ...`; advance `j` consumes input pixel `j` and produces the vertical
tap triple `cv_j`. The window holds `cv_j`, `cv_{j-1}`, `cv_{j-2}`, so after advance `j` the centre
is `cv_{j-1}` and the output is position `(row(j) - 1, col(j) - 1)` -- output index `j - imgW - 1`.
With `k` the count of *completed* advances, the window during the beat where the counter reads `k`
computes output index `k - imgW - 2`, and the advance at the end of that beat is what loads it into
`odata`. So outputs `0 .. imgW*imgH - 1` are loaded by the advances at `k = imgW + 2 ..
imgW*imgH + imgW + 1`, presented one beat later, and each consumed by the advance at the end of
*its* beat -- the last of which, at `k = imgW*imgH + imgW + 2`, loads nothing and clears `oval`.
That is `imgW*imgH + imgW + 3` advances a frame, `imgW*imgH` of which take an input.

The `+ 3` rather than `+ 2` is the output register: the last pixel needs one further advance to
leave. `haveOut` is bounded **above** as well as below for the same reason -- without that, the
final advance would load the window's answer for a position the image does not have, and the frame
would carry one pixel too many.

Both off-by-ones in that derivation are easy to make and neither shows up as a wrong *pixel* -- a
frame that is one beat short or one beat long comes out shifted, so the golden-model comparison
fails on every pixel at once and says nothing about which end is wrong. If that check goes red,
re-derive the count before touching the design.

**`col` has to be reset at the frame boundary as well as at `imgW - 1`**, because
`imgW*imgH + imgW + 3` is not a multiple of `imgW`. That is `noColReset` in the test file's
mutation list, and it is **invisible in a single frame** -- the first frame is entirely correct,
because the column counter has not met a frame boundary yet. It is the reason the back-to-back
check exists.

### The output register exists for the protocol, and a golden model cannot see why

This is the most instructive thing the design turned up, and it was found by reading the handshake
rather than by any test going red.

The natural way to write the output is `m.valid = haveOut & (~needIn | s.valid)`: an output is on
offer when the window holds one and the beat can be taken. **Every data check in
`CircuitHdlTest/Blur.lean` passes against that** -- the golden-model comparison, the sixteen stall
patterns, the back-to-back frames, the netlist agreement. No pixel is lost or duplicated.

It is still a protocol violation. With the window primed and the frame still arriving, `m.valid`
*is* `s.valid`, so a producer that drops `valid` for a cycle withdraws this design's `m.valid`
with it, and AXI-Stream does not allow that before the handshake completes. A consumer relying on
the rule breaks on a stream whose data is perfectly correct.

**A golden-model test cannot find this, in principle**: a consumer only ever latches on a tick
where `valid` and `ready` are both high, so withdrawing `valid` in between changes timing and
never data. `validStability` in the test file is the observer that can, and it comes with two
deliberately broken modules -- one that withdraws `valid`, one that moves `data` under a held
`valid` -- because a check that has only ever been run against a correct design has not been
shown capable of failing.

Two further things that cost time:

- **The observer needs a stalling consumer, not just a stalling source.** With `m.ready` held
  high every offer is taken on the tick it is made, so there is never a held offer for a
  withdrawal to break, and the observer returns clean against the broken design. That is why it
  runs the whole stall family rather than one schedule.
- **`rawValid` is not the pre-register design, and is not a pure protocol defect.** It bolts the
  `s.valid` gate onto the *registered* output, which leaves `oval` cleared by `m.ready` alone --
  so a tick where the consumer is ready and the spurious `m.valid` is low drops the word, and the
  mutation loses pixels under a stalling source. The earlier design did not lose any. Both
  measured; do not use either to describe the other.

### `ready` is combinational, deliberately

`asyncFifo` and `shiftFifo` both take `s.ready` off a register, which is what keeps two of them
from forming a loop when chained. `blur` passes `m.ready` straight through to `s.ready`, because a
beat is accepted exactly when the output register has room for what it produces. It still never
reads `s.valid`, so there is no loop in a chain of these, only a combinational `ready` path
through each. Breaking that needs a skid buffer -- a second storage element -- and the output
register is not one, since it cannot accept a word while holding an unclaimed one.

### What a uniform image can and cannot catch

The headline property is that a flat image is a fixed point: the weights sum to the divisor and
the boundary replicates, so every pixel is surrounded by copies of itself. It is the sharpest
single check in the file and it is sharp about one thing only.

**A flat image cannot see a tap reaching the wrong *place*** -- every place holds the same value.
What it sees is a tap reaching somewhere holding no pixel at all, which here means a line buffer
the frame has not filled. Measured, by asking which outputs each mutation disturbs on a flat 5x4
frame:

| mutation | pixels wrong | why |
|---|---|---|
| `noTop` | the whole first row | reads `lb1`, which the frame has not written |
| `noBottom` | the whole last row | takes `s.data` in the flush, where there is none |
| `noLeft` | pixel 0, and only pixel 0 | the window still holds a row that never ran |
| `noRight` | **none** | the pixel it wrongly borrows is always a real one |

So `noLeft` passes it by an accident of the first beat rather than because a left edge is checked,
and `noRight` does not pass it at all. The ramp images are what catch those two. **Keep both**: a
property and a golden model fail on disjoint things here, which is not obvious before measuring.

### What no test can catch, and why that is fine

The kernel is symmetric, so mirroring the window left-to-right -- swapping `t[i][0]` with `t[i][2]`
*and* `leftEdge` with `rightEdge` -- leaves every output unchanged, as does mirroring it
top-to-bottom. Each is a consistent renaming of the neighbourhood, the same shape as reversing
`Port.wires` and `Port.signals` together, and the same answer applies: the weights and the clamp
are pinned directly on the model in `CircuitHdlTest/Blur/AbstractBlurModel.lean`, not inferred from
a comparison. `noLeft` and `noRight` are the asymmetric halves of that pair and *are* caught.

### Eight mutations as one design with a knob

`blurBent` is `blur` with a `BlurBug` parameter read through elaboration-time `if`s, and

```lean
theorem blurBent_ok_is_blur :
    { blurBent 5 4 8 .ok with name := `blur } = blur 5 4 8 := by rfl
```

is what makes each setting a one-*site* change. Eight separate transcriptions would each be free
to drift into testing a different design; this cannot, and it costs seventy lines instead of six
hundred. The `with name := ...` is needed because `module!` puts the declaration's name in the
`Module`, so the two differ in that field and in no other.

A static `if` is what makes this work at all: one arm is built and the other does not exist, so
`blurBent .ok` has no trace of the mutations in it and `rfl` goes through. A hardware `if` would
have left a mux behind at every site.

### Cost

`CircuitHdlTest/Blur.lean` runs sixteen stall patterns on the evaluator plus one `lowered` shared
across six netlist checks. Measured serially by `scripts/profile.sh`, one process per module with
nothing else running: **25.4 s**, against 7.9 s for the design and 3.5 s for the model's own
tests. All three sit well inside the per-module budget, and these are the figures to quote -- a
per-module time read off a parallel build is a queueing artifact, as the build section above says.

`blur 5 4 8` is 14 `seq.firreg`s and 220 operations -- against `asyncFifo`'s 55 and the mesh's
7214 -- and the pair is pinned in the report's `size` line rather than written down here, for the
reason the mesh's numbers were moved out of prose.

## Proving a design symbolically, and the RV64I ALU

`CircuitHdl/Examples/Riscv/Alu.lean` is the integer ALU of an RV64I core, and
`CircuitHdlTest/Riscv/Alu.lean` proves it equal to `../veir`'s RISC-V behavioural model --
`Veir/Data/RISCV/Reg/Basic.lean`, one pure `BitVec 64` function per instruction, documented as
proven equivalent to the authoritative Sail model and taken from `opencompl/riscv-lean` -- for
**every** input, by the kernel, rather than over a schedule.

Two things about the result are new here and neither is the ISA. The specification was written in
another repository, which is the same argument that keeps `Veir.Netlist` out of this one: a model
written beside its design agrees with whatever its author assumed twice. And it is the first
result that **reduces a `module!` design symbolically** rather than running it, which required
machinery nothing else here had needed.

### A `simp` proof cannot go through `Module.settle`

`SettleOrder.of` builds a `Std.HashMap` to index statements by the signals they read, and **a
`Std.HashMap` does not reduce in the kernel at all**. The cause is not the key type: a `Nat`-keyed
map fails identically, and `size` of a one-element `Std.HashMap Nat Nat` is not provable by `rfl`.
It is `USize`. A hash map picks buckets with machine words, `USize.size` is
`2 ^ System.Platform.numBits`, and `numBits` is `(System.Platform.getNumBits ()).val` where
`getNumBits` is `opaque` -- deliberately, since its value is whatever the host is. The kernel has
no value for it, so every bucket index is stuck and everything downstream with it.

Measured on a module with one statement: `m.settleOrder.steps.length = 1` fails by `rfl` while
`m.body` and `m.initState` both succeed. So a theorem reduces `Stmt.execBlockingList`
over the design's own statements and a **`#guard` pins `m.settleOrder.steps` against them** --
`repr` rather than `==`, since `Stmt` derives only `Repr`. The pin is a test, in the same sense
`CircuitHdlTest/SelectChain.lean` is one, and it is the check that fires if a design's statements
stop being in dependency order as written.

**`Module.settle` is a fixed point, so that list is one pass of it**, and the proofs reach it only
through a second `#guard` beside each pin, `m.settlesAs σ steps`: the fixed point and one pass over
the list agree. It holds because these designs pass `Module.check`, which is what makes one pass
reach the fixed point, and it is a test rather than a theorem for the reason the order pin is.

**It compares from two seeds of the wires, all zeros and all ones**, and one is not enough. The
fixed point reads no wire's incoming value and a single pass reads it wherever the list fails to
assign, so a missing statement shows only when its result differs from the seed. Measured, with
each statement deleted in turn: comparing from the power-up state alone missed `ltu` in the ALU and
eight of the divider's thirteen statements; seeding the divider's registers non-zero still missed
three. With both seeds every deletion is caught in all three designs -- 16, 13 and 74 statements --
since no value is both zero and all ones.

The statement list itself is *derived*, not transcribed: `simp only [m, Module.ofItems,
Item.processes, Item.processes.flushPending, ..]` unfolds a module into the list the surface
syntax produced. Nothing hand-written stands between the design and the theorems.

Nor can the state be given concretely. `State.get?` is a `List.lookup` whose `BEq Name` lands in a
`match` scrutinee, and `simp` will not evaluate one there -- the same blocker recorded above for
`Module.check`. The state is abstract and carries hypotheses, as `State.HoldsArray` already did
one module over, and `aluOn_initState` discharges them by `rfl` against the design's own power-up
state so the hypotheses are known to describe a state that exists.

`CircuitHdl/Semantics.lean` grew the lemmas this needs: `lookup_setCell_self`/`_ne`,
`get?_set_self`/`_ne`, `State.Holds` with `setChecked_of_holds`, `Value.ite_mk` and
`Except.bind_ok`. `Value.atWidth_mk` moved there from `SelectChain.lean` for the same reason.

### The kernel goes through `Module.settle`, over a literal state

`simp` stops at `State.get?` and the kernel does not. Give the state as a **literal list of
`(name, cell)` pairs with symbolic `BitVec` leaves** and every name comparison and width check in
`Expr.eval` is between constants, so the kernel evaluates `Module.stepClock` -- fixed point, edge
and all -- down to `BitVec` terms. `CircuitHdlTest/Riscv/DivTick.lean` proves one tick of
`riscvDiv` equal to one step of a typed model that way, at every input and register value, in
about 3 s and kernel-only. Neither the statement list nor a `settlesAs` `#guard` stands between
that theorem and the design.

Three things make it work, and each is easy to undo:

- **`kernel_rfl`, not `rfl` or `decide`.** `CircuitHdl/KernelRfl.lean` assigns `Eq.refl` and
  skips the elaborator's `isDefEq`, whose heuristics are what fail or crawl on these goals. A
  failure then arrives as the kernel's `declaration type mismatch` -- for a goal that is false
  *and* for one whose reduction stopped, so evaluate both sides at a concrete point before
  concluding which.
- **A `mux` chooses between bits, not between `Value`s.** `if c then tv else ⟨tv.width, fb⟩`
  leaves the result's width behind a symbolic `ite` and every later width check stuck;
  `⟨tv.width, if c then tv.bits else fb⟩` does not. Reverting it makes the divider's tick a
  kernel mismatch.
- **Everything the settle plan is built from reduces.** Four structures did not, each found by
  bisecting with `kernel_rfl` probes: a `NameMap` or `NameSet` lookup (`Name.quickCmp` compares
  hashes, and `mixHash` is an opaque extern), `Array.qsort` (well-founded recursion), `while`
  (`partial`), and `Expr.uses` recursing through `flatMap` (which makes Lean fall back to
  well-founded recursion). `Name ==`, Tarjan's `sccs`, `Array` folds and `for` over a range all
  reduce. The cost is the plan for `mesh 4 13`: 7.2 s interpreted against 4.4 s, pinned to one core.
- **So must everything flattening produced.** `Expr.rename` renamed a `select`'s indices through
  `idx.map (Expr.rename f)`, which Lean compiles by well-founded recursion, so every expression
  of a flattened instance was stuck -- 93 of the five-stage core's 127 combinational blocks, and
  none of the divider's or the FIFO's, which have no instances. `Expr.renameList` makes it
  structural. A metaprogram listing every `CircuitHdl` constant whose value mentions
  `WellFounded.fix` found it and nothing else; run one before bisecting by hand.
- **A dynamic array read keeps a constant width.** `x[rs1]` used to read a `Value` out of the cell
  and compare its width with the declared one afterwards, which at a symbolic index is a
  comparison between two unknowns. When every index is too narrow to leave its dimension --
  `indicesFit`, true of a register file's five-bit index -- `Expr.eval` views the cell at the
  element width first and indexes that, so the result is `⟨elemW, _⟩` whatever the index is.
  `CircuitHdl/SelectChain.lean`'s theorems split on the same test.

**A probe that does not elaborate reports a kernel mismatch too.** Indexing a list of `Process`es
with `[k]!` needs `Inhabited Process`, which does not exist, so the probe's definition became an
error term and every theorem over it read as a reduction failure -- all of them, which pointed at
the wrong function. Use `[k]?` and compare against `some`.

The typed model -- `Inputs`, `Regs`, `Wires`, `comb`, `next`, `toState` -- is rendered by
`scripts/RenderModel.lean`, which spells each operator the way `Expr.eval` reduces it. Nothing
trusts the renderer: the theorem compares by reduction, so a rendering error fails the build.

**`lake build CircuitHdl.Examples.Riscv.Div` does not rebuild `CircuitHdl.Semantics`**, since an
example imports `CircuitHdl.Syntax` and never the semantics. A probe run against the design after
editing the semantics reads the stale olean, and a bisection then points at code already fixed.
Build `CircuitHdl.Semantics` by name.

### The five-stage core's tick, by the same route

`CircuitHdlTest/Riscv/PipeTick.lean` proves one tick of `riscvPipelined` equal to one step of its
rendered model -- 3 inputs, 90 registers, 127 wires, three flattened instances -- by `kernel_rfl`,
kernel-only. It took the two fixes in the list above and nothing else: once every expression
reduced, the whole `Module.stepClock` did.

**It costs 101.5 s on core 100, twice, against an import floor of 1.1 s**, and that is the
per-module budget almost exactly. Where it goes, measured by probing each stage of
`SettlePlan.of` on its own: 75 s to build the plan through `stableOrder`, of which `sccs` is
25 s. A kernel `Array` is a `List`, so every `get!` and `set!` in Tarjan's and Kahn's loops is
linear in the block count, and the core has 127 blocks against the divider's 13. The two settles
of a tick share one plan. **So the next design this size wants a cheaper plan, not a split
module**: the tick is one declaration and a declaration is serial.

- **The order does not come for free from source order.** Twelve of the core's 220 block edges
  point backwards, against none in the divider and the shift FIFO, so a fast path for a module
  already in dependency order would not apply here.
- Two model mutations -- `pc + 8` for `pc + 4` in `next`, and two register-file entries swapped
  in the `rf1` read -- each falsify `tick` and leave `initState_eq` standing.

### The core keeps the divider's contract

`CircuitHdlTest/Riscv/PipeDiv.lean` proves `riscvPipelined` meets the parent's side of
`DivTick.contract`, for every input stream and kernel-only: the unit is idle whenever EX
advances, so whatever enters EX finds the unit idle; EX is held and `take` low until `done`; and EX/MEM
latches `DivTick.spec` of the operands the divider was started with, at least sixty-five ticks
later. **3.2 s on core 100 against a 1.1 s import floor**, because the expensive part --
reducing a tick of a 127-wire core -- was paid once in `PipeTick` and every lemma here reduces
`next` or `comb` for one field.

- **The invariant is two clauses, and each is needed for a different reason.** `Owned` says the
  unit is never busy and holding an answer at once, and that either state implies a valid
  division in ID/EX. Dropping the first falsifies `owned_step` and `idle_after_advance`. Dropping
  the second leaves `owned_step` standing -- the first clause is inductive alone -- and
  falsifies `idle_after_advance` only: a unit busy behind a non-division does not stall EX, so EX
  advances and leaves the unit busy.
- **The bridge is three `kernel_rfl` equations**, `next_div`, `done_div` and `y_div`, saying the
  core's divider registers step as `DivTick.next` of the inputs the core computes. Every
  argument about the divider then happens in `DivTick`'s eleven-register model rather than the
  core's ninety.
- **`regs0` is tied to `initState` by unification**, not restated: `initState_regs0` is
  `⟨_, initState_eq⟩`, and setting one field of `regs0` to 1 fails to elaborate.
- Three model mutations, each run: EX not stalling on a pending division (`holdD := memBusy`)
  falsifies `owned_step`, `holdD_of_pending` and `idle_after_advance`; consuming the answer
  while EX is held (`divTake := ~memBusy`) falsifies `take_of_hold`; reading `divReq` as the
  divider's `take` falsifies `next_div`.

What stays open is that `exA` and `exB` are the right register values -- forwarding -- and
which instruction is in ID/EX, which the next section answers.

### The core decodes what its program holds

`CircuitHdlTest/Riscv/PipeDecode.lean` closes the other half: which instruction is in ID/EX.
The environment is a synchronous instruction memory -- the word on `instr` is the program's word
at the address presented a tick earlier -- stated as `Served` over an input stream, and the
invariant `Fetched` carries the previous address as a ghost. `div_executes` composes the
invariant with `PipeDiv`: from power-up under the protocol, a division moved into EX is a division
instruction by the ISA's encoding table, and EX/MEM latches veir's `div`/`divu`/`rem`/`remu` of
the operands EX presented. **1.96 s on core 100 against a 1.13 s floor**, twice.

- **The specification is written against the ISA's table, not the design's spelling.** The
  design tests `funct3[2]`; `divOp?` enumerates `funct3` 4 to 7. `isDivBits_iff` is the bridge,
  and a 3-bit field needs a hand case split: `decide` refuses a goal with the other two fields
  free, and the `BitVec` constructor carries a proof term `decide` also refuses.
- **`if_pos`, `if_neg` and their named replacements are all deprecated on this toolchain.**
  The module carries `ite1`/`ite0`, the literal one-bit cases by `rfl`.
- **A flush's clear of `fd_held` is invisible to decoding, and the proof says why**: `fd_held`
  is read only under `fd_valid`, which returns to 1 only on a tick that also clears `fd_held`.
  The other six controls each falsify one named theorem; the module header lists them.

What stays open is forwarding: `Decoded` provides the register numbers, and the claim that EX's
operands are the values of `rs1` and `rs2` is a separate invariant over the register file and
the bypass paths.

### A refinement for all time: the shift FIFO

`CircuitHdlTest/Fifo/ShiftUnbounded.lean` proves `shiftFifo 4 8` refines `AbstractQueueModel`
along **every** input sequence -- reset, data and both handshakes arbitrary on every tick -- where
`CircuitHdlTest/Fifo/Shift.lean` checks schedules of a bounded length. Kernel-only, against
`Module.settle` and `Module.stepClock` themselves, through the abstraction function the bounded
check uses. It is the first result here about a sequential design that is neither bounded by a
schedule nor stated about a model of the design.

The structure is a simulation proof over the rendered model, and it is the reusable part:
`tick` and `settle_eq` by `kernel_rfl`; one `step_ok` saying a tick preserves `count ≤ 4`, moves
the abstraction as the queue moves and shows the queue's outputs; and an induction over the input
list that never looks at the design. `step_ok` splits on the three control bits and the five
reachable counts and closes each of the forty cases by `kernel_rfl` over symbolic data words.
Serially on core 100 the module reads 3.6 s against an import floor of 1.6 s, measured with a
file holding its imports alone; the 26.7 s first recorded here was core 12 at 400 MHz.

- **The renderer reaches arrays now**, as one field per element, which is all this needed: a
  static index renders as a field name and `toState` reassembles the `.mem` cell.
- **`decide` refuses a goal with free variables even when they are irrelevant.** `Inv (next i r)`
  depends only on the controls and `count`, but the data words are free in the term, so it is
  `Nat.le_of_ble_eq_true (by kernel_rfl)`. The elaborator's `rfl` also fails on the observation
  equation that `kernel_rfl` closes.
- **The controls are refutations, evaluated in the kernel.** Each mutant in
  `CircuitHdlTest/Fifo/ShiftDesigns.lean` gets `¬ ∀ is, ..`, from a counterexample of two or three
  ticks closed by `decide +kernel`. The kernel runs the design's settle concretely for these,
  which is the plan reduction doing ordinary evaluation.
- **Pushing before popping is CLEAN**, measured, while three other queue-side mutations fail
  `step_ok`. The design's flags read the occupancy before the edge, so neither order is ever
  exercised. The harness's choice of pop-first is invisible to this design and may not be to
  another.

### Two costs, each a factor of ten or more

- **Fold a chain's stages back into opaque functions as `simp` goes.** `Expr.eval` substitutes
  each shifter stage into the next, so the settled value of a six-stage shifter contains its input
  `2 ^ 6` times and the state term is quadratic on top of that. Reduced that way, under the
  default `simp` set, one operation took **113 s**. Two `rfl` lemmas folding
  `if sel = 1#1 then x.shiftLeft sh else x` back into an `lsStage` application, together with a
  tight `simp only` list, take the whole reduction at a *symbolic* opcode to about **14 s**. The
  two changes were made together and the factor is not split between them. The same folding is
  what keeps the SAT problems linear in the depth of the chain.
- **`unfold f` is not `simp only [f]`.** Unfolding a six-deep nest of one definition with `simp
  only` duplicates its argument at every rewrite and re-simplifies each copy: it failed to finish
  within 1,000,000 heartbeats. `unfold shlChain lsStage RISCV.sll` followed by `dsimp only` is
  delta reduction, takes about a second, and `bv_decide` then closes the goal in about three.
  **Reach for `unfold` before a `bv_decide` on anything built from nested definitions.**

### Two things `bv_decide` will not take

- **A `Value` in the goal.** `Value.bits` is a dependent projection, so `apply_ite Value.bits`
  does not typecheck and `bv_decide`'s preprocessing fails on the `ite` that `Expr.eval` builds
  for a mux. `Value.ite_mk` rewrites the conditional at the `Value` level first; a one-line
  `ok_mk_of_eq` then strips `Except.ok` and `Value.mk` and leaves a `BitVec` goal.
- **A `<<<` that `simp` has already rewritten.** `simp [Veir.Data.RISCV.sll]` turns the shift into
  `BitVec.ofNatClamp ..`, which `bv_decide` abstracts as an opaque variable and then reports a
  spurious counterexample. `simp only` leaves the shift alone and it goes through.

### What is kernel-only, and what is not

Five of the ten operations -- `add`, `sub`, `xor`, `or`, `and` -- are the model's own operator at
the model's own width, so the reduction lands on that operator and the theorem is `rfl`: `propext`,
`Classical.choice`, `Quot.sound` and nothing else. The other five need `bv_decide` and carry its
generated axiom. That split is pinned with `#print axioms` rather than described, and it is a fact
about the design rather than about the tactic.

**A mutation of the design does not falsify a theorem, it fails the build**, which is worth
knowing before reading the controls as weaker than they are: `aluOut` transcribes the design, so
`alu_settles` stops closing by `rfl` before any operation theorem is reached. Measured, by tying
`fill` low. Update `aluOut` to match the mutated design and the localisation is there -- the same
mutation with `aluOut`'s `fl` set to `0#1` falsifies **`alu_sra` alone**, leaving `alu_srl`
untouched although it traverses the same six stages of the same chain. Both halves measured.

So the recorded controls are behavioural: five one-site mutations behind a knob, and a report
naming which operations each breaks. One of them, `rsAmount`, broke **nothing** as first written,
because the vector set never shifted a large enough operand by an amount with bit 4 set; adding
two further vectors fixed the control. A control that cannot fail is worth nothing.

The settle-order `#guard` bites too: writing `l1` before `l0` fires it, with `alu_settles` failing
alongside, since the sort repairs the order where the derived list keeps it.

Measured serially by `scripts/profile.sh`, one process per module with nothing else running:
**67 s** for `CircuitHdlTest/Riscv/Alu.lean` and 7.3 s for the design. Four repeats agreed --
66.8, 66.9, 67.1, 66.8 -- and one earlier reading of 12.7 s did not reproduce in any of them, so
treat that one as the artifact it is. This is the slowest module in the suite. Deleting the test
library's oleans, its IR and its shared object and running `lake test` takes **1 m 43 s**, with
the whole test tree rebuilt; the 91 s recorded in the precompilation section above was measured
some other way and the two are not comparable.

Where the 67 s goes, measured by truncating the file: **12.9 s** to the end of `alu_settles`,
**52 s** for the ten operation theorems, **2 s** for the controls. So the cost is the SAT solving
and nothing else -- the reduction, the `#guard`s and the mutation report together are a fifth of
it. It is **deliberately one module** rather than siblings over a shared base, which is the
arrangement the FIFOs use: splitting would have to cut the five `bv_decide` operations into two
arbitrary halves to balance, since the five `rfl` ones are free, and a 23 s saving does not buy
splitting one argument across two files. Revisit the arrangement once a second design lands here.

### The core around it, and the half the ALU proof cannot reach

`CircuitHdl/Examples/Riscv.lean` is a single-cycle in-order RV64I core: one instruction per clock
edge, a thirty-two entry register file read by value, a program counter, and **no memory of
either kind**. Each memory is a pair of ports -- `iaddr` out with `instr` back, `daddr` out with
`drdata` back plus `dwdata`/`dwrite` forward -- and `CircuitHdlTest/Riscv.lean` supplies both.

The instruction side has to be external: `Sim.init` is every signal at its power-up value with no
way to preload a cell, so a program held inside the design could only be written in through its
own write port one word per cycle.

**The data side did not have to be, and moving it out bought three things**, which is worth
recording because only the first is the one anybody asks for. The boundary now describes a
memory rather than *this* memory. The address is whole -- `daddr` is `aluY` unsliced, where an
internal `memory dmem[64]` forced `aluY[8:3]` to keep every address inside a `seq.firmem` port,
putting a restriction on RV64I into the datapath for a reason belonging to the storage; with no
`seq.firmem` in the design the out-of-range divergence `CircuitHdlTest/Circt.lean` pins is
unreachable from this core rather than avoided by it. And one tick became a function of `pcr`,
two register values, `instr` and `drdata` -- all `BitVec` -- where it had been a function of 64
memory words as well, which is the shape no symbolic proof reduces through.

**A testbench pays for it with a second settle per tick.** Both reads are combinational, so the
address is not knowable until the logic has settled: `Sim.settle` runs with the instruction
alone, `daddr` is read out, and `Sim.stepClock` then takes the edge with `drdata` presented. One
settle suffices only because `daddr`, `dwdata` and `dwrite` depend on nothing coming back from
the memory. A design computing an address from loaded data would need a memory that answers
inside the settle.

Measured either side of the change: 71 combinational statements against 70, and **660 lowered
operations against 667** with the register count unmoved at 33. A `seq.firmem` is not a
`seq.firreg`, and what went -- the memory, its two ports, the address extract and the write-back
multiplexer -- nearly cancelled four new ports' worth of `hw.output` operands. The datapath is
where the operations are.

`CircuitHdlTest/Riscv/Model.lean` is the reference machine, and the division of labour is the
point: the ALU theorems say each operation computes what RV64I says, and say nothing about *when*
the hardware applies each one. `RiscvModel` answers that by calling the same `Veir.Data.RISCV`
functions -- including `addi`, `slli`, `lui` and `auipc`, so the immediates are veir's sign
extension rather than one written again -- with the decode written out independently of the
design's.

**A core wired to subtract where it should add passes the ALU theorems and fails this; an ALU
whose shifter is off by one stage fails the ALU theorems and may well pass this**, since a program
has to shift by 32 or more to notice. Neither layer subsumes the other.

Three things that cost time or would have:

- **`reg` is a reserved token for the whole file.** `RiscvModel.reg` fails to parse wherever
  `CircuitHdl.Syntax` is imported, which is the rule already recorded for `mem`. It is `readReg`.
- **The `jalr` control was vacuous as first written.** `pJump` returned through `jalr x0, 0(x1)`,
  whose computed target is already even, so deleting the ISA's clearing of bit 0 from the design
  disturbed nothing. The offset is `1` now. That is the second control in this pair of files
  found worthless by running the mutation rather than by reading it, the other being `rsAmount`.
- **The core is smaller lowered than it looks.** 33 `seq.firreg`s and 660 operations, against the
  mesh's 320 and 7214: a register file is one register per entry rather than one per bit, and an
  operation here is 64 bits wide where the mesh's are 13. So the netlist runs the whole program
  set rather than a sample.
- **`CircuitHdlTest/Riscv.lean` costs 12.8 s**, measured by `scripts/profile.sh` under
  `taskset -c 12`, against 7.9 s for the design. This file recorded **5.7 s** before, which is
  not a figure that method produces: measured the same way, the version before the memory ports
  reads 12.2 s. So the second settle a two-phase testbench pays is worth about 5%, and the 5.7 s
  was the queueing artifact this file warns about two hundred lines further up. Both numbers are
  well inside the per-module budget.

Eight design mutations, each run. Making `aluB` take the immediate under `OP` falsifies all five
programs; a taken branch advancing by four falsifies `loop` and `branch`; `jalr` leaving bit 0 set
falsifies `jump` at tick 2; `x0` as an ordinary register falsifies `jump` at tick 2; a load that
does not assert `we` falsifies `mem`; and one mutation per wire of the data port -- `dwdata` from
`rs1v`, `dwrite` on a load as well as a store, `daddr` from `aluA` -- falsifies `mem` at a
different tick apiece. The report names the tick and the field, which is what comparing after
**every** instruction buys: a final-state comparison on a program with a loop reports two numbers
and leaves the tick to be found by hand.

**The last three replaced a control that externalising the memory deleted**, which is the thing
to watch for in a restructuring: `maddr` as `aluY[7:2]` had covered the address path, and with
the address whole there is no slice to skew. All five of the surviving mutations were re-run
after the change and still falsify exactly what they are recorded as falsifying.

#### Compare-and-swap, and the one thing architectural state cannot show

`amocas.d` from Zacas is the only instruction here outside RV64I, added because the Arm paper
on ASL and herd7 (hal-04406399) found two descriptions of compare-and-swap disagreeing. Three
things came out of adding it, and the first two were not the point of the exercise.

- **It costs a third register read.** Zacas puts the comparand in `rd`, so the destination is
  also a source and a core reading only `rs1` and `rs2` cannot execute the instruction. That is
  the whole of its datapath cost; the core goes 71 statements to 74 and 660 lowered operations
  to 737.
- **It broke the testbench's memory protocol, silently.** `dwrite` had always been decided by
  the instruction word and the register file, so the harness sampled it one settle after
  driving `instr` and before driving `drdata`. Compare-and-swap is the first instruction with a
  combinational path from `drdata` to `dwrite`, and the harness went on comparing the loaded
  value against a word it had not yet supplied -- reporting that the design declined a swap it
  had performed. The design was right. A tick is three phases now: settle, answer, settle,
  step. What caught it was running two independently written descriptions against each other.
- **Whether a failed swap writes is invisible in architectural state.** Measured: making the
  access an unconditional read-modify-write -- write the loaded value back on failure -- leaves
  *every* architectural check green, both report layers over nine programs comparing the
  program counter, thirty-two registers and sixty-four memory words after every instruction.
  The only line that moves is the `cas-writes` pin on the sequence of writes at the port.

The observability is an accident of an unrelated decision: externalising the data memory, done
to give the boundary a sane shape, is what put `dwrite` on a wire a testbench can watch.
**It is still not the paper's result**, and the file says so. `RiscvModel` and the design are
both ours, so the pin records what one description does rather than arbitrating between two.
`Veir.Data.RISCV` cannot help -- it is a vendored copy of `opencompl/riscv-lean` carrying 102
pure register-to-register functions and no memory instructions at all, and its own header says
to stay consistent with those semantics. Sail's `Zacas` is the description that would settle
it, and the lean-sail licence is what stops anything depending on it.

**Three conventions the comparison cannot see**, because the two machines share them: the address
truncated to bits 8..3 so the memory aliases every 512 bytes, an unimplemented opcode advancing
as a no-op, and `x0` reading zero. Each is pinned against a written-out expectation, for the
reason `Port.wires` and `Port.signals` are. **Only the last two are the core's** -- the aliasing
is now shared between `RiscvModel.wordAt` and the memory the testbench attaches, so `alias-512`
pins the testbench and a different memory on the same core would alias differently.

### What stands between the core and a symbolic step theorem

`CircuitHdlTest/Riscv.lean` carries `riscvSteps` and the settle-order `#guard` the ALU has, so
the cheap half of the machinery is in place and nothing uses it yet. Two measurements bound what
remains, both taken rather than guessed:

- **The register-file read does not fan out.** `assign rs1v = x[rs1];` is `Expr.select` over
  thirty-two elements at a symbolic index, and the expectation was a thirty-two way nested `ite`
  needing a folding lemma like `fold_lsStage`. Reduced against `State.HoldsArray` it stops at
  `ws[off]?` with `off` symbolic -- one opaque term, which is the shape the rest of the datapath
  wants. What it needs is an `eval_select_singleton` beside `eval_elem` in
  `CircuitHdl/SelectChain.lean`, with the range condition from `BitVec.isLt`.
- **The cost is that the ALU is instantiated twice.** Flattening puts both six-stage shift chains
  into the seventy-one statements, and the chains are what cost the ALU's own reduction 12.9 s.
  `cmp` computes only `slt` and `sltu`, so its shifters are dead in every arm a branch reaches,
  and the reduction walks them regardless.

The settle-order `#guard` is known to bite: moving `assign pcPlus4 = pcr + 4;` below the `nextPc`
that reads it fires **it alone**, with all five programs green on both semantics, because the
sort repairs the order the source lost.

### The five-stage core, and why its comparison had to change

`CircuitHdl/Examples/Riscv/Pipelined.lean` is the same instruction set and the same boundary as
the single-cycle core -- port for port -- with IF, ID, EX, MEM and WB. It is the first design
here with **no architectural state mid-flight**: five instructions are in progress, the register
file holds a mixture of committed and uncommitted values, `iaddr` is a fetch pointer rather than
an architectural program counter, and two of the five may be on a path a branch is about to
discard. Comparing the whole state after every tick, which is what `CircuitHdlTest/Riscv.lean`
does, has no meaning here.

So the comparison is **per retirement**. Each tick the MEM/WB register is read; when `mw_valid`
is low nothing is compared and `RiscvModel` does not advance, and when it is high the retiring
`mw_pc` is checked against the model's program counter before stepping and the register file
after. Two details of that cost time:

- **`mw_valid` and `mw_pc` come from before the edge and the register file from after.** After
  the edge MEM/WB already holds the next instruction. Reading both from the same side reports
  every first retirement as having written nothing, which is what it did.
- **Memory is compared once at the end, not at retirement.** A store writes memory in MEM and
  retires in WB, so for one tick the testbench's memory holds a store the model has not made.
  Comparing at retirement reports a difference on every store.

No debug port is needed for any of it: `VeirBridge` keys a netlist state by the design's own
register names, so the same driver reads the pipeline registers out of the evaluator and out of
`Veir.Netlist`. An RVFI-style retirement port would be hardware existing only to be observed.

**A core-to-core comparison would be vacuous and is deliberately absent.** Both cores are
compared against `modelTrace` on the program counter and all thirty-two registers at every
retirement, so two designs that pass agree with each other by construction. The non-vacuous
version is a model written elsewhere, which is what the ALU theorems already have.

#### The hazard policy is a submodule, and that bought three things

`riscvHazard` takes the register addresses and valid bits of the stages in flight and returns
the operand selects, the interlock and the two flushes; the datapath obeys and contains no
hazard reasoning. The arrangement is `meshRouteUnit`'s, and it paid the same way:

- **The policy is checked exhaustively** -- 4096 forwarding cases, 256 bypass, 256 interlock --
  because the unit compares register numbers only for equality, so four distinct values with
  zero among them cover every pattern the fields can make. That argument is what makes the check
  cheap and it is an argument, not a proof: it would stop holding if a register number acquired
  a meaning.
- **The mutation knob costs forty lines instead of two hundred and fifty.** `blurBent`
  transcribes `blur` whole; here only the policy unit is transcribed, and
  `riscvPipelinedWith` is instantiated against whichever copy is wanted. `module!` admits an
  arbitrary term as the instantiated module, so a `Module` can be a module *parameter* --
  checked, along with the fact that **a submodule's own `name` does not reach the flattened
  parent**, which is why `pipeBent_ok_is_pipelined` is `rfl` with no `with name := ..`.
- **The two levels catch different things**, and the table is the evidence rather than the
  claim. `fwdPriority` is wrong in 21 policy cases of 4096 -- half a percent, since it needs two
  writers to one register in flight -- where dropping a forwarding path is wrong in 336.

#### Two findings from the mutation run, and both were the run earning its keep

- **`flushOne` was CLEAN against every program, and the cause was a defect.** `fd_valid` was
  written from `taken` rather than from the hazard unit's `flushIF`, so that output had no
  reader and breaking it changed nothing: the policy owned the decision and the datapath
  restated it. Wiring `flushIF` made the mutation falsify `loop`, `jump` and `branch`. A
  mutation left green is the more valuable half of a run, and this is the clearest instance of
  it in the repository.
- **`fwdPriority` and `noLoadUse` are each caught by exactly one program**, and both programs
  were written for this design. None of the five inherited from the single-cycle core contains
  a load-use pair or two in-flight writers to one register, so both controls were worthless
  until `pLoadUse` and `pFwdPriority` existed. Measured by reading the five before writing
  either.

`noFwdEX` is worth one more line: it falsifies `loop` on the **program counter**, where every
other data mutation shows up as a register. A branch whose operand is forwarded decides control
flow, so a forwarding bug becomes a control-flow bug -- which is why the retirement comparison
checks `pc` and not only the registers.

#### Both memories answer a cycle after the address, and it is free

`iaddr` is presented on one edge and `instr` arrives on the next, `daddr` likewise with `drdata`
arriving while the load is in WB. **Measured either side of the change, every one of the seven
programs takes exactly the same number of ticks** -- 22 instructions in 26, 19 in 31, and so on
-- which is the pipeline doing its job rather than a measurement that failed. The two halves
are free for different reasons, and the first is the more surprising:

- **The instruction side was already a cycle late.** An immediate answer was latched into an
  IF/ID register and decoded the following cycle, so moving that register out of the core and
  into the memory changed where it sits rather than when ID sees the word. An IF/ID register
  and a synchronous memory's output register are the same register.
- **The data side genuinely moved**, MEM to WB, and no program notices because the load-use
  interlock already held a consumer back exactly that long.

**The design is not indifferent to the protocol**, checked rather than assumed: answering
`instr` for the address presented in the current tick instead of the previous one falsifies all
seven programs at retire 0.

The cost is two registers: a one-word buffer catching the instruction already on the port while
ID is stalled -- a stall holds `pc` so the address is re-presented, but the word in flight would
otherwise be lost -- and `mw_isLoad`, to know whether WB's value is on the port or in `mw_val`.

It also simplified the testbench's obligation rather than complicating it. `iaddr` and `daddr`
are registered outputs that depend on nothing the memory returns, so there is no fixed point;
the asynchronous version needed a settle before it could learn `daddr`, and this one needs one
only to read the retirement.

#### The divider, and a specification this package did not write

`CircuitHdl/Examples/Riscv/Div.lean` is a restoring radix-2 divider -- the M extension's four
division instructions, sixty-four iterations, one quotient bit a cycle. It is the first
operation here that takes more than one cycle to compute a *value*, where `amocas.d`'s two MEM
cycles are two accesses to one port.

**The specification is `../veir`'s, and all four of its functions are RISC-V-correct at every
corner.** Checked by evaluation before anything was built, which is what decided the design:

| | |
|---|---|
| `divu x 0`, `div x 0` | all ones |
| `remu x 0`, `rem x 0` | the dividend |
| `div (-2^63) (-1)` | `-2^63`, wrapping, with no trap |
| `7 / -2`, `7 % -2` | `-3` and `1` -- truncation toward zero, the remainder taking the dividend's sign |

So this result sits with `CircuitHdlTest/Riscv/Alu.lean` rather than with `amocas.d`: veir
carries no memory instructions, so the atomic can only ever be compared against a model written
beside it in this package.

**The language's `/` cannot be used for it, and not only because the operation is
multi-cycle.** `BinOp.apply` returns `Option` and `Expr.eval` raises `divideByZero`, so a zero
divisor is a *refusal* where RISC-V defines an answer. A design built on the operator would
fail to simulate on an input the ISA calls ordinary.

**The remainder register is 65 bits.** The invariant is `rem < dvsr`, and `dvsr` reaches
`2^64 - 1`, so `(rem <<< 1) ||| bit` needs the sixty-fifth. A 64-bit one is wrong only on
divisors above `2^63` -- a class of input no hand-chosen vector set reaches by accident, which
is why `corners` in the test file carries three pairs for it alone.

**The two corners are not symmetric, and the account of them here was wrong first.** Overflow
needs no special case: negating `-2^63` wraps to itself, the divisor's magnitude is 1, and
`negQ` is `1 xor 1 = 0`, so the unsigned answer `2^63` is already the bit pattern RISC-V asks
for. A zero divisor does need one -- far more narrowly than it looks. With `dvsr = 0` every
comparison succeeds, so the quotient fills with ones and the remainder ends holding the
dividend, which is already both right answers. The one exception is a **signed** division of a
**negative** dividend, where `bNeg` is low and the sign fixup negates the all-ones quotient to
`1`. Measured by deleting the case: it breaks the signed quotient by zero and **nothing else**
-- not the unsigned quotient, and not the remainder at either signedness. The first version of
this paragraph claimed the reverse, having reasoned about the loop instead of running it.

**The handshake has two wires, one simpler protocol is wrong, and the other is CLEAN.** `req`
is a level, high while the division sits in EX, and `take` says the answer has been consumed.
Both alternatives were *run*, and the write-up here before they were is the reason to run them:

- A `done` *level* cleared by `~req` never clears between two adjacent divisions, because `req`
  does not fall between them -- the second division retires the first's result. Measured: both
  division programs fail, every other program passes.
- A `done` *pulse* is **clean**. The argument against it was that EX cannot advance while MEM
  is busy, so a pulse arriving then would be lost and the division restart. It cannot arrive
  then: `exBusy` bubbles EX/MEM at every edge, so an atomic has left MEM one tick after a
  division *starts* and is sixty-four ticks gone when it finishes. Nothing in the suite sees it.

So `take` buys independence from the parent rather than correctness against any program here,
and that is what the file says -- `adaptWidth`'s widening branch again: unreached, kept, and
labelled. Note which direction the error ran. The prose asserting a protocol was load-bearing
was written from a reading of the pipeline and was wrong about the pipeline.

**The stall is owned by the datapath, not by `riscvHazard`.** `exBusy` is a structural busy --
has the unit finished -- where the hazard unit decides policy, and routing it through would
widen that unit's ports and the exhaustive survey over it to express a fact the policy has no
say in. It is one stage shallower than `memBusy`: EX holds and EX/MEM bubbles, where a busy MEM
holds EX/MEM too and bubbles MEM/WB.

**Adding the opcode was also a fidelity fix.** `isOp` was `opcode == 0x33` with no `funct7`
test, so an M-extension word decoded as a plain logical operation -- `idAluOp` is
`{funct7[5], funct3}` and `funct7[5]` is 0 there -- and answered an arithmetic question
bitwise. No program reached it, so nothing was red. The multiply half stays unimplemented and
advances as any unknown opcode does.

**The other two cores still have that defect and were deliberately left alone.** The
single-cycle core and the three-issue one decode an M-extension word as a logical operation,
and `RiscvModel` now says what the four division instructions mean, so the two would disagree
if either were ever handed one. They are not, and each refuses differently: the three-issue
core's driver carries the `#guard` that a shared program have either a budget or an explicit
exclusion, so a division added without a decision fails to compile, while the single-cycle
core runs the shared list *unconditionally* and would simply report the mismatch. Both are
loud, which is what matters. Fixing the decode in a core that implements none of the extension
is a change with no behaviour behind it, which is why it was not made.

**The division programs are deliberately outside the shared list.** `programs` is run by all
three cores and only the five-stage one implements the M extension, so a division in it would
make the other two disagree with `RiscvModel` about an instruction that is not a bug in either.
This is the opposite failure to the one the shared list was created for -- there, the pipelined
core kept its own seven programs and its missing `amocas.d` went unnoticed -- so the rule is
that a program is shared when every core can run it and not by default.

**A division costs sixty-six cycles, and one measurement is sixty-five.** Read off the
retirement trace: `pDiv` retires at `[4, 5, 6, 72, 138, 139]`, so a division behind a division
pays the full sixty-six and the instruction *after* one retires a single tick later -- a
consumer of a quotient is served by ordinary forwarding and waits for nothing extra.
`pDivCas` retires its atomic at 12 and its division at 77, which is **65**: the division
entered EX as the atomic entered MEM and ran through the atomic's busy cycle, so one tick is
paid by both at once.

**Three divisions across the two programs, where five were written first. The cut bought no
measurable time and is kept for a different reason that measuring it turned up.**
`CircuitHdlTest/Riscv/Pipelined.lean` drives the specification semantics and the netlist over
every program, so a division is sixty-six ticks twice over, and cutting two of five looked
like the obvious economy. Measured serially, the module reads **88.8 s** before the cut and
**83.0 s and 88.3 s** on two runs after -- the two post-cut readings differ by more than the
apparent saving, so the cut is inside the noise and the evaluator ticks of the division
programs are *not* where the module's time goes.

**The baseline that made the cut look necessary was itself stale.** This file carried 21.5 s
for the module in the cost paragraph below and 62.9 s and 59.9 s in the memory-model section,
recorded when the driver grew its third settle. The second pair is the one to measure against,
so the divider and Zicond cost about 25 s rather than about 67.

**What the cut is kept for is the pair of operations it forced a choice about.** Two divisions
have to drive `sgn` and `remSel` to both values, and the diagonal pair `divu` (`0, 0`) and
`rem` (`1, 1`) does that -- and leaves a *swap* of the divider's two control bits invisible,
because swapping fixes both. Measured: with the diagonal pair that mutation is CLEAN; with
`remu` (`0, 1`) and `div` (`1, 0`) each becomes the other operation and it is caught. Driving
every bit to every value is weaker than it sounds when the bits are read together.

The general rule the exercise leaves: put an operand corner in the unit file and a *control*
case in a program, and choose the control cases so that permuting the controls changes the
answer.

Five mutations, all caught, over 92 corner divisions and 120 pseudo-random ones:

| | corner | random |
|---|---|---|
| `noRemSign` | 5 | 14 |
| `noZero` | 2 | 0 |
| `strictCmp` | 32 | **0** |
| `invBit` | 38 | 60 |
| `shortCount` | 50 | 100 |

**`strictCmp` is caught by the corners and by none of the random sweep**, which is the argument
for keeping both: `>` for `>=` is wrong only on a step that divides exactly, and two uniform
64-bit draws never do. It is the blur's `noLeft`/`noRight` lesson again -- a property set and a
sampled set fail on disjoint things, and which is which is not obvious before measuring.

**No early exit, deliberately.** Skipping leading zeros is what a real divider does and would
make the latency depend on the operand *values* --
`CircuitHdl/Examples/Riscv/PipeTiming.lean` predicts a program's cost from the control path
with the datapath deleted, so a data-dependent latency is precisely what it cannot see. The
fixed sixty-six is what keeps the model and the design able to agree at all.

#### What the divider's loop computes, proved

`CircuitHdl/Examples/Riscv/DivModel.lean` proves the restoring recurrence computes `a / d` and
`a % d` **at every width and every non-zero divisor**, by induction, kernel-only -- `propext`,
`Classical.choice`, `Quot.sound`, with `Classical.choice` arriving through `by_cases` on the
restoring comparison. It is the first result here about a *sequential* design that is not
bounded by a schedule.

**SAT was tried first and measured out of reach.** `bv_decide` will prove an unrolled restoring
divider equal to `BitVec.udiv`, and the cost is exponential:

| width | 10 | 12 | 14 | 16 |
|---|---|---|---|---|
| wall | 16 s | 30 s | 64 s | 110 s |

About 1.9x per two bits, so 64 bits extrapolates to decades. Two traps on the way, both of
which read as a failed proof rather than as a slow one: `bv_decide`'s solver budget defaults to
**ten seconds**, so the first sweep reported an error at 12 bits on a theorem that is fine; and
a step function returning a **pair** produced a *spurious counterexample*, because a projection
cannot be pushed through an `ite` on a product. That is the `Value` trap this file already
records, reached from another direction, and the fix is to branch at the scalars.

**The invariant is the design's own trick written down.** After `k` of `w` steps,
`num = (a % 2^(w-k)) * 2^k + (a / 2^(w-k)) / d` and `rem = (a / 2^(w-k)) % d` -- the dividend's
remaining bits stacked above the quotient bits produced so far, which is exactly the claim that
one register serves as both.

**It is a theorem about a model, not about the design**, in `CircuitHdl/SelectChain.lean`'s
register, and `CircuitHdlTest/Riscv/DivModel.lean` is the conformance check with a bent model
as its control. What would close the gap is one step of the design equal to one
`DivModel.step`, which is the ALU's existing machinery -- reduce `Stmt.execBlockingList` over
the statements, pin `settleOrder.steps` with a `#guard`. **The divider is the one design here
where that is affordable**: this file calls an induction over `Sim.stepClock` implausible at 92
statements plus two flattened ALUs, and `riscvDiv` is **13 combinational statements and eleven
registers**. Note that `Module.regs` is the whole declaration table and counts the wires too --
22 here -- so the register count to quote is the `VeirBridge` pin.

The sign fixup, the zero-divisor answers and the sequencer that runs the loop sixty-four times
are each a wrapper around the recurrence, and `CircuitHdlTest/Riscv/DivCorrect.lean` proves
all three -- see "The divider, end to end" below.

**The cheap half of the machinery for closing the gap is in place and unused**, as
`riscvSteps` is for the single-cycle core: `divSteps` and `divEdge` are derived from the design
and a `#guard` pins the first against `settleOrder.steps`, checked to fire by writing `ge`
before the `t` it reads. A tick is `settle`, edge, `settle`, so the divider needs both lists
where the ALU needed one -- **nothing in the package reduces a clocked edge symbolically**, and
that is the first thing to write.

**The two layers are coupled, and that is the finding to have before attempting it.** The
design computes `t` from `rem[63:0]`, dropping the sixty-fifth bit, where `DivModel.step` has
an unbounded `2 * rem`. The two agree exactly when `rem < 2 ^ 64`, which holds because
`rem < d` -- the loop invariant itself. So one tick equals one `DivModel.step` only on
*reachable* states, the step equality is not a standalone lemma, and the work is one induction
carrying the invariant rather than two results composed.

**The clocked edge reduces, and `div_num_next` and `div_rem_next` are the design's transition
function derived rather than transcribed.** They give `num` and `rem` after `settle` and the
edge in terms of their values before, for an arbitrary `DivOn` state, kernel-only. **This is
the first clocked edge reduced symbolically in the package** -- `CircuitHdlTest/Riscv/Alu.lean`
stops at a combinational settle because an ALU has no edge. Measured serially: 47.2 s for the
module and 8.6 s for the model, against a ~12.2 s import floor.

Three things cost time getting there:

- `divSteps` is a `List.filter` where `aluSteps` is a plain `map`, so `List.filter_cons`,
  `List.filter_nil` and `Process.isSequential` have to join **both** `simp only` passes: the
  recursion through `Stmt.execBlockingList` bottoms out on a `filter` of `[]` that the first
  pass leaves untouched.
- A docstring must sit directly on its declaration, so `set_option .. in` goes *above* the
  `/--` rather than between. The same family as "doc comments do not stack".
- **The witness an induction needs does not elaborate.** `aluOn_initState` drives its three
  reads with arbitrary values through `initState.apply`; eighteen reads here, eleven of them
  registers, **exceeds 2,000,000 heartbeats** -- ten times the default. The cost is `State.apply`
  folding eighteen entries over a twenty-two entry state and thirty-one field proofs each
  reducing that fold by `whnf`. `divOn_initState` is the power-up state with zeros instead,
  which is enough for non-vacuity and useless to an induction; the arbitrary version will mean
  giving the state as a literal rather than computing it from the module.

So the gap is now two named pieces -- that witness, and
`(num[62:0] ++ ofBool g).toNat = (2 * num.toNat) % 2 ^ 64 + g` with a subtraction that does not
wrap -- rather than an open question about whether the approach works.

**The bridge and the induction are done, and `hw_divides` is the result.** The design's own
recurrence -- the pair of `BitVec` expressions `div_num_next` and `div_rem_next` say the
registers follow -- run for its sixty-four iterations from the state a start loads, computes
the quotient and the remainder for every dividend and every non-zero divisor. Kernel-only.

Four things are worth carrying forward from building it:

- **`BitVec.toNat_append` produces `|||`, which `omega` cannot read.** `Nat.two_pow_add_eq_or_of_lt`
  converts it, soundly because an append's low part is bounded by construction. That one lemma
  unlocks the whole bridge.
- **The invariant enters as a hypothesis, not as an argument.** `rem < dvsr` is exactly what
  makes the design's sliced `rem[63:0]` the model's unbounded `2 * rem`, and
  `DivModel.step_rem_lt` -- the restoring step restores -- is what lets an induction re-enter
  with it. The coupling predicted a section earlier shows up precisely there.
- **Induct over the recurrence, not over `Sim.stepClock`.** `hwStep` is the transition theorems'
  own pair of expressions lifted out of `State`, so sixty-four of them compose with no state
  reasoning at all; the `State` work stays at one tick, where it was already done. Threading
  `State` through would need `DivOn` preserved at every step.
- **`norm_num` is Mathlib.** `2 ^ 64 = 2 * 2 ^ 63` goes through `omega`.

#### The divider, end to end

`CircuitHdlTest/Riscv/DivCorrect.lean` closes the gap between `hw_divides` and `riscvDiv`.
`riscvDiv_divides` says that from power-up, with `req` high and the operands held, `done` is
low on ticks 1 to 64 and high from 65 on with `y` RISC-V's `div`, `divu`, `rem` or `remu` --
veir's, through `spec_eq_riscv` -- for every operand pair, and that the answer holds while
`take` is low. Kernel-only.

It went by `CircuitHdlTest/Riscv/DivTick.lean`'s route rather than the one recorded below.
`tick` hands back the model's next registers as a `toState`, so no invariant on `State` has to
be re-established after a tick, and the sequencer is five lemmas about `next` --
`next_start`, `next_busy`, `next_last`, `next_hold` and `final_y` -- with the iterations an
induction over the model's registers. Serially on core 100 the module reads 4.3 s against an
import floor of 1.1 s; the 29.4 s first recorded here was core 12 at 400 MHz.

- **The step lemmas want `simp`, not `kernel_rfl`.** `next_start` with the other registers
  free is a kernel mismatch: `doneR`'s hold arm tests `take &&& 0#1 = 1#1` with `take` free,
  and `BitVec.and` on a variable does not reduce. `simp [next, comb]` decides it, and leaves
  `next_busy` one `rfl` short over the restoring multiplexer.
- **`hw_divides` needed restating as `BitVec` division** before the sign fixup could use it:
  `BitVec.sdiv_eq` and `BitVec.srem_eq` are stated over `/` and `%`, so `hw_div` and `hw_mod`
  are conditional rewrites over a non-zero divisor, and `simp` discharges the side condition at
  `±b` from `b ≠ 0`.
- **Each `DivBug` falsifies a different lemma**, measured by rendering `riscvDivBent` per bug
  and re-running the proof: `noRemSign` and `noZero` fail `final_y`, `strictCmp` and `invBit`
  fail `next_busy` and `next_last`, `shortCount` fails `next_start`. `riscvDivBent .ok` through
  the same harness proves everything.

**`contract` is what a core can rely on**, and `riscvDiv_divides` is not: the latter holds the
inputs still for sixty-five ticks, where a pipeline goes on presenting whatever reaches EX. Over
an arbitrary list of input vectors with `rst` low, only the starting vector reaches the answer;
`done` rises after sixty-four further ticks and holds, with `y = spec i0`, until `take`. The
inductions are over the list (`runL_mid`, `runL_busy`, `runL_hold`), and `comb_y` -- `y` reads
registers alone -- is what lets the answer be stated whatever the current inputs are.

The account below is of the first route, over `DivOn`, which stopped one lemma short: that a
state satisfying `DivOn` still satisfies it after a tick, with the registers advanced by
`hwStep`. Three attempts cost about half an hour of elaboration between them.

**Reducing a tick as settle-edge-settle exceeds 4,000,000 heartbeats.** A settle writes only
wires, and `DivOn` wants *values* for registers but only *widths* for wires, so it already
holds of the post-**edge** state and the trailing settle of one tick is the leading settle of
the next. Taking the step as `edge` after `settle` is an equality rather than a weakening and
it clears that wall: with the thirty-one `DivOn` fields stubbed out, the reduction completes in
**32 s with no errors**.

**So the fields are the entire cost, and `State.apply` is why.** The post-tick state is
`(settle chain).apply (pending chain)` -- thirteen wire `set`s on `σ`, then `apply` of eleven
register `set`s rooted at `[]` -- and `get?` cannot pass the `apply`, so every field stalls
there.

**That was diagnosed, then retracted on a misreading, then confirmed, and the retraction was
committed.** The goal dump was truncated before the `.apply`, which made the term look like a
plain `set` chain. A `grep -c` for `.apply` over the dump would have settled it in seconds,
either time. Read the whole goal, or grep it for the constructor you believe is absent.

`apply_set` is the right lemma and is proved -- `σ.apply (p.set x v) = (σ.apply p).set x v`,
by `List.foldl_append`, since `setCell` appends a fresh name. **Its side condition is what
blocks**: it asks `p.any (·.1 == x) = false`, and `p` is a nest of `State.set` on `[]` rather
than a literal list, so nothing decides it.

Unfolding `State.setCell` to force that list out is the attempt that ground for 3 m 49 s, and
the reason generalises: unfolding `setCell` also hits the `σ`-rooted chain, where it becomes a
stuck `if σ.any ..`, and once unfolded `lookup_setCell_self` and `lookup_setCell_ne` stop
matching -- so the reads that were working break too. **Unfolding a definition can disable the
lemmas that were doing the work.**

**The route that gets furthest** is two lemmas letting the pending reduce without touching the
`σ`-rooted chain, both proved kernel-only: `State.set_nil`, that `set` on `[]` is a
one-element list, and `State.set_cons_ne`, that `set` on a cons with a fresh name pushes under
the head. They fire only on a `[]`- or cons-rooted state, so `lookup_setCell_self` and `_ne`
go on working where unfolding `setCell` had broken them. With those plus `State.apply`,
`List.foldl_cons` and `List.foldl_nil`, **the `apply` disappears** and the innermost pending
`set` becomes literal.

The field still does not close: exactly one `State.set` survives, the second of eleven,
applied to the literal the base case produced. **And `set_cons_ne` fires on precisely that
shape in isolation** -- by `simp +decide only` with just the two lemmas, and by an explicit
`rw` discharging both side conditions with `decide` -- while in context it does not, with
`+decide`, with a 4,000,000 step budget, and with `List.any_nil`, `List.any_cons` and
`beq_iff_eq` added for the discharger. That is where it stands, and the question is now about
simp's discharger rather than about the divider.

**`State` is an abbreviation for `List (Name × Cell)`, so `σ.set x v` is `List.set`** -- the
index-based one -- and the error arrives as "expected Nat" rather than as anything about
states. Write `State.set σ x v`.

**Two process notes, since both cost more than the bug did.** A reduction that has not
finished in a few minutes where a comparable one took twenty seconds is *stuck*, not slow --
one of these ran seventeen minutes before being killed, and the cause was a missing simp
lemma. And `first | rfl | ..` puts the most expensive tactic first: on a goal `rfl` cannot
close, it fails only after whnf of the whole state. Lead with the targeted tactic.

Measured serially under `taskset -c 12`: 50.9 s for `CircuitHdlTest/Riscv/DivModel.lean` and
9.2 s for the model. A wall figure taken while another build runs is useless here -- one
reading came back 219.8 s wall against 51.1 s user, and the user time is the one to quote.

#### Zicond, which shares the opcode and could not share the ALU

`czero.eqz` writes zero when its second operand is zero and copies its first otherwise;
`czero.nez` is the same test negated. `Veir.Data.RISCV` defines both, so they stand on the same
third-party specification the divider and the ALU theorems do.

**They are in the datapath rather than in `riscvAlu`, and the encoding is why.** That unit's
`op` is `{funct7[5], funct3}` -- a slice of the instruction rather than a translation table,
which is the property `CircuitHdlTest/Riscv/Alu.lean` is built around. Zicond is `funct7 = 7`,
whose bit 5 is clear, so `czero.eqz` collides with `srl` and `czero.nez` with `and`. Widening
`op` would change a port all three cores instantiate in order to carry a comparison and a
multiplexer. The cost accepted is that the ALU's ten symbolic theorems do not reach these two,
which are checked behaviourally against veir through `RiscvModel` instead.

One comparison serves both operations, with `de_f3[1]` inverting the sense, so the decode
carries a single bit for the pair. Two mutations, each falsifying `pCzero` and nothing else:
dropping the inversion, and testing the copied operand rather than the condition.

**Excluding either extension's `funct7` from `isOp` was CLEAN, and a six-instruction program
fixed that.** Both exclusions looked load-bearing and neither was: a division and a conditional
zero override the ALU result in EX whatever the decode said, so deleting either test left the
whole suite green. What they actually govern is an *unimplemented* encoding sharing the
opcode -- the M extension's multiply half, and Zicond's unassigned `funct3` values -- which
must advance without writing and would otherwise write a logical result. No program contained
one. `pUnimpl` does, and now falsifies both mutations on its own.

#### Cost and size

127 combinational statements against the single-cycle core's 74, and **90 `seq.firreg`s and
1114 operations against 33 and 737** -- all pinned in `CircuitHdlTest/Riscv/Pipelined.lean`,
which is where to read the current pair. The register count is where a pipeline shows: 32 are
the file, which both designs have. Synchronous memory accounts for two of the registers and
three of the operations, and the divider for twelve and ninety-two -- eleven of those registers
being `riscvDiv` itself, pinned separately in `CircuitHdlTest/Riscv/Div.lean`, and the twelfth
`de_isDiv`. A sixty-six-cycle operation costs about what the whole five-stage control path
does, which is the trade a divider is.

**Zicond is one register and nineteen operations**, and the contrast with the divider is worth
the comparison: two instructions for a twentieth of what four cost, because a conditional zero
is a comparison and a multiplexer where a division is a sequencer and a 65-bit subtractor.

**These numbers were prose here and had already drifted**, reading 72 and 795 against the
pinned 77 and 1003 -- the compare-and-swap work moved them and nothing noticed, which is the
same failure the mesh's operation count had. They are attributed to the pin now rather than
restated.

Measured serially under `taskset -c 12`: 26.3 s for `CircuitHdlTest/Riscv/Hazard.lean`, and
**83.0 s and 88.3 s on two runs** for `CircuitHdlTest/Riscv/Pipelined.lean`, against 8.4 s for
the design and 20.5 s for `CircuitHdlTest/Riscv/Div.lean`. All inside the per-module budget,
so the netlist half was not split into a sibling module the way the FIFOs are. Note that a
serial figure pays a process's whole import cost: these modules read well under that inside a
parallel `lake test`, which is the queueing artifact in the other direction.

**The figure here read 21.5 s for far longer than it was true**, while the memory-model
section recorded the same module at 62.9 s and 59.9 s once the driver gained its third settle.
Two numbers for one module in one file, and the stale one is the one a reader meets first.
Quote a module's cost in one place; this paragraph is that place.

`CircuitHdlTest/Riscv/Programs.lean` holds the encoders and the programs, shared by both cores
so the two results are over one instruction stream rather than two that happen to share names.

### What a program costs, without running the core

`CircuitHdl/Examples/Riscv/PipeTiming.lean` predicts the tick every instruction retires on by
running the five-stage core's *control* with the datapath deleted -- no register file, no
arithmetic, four slots and the atomic's phase bit. Asking the same question by simulation is
three settles a tick over a hundred statements, which is the right way to get an answer you can
trust and the wrong way to get one you want often.

It is driven by the **dynamic** instruction stream, each entry an instruction word and whether
its branch was taken. Branch outcomes depend on data and a model with no datapath cannot
compute them, so iterating `RiscvModel` supplies them at no settle cost.

**It is a state machine and not a table of penalties**, and `pCasAlias` is what settles that:
three atomics cost it **seven** cycles where a per-opcode constant of three predicts nine. The
comparand interlock waits only while something in flight writes the atomic's `rd`, so
`amocas x0` never waits and the others wait by distance. A penalty depending on what is in
flight is not a property of an instruction and no table has anywhere to put it.

**The conformance check compares vectors, not cycle totals**, and that is not fastidiousness.
Two of the three bugs found while writing the model were invisible in a total:

- **A flush discards wrong-path instructions and the dynamic stream has none.** Killing the two
  slots behind a taken branch, which is what the hardware does, discarded two *real*
  instructions -- `jump` predicted three retirements for five. Declining to fetch behind an
  unresolved taken branch costs the same two cycles and keeps every instruction. A model of a
  pipeline driven by a dynamic trace has to model the *timing* of speculation, not the
  speculation.
- **An instruction in MEM/WB still retires on a cycle the MEM stage is busy**, because the
  design samples `mw_valid` before the edge and only the edge turns it into a bubble. Returning
  nothing there lost one retirement per atomic, and a program still finishes when it finishes,
  so the cycle count was unchanged.

Six controls, each one rule bent with the rest of `PipeTiming` reused, and all six bite:
`noLoadUse` on `loaduse`; `cheapBranch` on `loop jump branch`, which is what says the two-cycle
penalty is measured rather than absorbed into the fill constant; `noCasWait` on
`cas casalias divcas`; `fastAtomic` on those and `casslot`; `dropOnBusy` on `casalias casslot`,
since in `cas` the MEM/WB slot happens to be empty on the busy cycle; and `fastDivide` on
`div divcas`.

#### The model was checked against a stale subset of its own core, and two things hid it

The program list here was **hand-written**, and fell six programs behind: `pMemPair` and
`pCasSlot` joined the shared list without reaching it, and the four the five-stage core alone
runs -- `div`, `divcas`, `czero`, `unimpl` -- were never in it. So the model went on conforming
over nine programs while its core ran fifteen, and the six it omitted include the only
instruction whose cost it could get wrong by sixty-five cycles. The list is derived now, with
the `#guard`s `CircuitHdlTest/Riscv/Pipelined.lean` already uses.

Driving the missing six turned up two failures, and the shape of each is worth more than the
fix:

- **A constant fuel per instruction is wrong once an instruction class changes order of
  cost.** `instrs * 8 + 40` is 88 ticks for `pDiv`, which takes 139, so the model ran out and
  the comparison reported **four** retirements predicted against six measured. That reads as a
  model losing instructions and was a model never run to the end. `fuelFor` counts divisions.
- **`bentStep` is a transcription of `step` and kept four cases where `step` had five.** Every
  mutation then falsified `div` and `divcas` -- `cheapBranch` included, on programs holding no
  branch -- which looks like a set of unusually effective controls rather than a broken copy.
  `bentOk` is the one-line guard requiring `.ok` to reproduce the model it was copied from, and
  it would have said so immediately. `CircuitHdlTest/Riscv/SuperscalarTiming.lean` had one from
  the start; this file did not.

**Three of the four programs the derived list picked up strengthened a control that already
existed**, and none was written for this model: `casslot` joined `dropOnBusy` and `fastAtomic`,
`divcas` joined those and `noCasWait`. `pCasSlot` exists to put an atomic in a non-zero issue
slot of the *three-issue* core. That is the argument for deriving a program list rather than
choosing one -- a program written for one question covers another nobody was asking.

A division is modelled as sixty-six cycles of EX occupancy, counted down by a `divLeft` field,
and **the counter runs on a `memBusy` cycle too**: the divider's `req` is `de_valid & de_isDiv`
and a busy MEM holds ID/EX, so the unit keeps iterating while the atomic occupies MEM. That is
what makes `divcas` retire its division at 77 rather than 78, and the model reproduces the
figure the design measures.

**This is a model of the pipeline, not the pipeline**, in `CircuitHdl/SelectChain.lean`'s
register: nothing derives it from `CircuitHdl/Examples/Riscv/Pipelined.lean`, the two are
written to agree, and the conformance check is what notices when they stop. What it is *not* is
theorem-free any more, which is the whole reason for having a model: it is a fold over a list
with a small state, so induction works there where it does not on `Sim.stepClock`.

#### The baseline is proved, and the induction needed the pipeline in the hypothesis

`run_tame` says a stream that stalls nothing retires instruction `j` at tick `j + 4`. Seven
supporting results get there, all kernel-only (`propext`, `Quot.sound`):

| | |
|---|---|
| `loadUse_of_pairs`, `noUseAfterLoad_pairs_cons` | the interlock is quiet this cycle, and the condition survives the shift |
| `step_tame` | with nothing able to stall it, a cycle is a shift |
| `go_nil_succ`, `go_drain` | the stream exhausted, the machine drains in four cycles -- one a stage, which is where the `+ 4` is |
| `go_cons_succ`, `go_tame` | from **any** state: the uncommitted instructions are a four-place window followed by the stream, and entry `j` of that order retires at `tick + j` |

**Inducting on the stream alone cannot work**, and that is the thing to carry away. After one
cycle the machine is no longer empty, so the hypothesis no longer applies. Generalising over
the pipeline state fixes it and gives the better theorem -- `n + 4` is `go_tame`'s value at the
power-up state, and the per-instruction form is strictly stronger than a statement about
`cycles`, which would only add `getLast?` reasoning.

Fuel is handled separately by four more results, `step_measure` through `run_stable`. The
measure is `rest.length + inFlight st` and `step_measure` is an **equality**: every branch of
`step` conserves it exactly against the retirement reported, which makes the length bound a
short induction rather than an invariant argument. **Termination is not claimed** -- the
statement is that *if* a budget retires everything then every larger budget agrees.

Three things cost time and will again:

- **`set` is a Mathlib tactic**, so a subterm cannot be named. The `if`-expression for the
  shifted stream has to stay syntactically identical across hypothesis, induction hypothesis
  and goal for `omega` to treat it as one atom.
- **`simp_all` destroys exactly that**, rewriting `consumed && !rest.isEmpty` in the
  hypotheses and not the goal. And `simp_all [run.go, step]` exhausts the heartbeat budget, so
  `step` has to be discharged into a rewrite first.
- **`rw` cannot build a motive through the `match` on `step`'s tuple.** `simp only [hs]` with
  the step equation as a hypothesis does it; `cases hs : st.step …` with the lambda spelled as
  the goal spells it is the other way in.

**The baseline admits loads, and that took two predicates rather than one.** `tame` is a
property of one instruction and the load-use interlock is a relation between two, so a
predicate over stream entries is unable to exclude the interlock whatever its form:
`noUseAfterLoad` is the condition on *adjacent* entries and `pairs` is the sequence
`noUseAfterLoad` ranges over. That sequence starts inside the machine -- the first cycle
compares EX against ID, not two stream entries -- and carries `Option`, since a bubble between
a load and its consumer breaks the chain exactly as a bubble does in hardware. The other three
clauses of `tame` stay per-instruction: `casWait` reaches three stages back but is raised by
the atomic in ID alone.

**What that bought is measured rather than asserted.** The hypotheses admit **six** of the
fifteen programs where excluding loads outright admitted four, the two gained being `mem` and
`mempair`, and the baseline holds for exactly those six. `loaduse` is the row separating the
two hypotheses -- every instruction of that program is tame and the pair condition fails. The
pin is the `baselineReach` report in `CircuitHdlTest/Riscv/PipeTiming.lean`, printing all three
columns per program rather than a verdict; the converse it displays is a fact about this
program set and not part of the theorem.

**The two controls fail in different places and that is the point.** Restoring `!i.isLoad` to
`tame` leaves the theorem true and falsifies three rows of the report, so the report is what
notices a hypothesis that is merely too strong. Making `pairOk` vacuous makes the theorem
*false*, and the library fails to build at `loadUse_of_pairs`, so a hypothesis that is too
weak is caught by the proof and never reaches the report. Both measured -- and the first of
them only works because the three `tame_*` projections refute the negation rather than
indexing into the conjunction. Written the obvious way (`exact h.1.1`) they fail to elaborate
the moment a clause is added to `tame`, which turns a measurement into a build error.

#### The floor, and a hypothesis that turned out to be unnecessary

`run_lower` says **every** stream retires instruction `j` at tick `j + 4` or later, so the
hazard-free baseline is the model's floor rather than one of its cases, and `run_tame_tight`
says a hazard-free stream reaches it. Kernel-only, and pinned with `#print axioms` in the test
module alongside `run_tame` and `run_stable`.

**It needed no fuel hypothesis, where this file recorded that it could not be stated without
one.** A claim about `cycles` does need the budget `run_stable` exists for, since too small a
budget returns a prefix and the total is then anything at all. A bound on each retirement the
run *reports* holds of whatever prefix the run reached. Stating the result per instruction
rather than as a total is the same move that kept `run_tame` free of `getLast?` reasoning, and
it is worth trying before accepting a hypothesis as necessary.

The invariant is the fill read backwards -- an instruction in ID at tick `t` carries an index
of at most `t - 1`, one in EX at most `t - 2`, and so on to MEM/WB at `t - 4`, which is the
retirement bound -- with `StreamInTime` carrying the same fact for the instructions still
outside the machine. **Every stall weakens it rather than threatening it**, so the proof's
only case analysis is `step`'s own four branches and `StreamInTime.mono` is the one lemma
doing the weakening.

**The floor is attained by all fifteen programs, not only the six that are hazard-free**, and
that is what the bound is about: a program's first instruction is fetched on cycle 0 with
nothing ahead of it, so it retires at `0 + 4` whatever follows. `run_lower` is a theorem about
the fill rather than about throughput. `slackReport` pins the least `t - k` over every
retirement of every program at 4, with a stream led by a division as the control -- the one
way an instruction is held back before anything has retired -- reading 69 against the floor's
4. Shortening the pipeline by a stage (`mw := st.de` in `step`'s fourth branch) fails to
elaborate at `step_measure`, `step_tame` and `inTime_step` rather than falsifying a report.
Measured.

**One of the three theorems remains.** Monotonicity in hazards is not yet *statable* here --
it needs an ordering on streams the model respects, and there is no candidate.

Serially under `taskset -c 12`, two readings agreeing to 0.5%: **87.2 s** and **87.6 s** for
`CircuitHdlTest/Riscv/PipeTiming.lean`. The module read 58.7 s over nine programs and 53.8 s
before the driver gained its third phase; the six added programs are the rest, two of them
division runs of 139 and 85 ticks on the design side. The measured side is hoisted out of the
per-mutation loop -- fifteen runs of the design rather than ninety.

**The 9.0 s this file recorded for the model is not a figure `scripts/profile.sh` produces**,
and the series says it never was. Five versions of `CircuitHdl/Examples/Riscv/PipeTiming.lean`
measured by one method, the first four in one sitting:

| | |
|---|---|
| before any theorems | 26.4 s |
| with the fuel lemmas | 33.2 s |
| with the hazard-free baseline | 40.5 s |
| with loads admitted | 42.5 s |
| with the lower bound | **54.1 s**, 54.6 s |

A file holding `import CircuitHdl.Core` alone reads **7.0 s**, so the floor here is well under
the 12.2 s the blur section records -- this model imports neither VeIR nor the rest of the
package. Of what remains, `simp` dominates, almost all of it in the sixteen-way `cases` the
drain and shift proofs end on; it was 24.6 s of the 42.5 s reading. The module is inside the
per-module budget, and the reason to revisit the arrangement is a sixth row in that table
rather than the fifth.

### What the processor owes a memory model

Every other result about the cores is per-instruction over all inputs, or whole-machine over
named programs. Neither says anything about memory *ordering*, and adding `amocas.d` made the
gap concrete.

**No new memory model was written, and none was needed.** `RiscvModel.mem` is already
sequentially consistent -- a flat list, `set` and `getD`, one hart, no buffering, no
reordering. What was missing is the guarantee stated, so `CircuitHdlTest/Riscv/Model.lean`
carries `mem_store_then_load` and `mem_store_other` as kernel theorems (`propext` alone;
`wordAt_lt` needs no axioms at all, since six bits of address select sixty-four words and the
bound is `BitVec.isLt`). Without them "the design agrees with `RiscvModel`" says only that it
agrees with some list operations; with them it says the design respects sequential
consistency, because the thing it agrees with provably does. **The second theorem is the one
that makes the first useful** -- a memory answering every read with the last value written
anywhere would satisfy store-then-load alone.

`CircuitHdlTest/Riscv/MemoryOrder.lean` is the processor half, and is a **property module
covering both cores rather than the mirror of a source module** -- the one-test-module-per-
source-module convention does not apply to it.

- **The five-stage core cannot violate the write-to-read hazard**, structurally: memory is
  reached only from MEM, instructions traverse MEM in program order, the port is single, and
  there is no store buffer for a load to run ahead of. The obligation stops being structural
  the moment a design issues two memory operations in a cycle, which is what the three-issue
  core's `riscvIssue` forbids -- and **the same two families run against that core**, in
  `CircuitHdlTest/Riscv/MemoryOrderSuperscalar.lean`, where they check a rule rather than
  restate a consequence. The control there is the design with the rule deleted rather than a
  lagging memory, and it fails 30 of the 64 members the controls run over.

The families are in `CircuitHdlTest/Riscv/MemoryFamily.lean` and three modules are siblings
over it: `MemoryOrder.lean` (the five-stage core's load-and-store family),
`MemoryOrderAtomic.lean` (its atomic family and the lagging-memory control) and
`MemoryOrderSuperscalar.lean`. Generating the programs costs nothing and running them is the
whole expense, so the split is free, and it was forced twice over -- once by the three-issue
half (one module measured **194.5 s**) and once by the settle an atomic's write enable needs,
which took the five-stage half alone from 109.3 s to **147.7 s**. Apart, the three are 94.9 s,
95.9 s and 61.8 s.

**Half again as many settles a tick is what that correctness fix in a driver cost**, and it is
paid by every module driving the design rather than only by the one that needed it:
`CircuitHdlTest/Riscv/Pipelined.lean` went from 48.6 s to 62.9 s and 59.9 s on two readings,
and two of those modules had to be split. Worth knowing before adding a phase to a tick.
- **The family is every interleaving of four memory operations** over two addresses and two
  values, 256 programs, following `allSchedules`'s idiom of enumerating a bounded family rather
  than choosing members by taste. Two details earn their place: both values reach the same
  address, or a load could return a stale word indistinguishably; and each load writes a
  register fixed by its slot, or a second load would overwrite the first and only the last
  would be compared.
- **The control is a lagging memory**, not a mutated design, because no cheap mutation of this
  design can violate the ordering. `retireTrace` takes a `stale` parameter answering reads from
  the memory as of some ticks earlier, defaulting to 0.

Two measurements worth keeping:

- **One tick of lag changes nothing -- 0 of 64.** That is a fact about the design, not a weak
  control: a store commits in MEM and the load behind it is answered two ticks later, so there
  is a tick of slack before a slow memory is observable.
- **Two ticks fails 14 of 64**, a shade over a fifth. A family where one member caught it would
  be mostly wasted and one where all of them did could be smaller; this is the shape to aim for
  when sizing the next such family.

The controls run over the three-operation family, 64 members, where the correctness claim runs
over the four-operation one, 256. Running the controls over the full family tripled the module
to 107 s and made it the slowest in the suite for no extra information; at 64 it is **66.4 s**
measured serially under `taskset -c 12`.

What is **not** established is sequential consistency on an unbounded program. That needs a
statement about the design's behaviour over time, and nothing here reasons that way yet: every
result is per-tick symbolic or bounded execution. Reducing `Sim.stepClock` symbolically is
settle-edge-settle over 92 statements plus two flattened ALUs, where the ALU's *sixteen* cost
12.9 s, so an induction with that in the step case is not plausible. The tractable shape is an
induction over a *model* of the pipeline with sequence-numbered instructions, in
`CircuitHdl/SelectChain.lean`'s arrangement -- a theorem about a model of the thing, with a
conformance check closing the gap -- and it is not attempted yet.

### The three-issue core, and what width does and does not buy

`CircuitHdl/Examples/Riscv/Superscalar.lean` is the same instruction set and nearly the same
boundary as the five-stage core -- three instruction words arrive per cycle instead of one and
the data port is unchanged -- with three of everything a pipeline has one of, except two. One
data port and one fetch pointer are the design.

`CircuitHdl/Examples/Riscv/Issue.lean` is the policy, in `riscvHazard`'s arrangement and for
its three reasons. It decides `nIssue`, six forwarding sources per operand, and the ID bypass;
the datapath decides none of it.

#### The fetch buffer, which has no scalar counterpart and is where the design is

A three-wide machine consumes between zero and three words a cycle and a synchronous memory
delivers exactly three, a cycle after the address. **No three-word window reconciles those**,
and the reason is worth stating because two plausible designs fail on it: the address of the
next group must be chosen a cycle before `nIssue` is known, so a window that is exactly a
group is always either short or over-filled. Deriving the invariant and finding it
contradictory is five minutes; discovering it by debugging a lost instruction is not.

So there is a six-word buffer, `pc` points at the first word neither buffered nor requested,
and the invariant is `pc = fb_pc + 4 * fb_n + (fb_pend ? 12 : 0)`. A request is made only when
its answer will fit, and the answer to a request not made is dropped. **Six is the smallest
depth that never starves** -- three to issue a full group and three in flight.

**Bypassing the buffer is worth a cycle on every redirect**, and the measurement is the reason
to keep it: with the answer latched into `fb` and ID reading `fb` alone, `pLoop` took **35**
ticks against the five-stage core's 31. A three-wide machine losing to a scalar one is the
shape of answer that says a front end is too deep. ID reads the buffered words and then the
port behind them, and the figure is 30.

#### What the width buys, which is a number and not a claim

Retirements over ticks, pinned in `CircuitHdlTest/Riscv/Superscalar.lean` against the
five-stage core's own figures in `CircuitHdlTest/Riscv/Pipelined.lean`:

| | instructions | five-stage | three-issue |
|---|---|---|---|
| `arith` | 22 | 26 | **12** |
| `loop` | 19 | 31 | **30** |
| `mempair` | 7 | 11 | 9 |

**2.2x and 1.03x, and the pair is the whole story of in-order width.** `pArith` is twenty-two
independent instructions and every group issues three. `pLoop`'s body is three instructions of
which the second reads what the first writes and the third is a branch, so a group is never
more than two wide and the front end refills every iteration. Widening a machine that spends
its time in a loop like that is how a design gets slower and more expensive at once.
`pMemPair` is the same observation from the other cause: one data port, so four memory
operations in seven instructions use a width of one.

156 `seq.firreg`s and 2759 operations against the five-stage core's 77 and 1003. Both are a
shade under three times: 2.75 on the operations, and 2.76 on the registers once the thirty-two
register-file entries both designs carry are taken off either side.

#### Two rules that are not about hazards

- **One memory operation per group**, because there is one data port. That is the rule the
  machine's memory ordering rests on, and the point at which sequential consistency stops
  being a consequence of the pipeline and becomes a line of policy. See the memory-model
  section above for what it is checked against.
- **An atomic issues only in slot 0.** The stated reason is the comparand read port -- Zacas
  puts the comparand in `rd`, so an atomic in any slot would mean nine thirty-two way read
  multiplexers where seven suffice. The *unstated* reason is load-bearing and was found after
  the fact: `rawHit` compares an earlier slot's `rd` against this slot's `rs1` and `rs2` only,
  so an atomic's third source is not in the intra-group dependency check at all. Confining
  atomics to slot 0, which has no earlier slot, is what makes that safe.

#### The survey is families rather than one product, and the compiled path pays for it

`CircuitHdlTest/Riscv/Hazard.lean` sweeps the scalar policy's whole input space as a product.
The same argument -- the unit compares register numbers only for equality -- applies here and
the same product does not: six producers rather than two take `4 ^ 4 * 2 ^ 4` to
`4 ^ 7 * 2 ^ 12`. `CircuitHdlTest/Riscv/Issue.lean` is twelve families totalling 2126 cases,
each complete over one structural reading of the policy, and each reading is written down
beside it. Every one of the fourteen `IssueBug` settings is caught, each by the family written
for it.

**One settle answers every output**, where the scalar file re-settles per output read. That is
affordable on a 25-statement unit and not on a 123-statement one, and it costs a record type.

**`Module.fastSim` helps one of these two files and not the other**, which is worth knowing
before reaching for it:

| | `Module.sim` | with the mutations on `Module.fastSim` |
|---|---|---|
| `CircuitHdlTest/Riscv/Issue.lean` | 70.9 s, 74.3 s | 76.1 s |
| `CircuitHdlTest/Riscv/Superscalar.lean` | 249.7 s | **68.2 s** |

Both serially under `taskset -c 12`, and the two readings in the first row are the same
configuration twice -- which is the point of giving both. **The compiled path buys nothing
measurable there**, not that it is slower; 76.1 against a spread of 70.9 to 74.3 is not a
result. Its gain is per *tick*, and the issue survey settles a combinational unit once per
case from its power-up state, so what dominates is building a twenty-entry input vector and
reading seven outputs back, which both engines pay alike. The superscalar's controls are 154
runs of a 366-statement design at tens of ticks each, which is the shape the plan is for, and
there it is a factor of 3.7.

So the survey stays on the specification and the controls do not, and `surveyAgrees` and the
second `reportOn` line are what license the latter. `CircuitHdlTest/Plan.lean` is still the
reason to believe the compiled path; these two designs are the largest the two have been
compared on.

#### Three mutations came back CLEAN, and each was worth more than the eleven that did not

- **`flushOne`** -- the datapath read `taken` where it should have read the policy unit's
  `flushIF`, so that output had no reader. **This is the second time that exact mutation has
  been left green by that exact defect**, the first being the five-stage core, and the lesson
  demonstrably did not transfer by being written down here. If you wire a policy unit into a
  datapath, grep the datapath for every output of the unit before running anything.
- **`noMemLimit`** -- no program had two memory operations close enough together. `pMemPair`
  exists for it, and is the one program of eleven that sees it.
- **`noCasSlot`** -- `pCas`'s atomic *does* land in slot 2, and the mutation *does* let it
  issue there, and the comparand read that only slot 0 has happened to name the same register,
  because slot 0 of that group is the `addi` that loads the comparand. `pCasSlot` is thirteen
  instructions of filler around one atomic for no other reason than to break that coincidence
  -- an atomic reaches a non-zero slot only when its comparand was written four groups back,
  which is what the comparand interlock enforces.

**`noWindow` fails as a *refusal* rather than a wrong value.** Issuing a slot the buffer does
not hold makes `nIssue` exceed what is available, the shift underflows, and the evaluator
raises on an out-of-range select. The datapath's in-range argument for those indices is a
consequence of the policy being right, and that is what says so.

#### A new program found the five-stage core's testbench wrong

`pCasSlot` reported `retire 14 x14 90 against 123` on `riscvPipelined`, which had been green
over nine programs. The design was right. `dwrite` depends on `drdata` through an atomic's
`casHit`, so a driver that samples the port before driving the answer samples against the
*previous* answer -- and every atomic in the programs of the time was preceded by a stall that
left its address on `daddr` for an extra tick, so the stale answer happened to be the word at
the right address. `CircuitHdlTest/Riscv/Pipelined.lean` has three phases a tick now, as
`CircuitHdlTest/Riscv.lean` already did; the paragraph claiming two were enough is replaced by
the history. **A claim of the form "none of this depends on an input" expires when an
instruction is added**, and nothing rechecks it.

#### A timing model, and the one control that needed a program

`CircuitHdl/Examples/Riscv/SuperscalarTiming.lean` is `PipeTiming`'s arrangement for the wide
core: the control state, the datapath deleted, driven by the dynamic instruction stream. The
argument for having one is stronger here than for the five-stage core. A per-opcode penalty
table describes that core badly and describes this one not at all -- an instruction costs a
*share* of a cycle, decided by how many of its neighbours issue beside it, and the neighbours
are decided by a buffer whose occupancy depends on every preceding group's width.

**A redirect returns the window to the stream rather than discarding it.** The stream holds no
wrong-path instructions, so a flush cannot throw the window away without losing real
instructions; the words after a taken branch are exactly the ones the design refetches from the
target. Pushing them back costs the two cycles the design spends refilling. That is the one
place the model's shape departs from the design's, and the stream forces it.

`TimedInstr` gained `isMem` and `isCtrl`, read by the wide model alone. One decoder serves both
models rather than two that could disagree.

The conformance check -- the retirement tick of *every* instruction over twelve programs --
passed on the first run, buffer and all.

**There is a second comparison, and it is the one worth having.** An abstraction function maps
the design's registers to the model's state, and the two are compared *every tick* rather than
at retirements. The design makes that cheap by accident: every stage already carries the
program counter of each slot -- `fb_pc`, `de_pc`, `em_pc`, `mw_pc` -- because the retirement
comparison needs `mw_pc` and the datapath needs the rest for `auipc` and branch targets. So
the abstraction reads registers the design has anyway, with no debug port.

**The buffer is compared by occupancy and not by contents**, and the first version compared
contents. Expanding `fb_pc` and `fb_n` into consecutive addresses agreed on every tick of
every program *without* a taken branch -- nine of the twelve -- and disagreed on all three
with one. It has to: the design fetches down the fall-through path and discards what the
branch invalidates, and the dynamic stream has no wrong-path instructions to discard. `pJump`
is the clearest case, the design holding the words at 4 and 8 that the `jal` at 0 is about to
kill where the model holds the instructions at 8 and 12 that execute. What survives is `fb_n`,
which is the half the timing depends on: `avail`, `keep` and `req` are computed from the count
alone.

**Neither comparison subsumes the other, and each has exactly one mutation the other misses.**
That is the result to carry away from this file:

| | caught by the state | caught by the ticks |
|---|---|---|
| `freezeFetch` -- the front end stopped while MEM is busy | `cas casalias casslot` | **CLEAN** |
| `dropOnBusy` -- a retirement suppressed on a busy cycle | **CLEAN** | `casalias casslot` |

`freezeFetch` disturbs the buffer for several cycles and the buffer recovers before anything
retires later for it: a timing model can be wrong about the machine and right about every
answer. `dropOnBusy` is the sharper half -- it leaves `mw` holding exactly what the design's
MEM/WB register holds, and what is wrong is the **output** rather than the transition. A state
machine needs its transition function and its output function compared separately, and a check
of one is not a check of the other.

Two more results:

- **`noBypass` falsifies every program under both comparisons, `arith` included.** Reading the
  buffer alone costs a cycle at every refill rather than only at a redirect: issuing three a
  cycle holds the buffer empty, so the window *is* the arriving answer.
- **`wideWindow` -- omitting the three-slot cap -- perturbs nine programs' states and one
  program's ticks.** Measured over the eleven shared programs, the largest leading run is 3
  and the largest window 6, so the cap never binds; `pWideWindow` is the arrangement where it
  does. Its first draft broke its own groups, because `rs2` is the raw instruction field
  whatever the opcode -- in the model and the design alike -- so `addi x4, x0, 3` reads a
  false dependency on whoever writes `x3`. Every immediate in that program is zero.

None of this is a proof. It is a bounded check made sharper, and the wall described under
"What stands between the core and a symbolic step theorem" is where a proof still stops.

Serially on an idle core, two clean readings agreeing to 2%: **78.0 s** and **79.4 s** for
`CircuitHdlTest/Riscv/SuperscalarTiming.lean`, and 8.2 s for the model, against the 12.2 s
import floor the blur section records. The state comparison is what the second half of that
costs -- the module read 64.2 s with the retirement ticks alone.

Two things about arriving at those numbers are worth more than the numbers. A first reading of
**15.1 s** came with `could not refresh the shared objects; timings may run stale compiled
code` and was measuring an older build -- the warning this file's `:shared` note describes,
earning its keep the first time it fired. And deriving the retirement ticks from the state
trace rather than from a second pass over the design saved far less than the arithmetic
predicted, which suggests a top-level `def` of a non-function type is already shared across
`#eval` commands in a precompiled module. That is an observation from one comparison rather
than a measured law, and the note above about a `def` not being cached across commands was
made with `#guard`.

#### Six test modules, and why

Three designs and six test modules, which is more than the one-test-module-per-source-module
rule allows and for `CircuitHdlTest/Fifo/ShiftDesigns.lean`'s reason: two modules build
concurrently only if neither imports the other, so anything two results share has to come out
into a module that runs nothing.

| | runs |
|---|---|
| `Riscv/SuperscalarDrive.lean` | nothing -- the driver, the programs and their budgets |
| `Riscv/Issue.lean` | the policy survey and the fourteen mutations of the policy |
| `Riscv/Superscalar.lean` | eleven programs on the evaluator, the IPC line, the controls |
| `Riscv/SuperscalarNetlist.lean` | the same eleven under `Veir.Netlist` |
| `Riscv/MemoryOrderSuperscalar.lean` | the 256- and 64-member memory families |
| `Riscv/SuperscalarTiming.lean` | the timing model against the design, and eleven controls |

Serially under `taskset -c 12`: `Issue.lean` 70.9 s, `Superscalar.lean` 68.2 s,
`SuperscalarTiming.lean` 78.0 s, `MemoryOrderSuperscalar.lean` 61.8 s,
`SuperscalarNetlist.lean` 16.7 s, `SuperscalarDrive.lean` 10.1 s, and the three designs
11.3 s, 8.5 s and 8.2 s. All inside the per-module budget. The netlist half is cheap enough to have stayed with the evaluator half;
it is separate so that the memory families can import the driver without waiting for either.

### Reaching past veir to the Sail model

Both RISC-V results are stated against `../veir`'s `Veir/Data/RISCV`, which *documents* itself as
equivalent to the authoritative Sail model without that equivalence being checked here.
`scripts/sailgen.sh` closes the gap by generating Lean from sail-riscv itself, so a theorem can
cite the specification rather than a transcription of it. Nothing depends on the result yet.

Facts the script's header records at length and that are worth knowing before running it:

- **It takes about six minutes and produces 3.4 MB**, 104 files and roughly 72,000 lines, which
  is why the output is regenerated rather than committed and `external/` is in `.gitignore`.
  `scripts/firrtl.sh` commits firtool's 49 lines for the opposite reason, and the two are not in
  tension -- the argument for committing a build product is about keeping `lake test` free of an
  external install, and it stops paying at three orders of magnitude.
- **3.4 MB is the floor**, not a first attempt. Sail modules are atomic and `I_insts` requires
  `sys`, since an execute clause can trap, so the CSR file comes along whatever is selected. Of
  the 22,251 lines in the file named `Vmem.lean`, 739 are virtual memory and 20,510 are
  `read_CSR`/`write_CSR` -- about 10,570 of those being six RV32-only clauses, each carrying a
  duplicated copy of the rest of the match because Sail's pattern-match compiler duplicates the
  fallthrough of a guarded clause and `xlen == 32` is never folded. `sail --Oconstant-fold` is
  the untried lever on that 15%.
- **The pin is 92079109 (2026-10-06), not HEAD**, because Lean generation fails at HEAD on
  `Sdtrig`'s `written_trigger_index` register type and no module subset avoids it.
- **Two modifications are applied, and one more is needed but not applied.** The toolchain pin
  and 974 escapes of `assert`, which Lean 4.35 made a keyword -- the same hazard this file
  records for `mem` and `reg`, met in Lean's own token table. The third is a one-line fix in
  lean-sail, left to Lake because lean-sail is fetched rather than vendored.
- **The generated Lean is BSD 2-clause, not this repository's licence**, being a derivative of
  the sail-riscv model. The script copies upstream's `LICENCE` and writes a `PROVENANCE.md`
  beside the output so the notice travels with the directory. **Do not put the CircuitHdl file
  header on anything under `external/`.**
- **lean-sail states no licence at all** -- no `LICENSE` on the `v6` tag or the default branch,
  and the one licence header in the repository names a file that does not exist. Lake fetching it
  to build is a build-time dependency; vendoring it is redistribution, and should wait.

The definitions are tractable proof targets, which was checked rather than assumed. One `unfold`
of the Sail wrappers leaves a `BitVec` goal, after two normalisations that every arm will need:
collapsing the `if decide (xlen = 32) then 5 else 6` that `log2_xlen` leaves unreduced, and
undoing the `Int.ofNat … |>.toNat` round trip `toNatInt` introduces. Without them `bv_decide`
abstracts the shift amount as an opaque variable and reports a spurious counterexample -- the
`BitVec.ofNatClamp` trap recorded above, reached by a different route.

## The same blur, in hardware and in software

`CircuitHdlTest/Riscv/Blur.lean` generates an RV64I program computing the 3x3 blur, runs it on
`riscvPipelined`, and compares the frame against what `blur 5 4 8` produces. Both agree with
`AbstractBlurModel`, so the pixel comparison is close to a foregone conclusion -- it is stated
because it is the claim a reader wants, not because it is independent of what is already pinned.

**What the exercise is actually for is the cost**, over one 5x4 frame:

| | `blur 5 4 8` | `riscvPipelined` |
|---|---|---|
| cycles | **28** (`imgW*imgH + imgW + 3`) | **2860** |
| instructions | -- | 2645, so 132 a pixel |
| `seq.firreg` / operations | 14 / 220 | 72 / 795 |

A hundred times the latency for a fifth of the area again. The core is not being slow -- 2645
instructions in 2860 cycles is better than one per cycle with every load-use stall and taken
branch included. A blur is nine weighted taps and three channels of packing per pixel, and a
datapath does all of it at once where a scalar machine does one operation at a time and
addresses every operand by hand.

### The program clamps at run time, deliberately

Every address is known at generation time, so an unrolled program would be shorter and faster.
It would also take its edge replication from `AbstractBlurModel.clampIdx` -- the same function
the comparison is against -- and a convention both sides follow cannot be checked by comparing
them. So the generator emits a loop and the program computes its own clamps branchlessly:
`sltiu`/`addi`/`add` for the left column, `xori`/`sltiu`/`addi`/`sub` for the right, and the
same trick masked by `-t` for the row bases, since RV64I has no multiply and `w * 8` is not a
power of two at every width.

`blurProgram`'s two loop backedges take their offsets from the length of what they jump over,
so nothing depends on an instruction count written by hand.

### Two things measured that contradicted the prediction

- **The mutation that drops the column clamp is visible on a *uniform* frame**, where the
  hardware's matching mutation is not. `CircuitHdlTest/Blur.lean` records `noLeft` as invisible
  on a flat image because every tap then holds the same value; here the missing guard sends the
  address *below* the frame rather than one pixel left, so rows 0 and 1 read a word the image
  never occupied. Predicted wrong before being run.
- **A tick count and an instruction count written as literals on both sides check nothing.**
  `line "size" (.., 2639) (.., 2639)` passed while 2639 was wrong: it is the tick the last store
  lands, and the program retires six more instructions reaching its halt. Counting in one pass
  gave 2645. The cycle figure is pinned from both sides instead -- complete at 2860, not
  complete at 2859 -- which is what makes it a measurement rather than a restatement.

### The same program again, compiled rather than written

`scripts/veirblur.sh` puts the same blur through **VeIR's own RISC-V backend** --
`veir-opt -p=riscv` for instruction selection, LLVM's allocator for registers -- from the
LLVM-dialect MLIR `scripts/genblur.py` emits, and writes the words into
`CircuitHdlTest/Riscv/BlurVeirProgram.lean`. That file is a committed build product for the
reason the FIRRTL `.mlir` files are: neither VeIR's compiler binaries nor an LLVM that targets
RISC-V can be assumed present, and `lake test` has to work against a bare toolchain. It can
therefore go stale; run the script after touching the generator. Not part of `lake test`, same
reason as `arccheck.sh`.

**The LLVM half runs in the devcontainer**, through docker when invoked from the host, which is
the arrangement `scripts/verilog.sh` already uses. Two nearer candidates fail for reasons worth
knowing. The CIRCT release ships its own `llc`, `llvm-mc` and `llvm-objdump`, and all three are
configured with the **X86 target alone** -- `llc --version` lists `x86` and `x86-64`, so a
`-mtriple=riscv64` invocation has no backend to reach, which is why the script names
`${LLVM_BIN}` explicitly rather than taking the tools off PATH inside the container. And the
host's own packaged LLVM does target RISC-V, but pinning a committed artifact to whatever one
host's distribution ships makes it unreproducible anywhere else. `clang` cannot stand in for `llc`:
the input at that point is MIR.

**The LLVM version is not load-bearing for the output**: 15 and 18 produce byte-identical
images, all 155 words. What does move between versions is spelling, so the script pins
`--no-print-imm-hex` on `llvm-objdump`, whose default changed to hex, and the committed listing
therefore survives a toolchain bump unchanged.

**What is third-party is the compilation, not the algorithm.** The loop nest, the nine taps and
the clamping are ours either way. This stands to the hand-written program as
`CircuitHdlTest/Fifo/Firrtl.lean` stands to the `module!` designs, and overclaiming it as an
independent description of a blur would be wrong.

What it does buy is two things. The core runs instruction words **LLVM's assembler emitted**
rather than `CircuitHdlTest/Riscv/Programs.lean`'s encoders, which were written alongside the
decoder they drive and could agree with it on a mistake; this is the only program here not
encoded by them. Within the blur comparison it also reaches `sub`, register-register `xor`,
`bltu` and a real `jal`/`jalr` call and return, none of which the hand-written program uses --
though the seven programs in `Riscv/Programs.lean` do, so that is coverage of this comparison
rather than of the core. And it is a second, independent answer to "what does this cost":

| | hand-written | VeIR-generated |
|---|---|---|
| static words | 150 | 155 (a 4-word prologue, the same 150, a halt) |
| retired instructions | 2645 | **2608** |
| cycles on `riscvPipelined` | 2860 | **2835** |

Two attempts at one program in one instruction set, landing **within 1.5%** -- which is what
says the hundredfold gap against the datapath is a property of the problem and the ISA rather
than of either attempt. Both retire at a shade over nine instructions every ten cycles.

Four things about the backend cost time, each recorded at length in `scripts/veirblur.sh`:

- **`llvm.select` lowers to `CZERO_EQZ`**, from the Zicond extension, and the target features
  are selected by nothing -- `veir2mir` emits `+zicond` among them, so LLVM 18 assembles the
  instruction without complaint. The generator writes its four clamps as `llvm.zext` of an
  `icmp` instead, which lowers to `xor`/`sltiu`. Had a branchless spelling been unavailable the
  comparison would have been between two clamp *strategies* rather than two codegens.

  **The reason for avoiding `CZERO_EQZ` has since expired and the generator has not changed.**
  It was that `riscvPipelined` implemented RV64I alone and would advance past the instruction
  as an unimplemented one; the core decodes Zicond now. Regenerating with `llvm.select` would
  be a shorter clamp and a different measurement, and the committed figures in
  `CircuitHdlTest/Riscv/Blur.lean` are against the `xor`/`sltiu` spelling. Changing it means
  re-running `scripts/veirblur.sh` and re-pinning both instruction counts.
- **`-p=riscv` stops before register allocation**, so LLVM's `llc` finishes the job over eight
  explicitly named passes. Pass names drift between LLVM releases -- the coalescer is
  `register-coalescer` here and was `simple-register-coalescing` as recently as 15 -- and an
  unknown `-run-pass` name is a hard error rather than a skipped pass.
- **Two assembler directives have to be stripped** before the halt is appended, and each
  produced a wrong image rather than an error: `.section ".note.GNU-stack"`, after which an
  appended halt is dropped by `--only-section=.text`, leaving an image that runs off its own
  end; and `.option push`, which precedes the `blur:` label while its `pop` follows the body, so
  an extraction starting at the label takes an unmatched `pop`.
- **Block argument names must be unique module-wide**, not merely per block.

`Tools/vcc`'s C front end is not reachable here -- it wants `mlir-translate` and `mlir-opt`,
neither installed -- which is why the input is generated MLIR rather than C.

### Cost, and the import floor underneath it

**14.9 s** serially on an otherwise idle core, repeats agreeing to 0.5% -- of which **12.2 s is
import**, measured by timing a file whose entire content is `import CircuitHdlTest.Riscv.Blur`.
So the module's own elaboration is **2.7 s**, and the compiled program added **2.0 s** of that:
baseline 12.86 s against 14.89 s, two runs each side.

**A per-module figure below about 12 s here has lost the imports.** Every module importing
`CircuitHdl` and VeIR pays that floor in its own process, which the siblings bear out at 12.8 s,
21.5 s and 26.3 s. It is the same error recorded two sections up for
`CircuitHdlTest/Riscv.lean`'s "5.7 s". Quote a whole process, or quote the difference between
two whole processes.

The work itself is four `fastSim` runs between the two programs, and one 2860-tick run of
`riscvPipelined` measures **0.81 s** directly -- against 34 ms for a model run and 56 ms for
`VeirBridge.of` the core. `Module.sim` would be some tens of seconds for the same work and buys
nothing here, and the netlist is not run at all: `CircuitHdlTest/Riscv/Pipelined.lean` already
pins that the lowered core retires identically over seven programs.

**Binding the repeated run buys nothing, measured.** The full-length run is wanted twice, once
for the pixels and once as the upper half of the cycle pin, and hoisting it into a `let` is
14.89 s against 14.95 s inlined -- inside the noise. The binding is kept because it says there
is one run, not because it saves one. Do not spend the experiment again.

## Conventions

- **A filename matches the primary data structure in it.** `AbstractFifoModel.lean` defines
  `AbstractFifoModel`. Renaming one means renaming the other.

  **A directory supplies part of the name, where the part is redundant.** The mesh is three
  files under `Examples/Mesh/`, so `Switch.lean` defines `meshSwitch` and `RoutingModel.lean`
  defines `MeshRoutingModel` -- the path and the structure still read the same, with the
  directory carrying the prefix the filename would otherwise repeat. `Mesh.lean` beside the
  directory is the design the parts assemble into, the same arrangement `CircuitHdl.lean` has
  beside `CircuitHdl/`.

  **Where the prefix discriminates, it stays.** `Examples/Fifo/` holds `Async.lean`, `Shift.lean`
  and `Pipe.lean` -- three designs of one category, the category supplied by the directory -- and
  also `AbstractFifoModel.lean` and `AbstractQueueModel.lean`, where `Fifo` and `Queue` say which
  of the two abstract models a file carries. Dropping `Fifo` from the first would leave
  `AbstractModel.lean` opposite `AbstractQueueModel.lean` and destroy the contrast.

  The FIFO directory has no file beside it: there are three independent designs and two models
  rather than parts of one design, so nothing assembles them and there is nothing for a
  `Fifo.lean` to contain.
- **One test module per source module**, and the test tree mirrors the source tree.
  `CircuitHdlTest/Mesh/Switch.lean` tests `CircuitHdl/Examples/Mesh/Switch.lean`.
- Roughly 100 columns.
- Conventional commits with a scope (`feat(fifo):`, `fix(hw):`, `chore:`), matching `../veir`.
- Doc comments carry the *reasoning*, not a restatement of the signature. Where something is
  approximate, lossy, or unproved, the comment says so at the point it happens. Match that; a
  terse comment is a worse fit here than a long one.
- **Every source file opens with the AMD licence header**, in that file's comment syntax, above
  everything else except a shebang:

  ```
  -- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
  -- See https://llvm.org/LICENSE.txt for license information.
  -- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  --
  -- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates
  ```

  `LICENSE` is Apache 2.0 with LLVM Exceptions, the same licence `../veir` carries, which is what
  lets the two sit together. Markdown wraps the same five lines in `<!-- -->`; `.fir` uses `;`,
  `.sv` and `.json` use `//`, everything else `#`.

  **Nothing under `external/` gets the header**, and the directory is in `.gitignore` anyway:
  it holds generated third-party source under a different licence, which `scripts/sailgen.sh`
  documents where it writes it.

  **The committed `.mlir` files deliberately have none.** They are `firtool` and `circt-verilog`
  output, and `scripts/firrtl.sh` diffs them against a fresh run, so a header would be erased by
  the next regeneration and reported as drift. A header on the `.fir` and `.sv` *sources* is safe
  only because `--strip-debug-info` removes the locations that would otherwise shift with it --
  checked by re-running `scripts/firrtl.sh`, not assumed.

## Verify, do not assert

This codebase is about proving things, and the same standard applies to claims made *about* it.

- A `#guard` that cannot fail proves nothing. When adding one, break the thing it checks and
  confirm it goes red. Several assertions here survived only because that caught them passing
  vacuously. In `../veir` the form is `#guard_msgs in #eval! test` returning `"ok"`, and the
  mutation shows up as the returned string, which is why each check returns a *different* message
  rather than a bare `false`. The netlist work added two: a perturbation control that passed
  because the bent design merely became *conservative* (refinement is built to tolerate a FIFO
  that refuses), and a check in `Module.toVeir` that counted the registers it had just patched in
  the loop that patched them, so the count could only ever agree with itself, and a coverage test
  that passed because it read and wrote through the same wrong address. Each looked right when
  written.
- **Mutate the thing you are checking, not the checker.** Mutating `../veir`'s comb/seq semantics
  tells you VeIR's unit tests bite; only mutating `Circt.lean` tells you the design-level theorems
  do.
- Before writing "the theorems already cover this" or "X is load-bearing", mutate X and see. Two
  justifications in the model unit tests were written, checked, and found false that way.
- Negative controls belong next to the results they protect: `wrap_correction_matters`,
  `queue_ordering_matters`, `shift_offByOne_rejected_by_queue` are each a theorem that something
  is `false`.
