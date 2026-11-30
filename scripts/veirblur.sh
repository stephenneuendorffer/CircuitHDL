#!/bin/sh
# This file is licensed under the Apache License v2.0 with LLVM Exceptions.
# See https://llvm.org/LICENSE.txt for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

# Compile the 3x3 blur through VeIR's RISC-V backend and write the instruction words
# CircuitHdlTest/Riscv/BlurVeirProgram.lean holds, then check the result against what is
# checked in.
#
# That file is a build product, committed for the reason the `.mlir` files beside the FIRRTL
# designs are: `lake test` has to keep working against a bare toolchain, and neither VeIR's
# compiler binaries nor an LLVM that targets RISC-V can be assumed present. It is therefore
# capable of going stale -- editing scripts/genblur.py without regenerating leaves Lean checking
# the previous program. Run this after touching the generator. Not part of `lake test`, same
# reason as arccheck.sh.
#
# ## Where the LLVM half runs
#
# In the devcontainer, which supplies LLVM 18 at ${LLVM_BIN}, and which this script starts
# through docker when run from the host -- the arrangement scripts/verilog.sh already uses for
# `circt-verilog`. Two candidates on the host were each rejected for a specific reason:
#
#  * the CIRCT release's own `llc` is configured with the **X86 target alone**, so
#    `llc --version` lists `x86` and `x86-64` and a `-mtriple=riscv64` invocation has no backend
#    to reach. The same applies to the `llvm-mc` and `llvm-objdump` beside it, which is why
#    every tool here is taken from ${LLVM_BIN} rather than from PATH inside the container;
#  * the host's own packaged LLVM does target RISC-V, but pinning a committed artefact to
#    whatever one host's distribution ships makes it unreproducible anywhere else.
#
# **The LLVM version is not load-bearing for the output**: 15 and 18 produce byte-identical
# images, all 155 words. What moves between versions is spelling, which is why one pass name and
# one `llvm-objdump` default are pinned below. `clang` alone cannot stand in for `llc`: the input
# at that point in the chain is MIR.
#
# ## What is third party here, and what is not
#
# The algorithm is ours: scripts/genblur.py emits the loop nest, the nine taps and the
# clamping. What VeIR and LLVM supply is the *compilation* -- instruction selection, register
# allocation and scheduling. So this stands to the hand-written program in
# CircuitHdlTest/Riscv/Blur.lean as CircuitHdlTest/Fifo/Firrtl.lean stands to the `module!`
# designs: the source is in-repo, the thing that turned it into instructions is not.
#
# ## The chain, and why it has this many links
#
#   genblur.py -> LLVM-dialect MLIR
#   veir-opt -p=riscv  -> the `riscv` dialect, in virtual registers
#   veir2mir           -> LLVM MIR
#   llc -run-pass=...  -> register allocation, which `-p=riscv` does not do
#   llc -start-after   -> assembly
#   llvm-mc, objcopy   -> instruction words
#
# `Tools/vcc`'s C front end is not reachable on this host -- it wants `mlir-translate` and
# `mlir-opt`, neither of which is installed -- which is why the input is generated MLIR rather
# than C.
#
# Three things about the backend are load-bearing and were each found by hitting them:
#
#  * `llvm.select` lowers to `CZERO_EQZ`, from the Zicond extension, and no flag selects the
#    target features -- `veir2mir` emits `+zicond` among them, so LLVM 18 assembles the
#    instruction quite happily. **The reason to avoid it is `riscvPipelined`, not the
#    toolchain**: the core implements RV64I, decodes no Zicond opcode, and would advance past
#    the instruction as an unimplemented one. So genblur.py expresses its four clamps out of
#    `llvm.zext` of an `icmp` instead, which lowers to `xor`/`sltiu` -- the same idiom the
#    hand-written program uses.
#  * block argument names have to be unique across the whole module, not merely within a block.
#  * pass names drift between LLVM releases -- the coalescer is `register-coalescer` here and
#    was `simple-register-coalescing` as recently as 15 -- and an unknown `-run-pass` name is a
#    hard error rather than a skipped pass.
#
# Two directives have to be filtered out of llc's assembly before the halt is appended, and each
# produced a wrong image rather than an error:
#
#  * `.section ".note.GNU-stack"` ends the function, so a halt appended after it lands in that
#    section and `--only-section=.text` drops it. The image came out one instruction short and
#    ran off the end of the program rather than halting.
#  * `.option push` precedes the `blur:` label and its `pop` follows the body, so an extraction
#    starting at the label takes the pop alone -- which llvm-mc rejects. Dropping both leaves
#    llvm-mc at its default architecture, which is the plain rv64i this core wants.

set -e

cd "$(dirname "$0")/.."
ROOT=$(pwd)
OUT=$ROOT/CircuitHdlTest/Riscv/BlurVeirProgram.lean
WORK=${TMPDIR:-/tmp}/veirblur.$$
mkdir -p "$WORK"
trap 'rm -rf "$WORK"' EXIT

VEIR=${VEIR:-$ROOT/../veir}
VO=$VEIR/.lake/build/bin/veir-opt
V2M=$VEIR/.lake/build/bin/veir2mir
IMAGE="${CIRCT_IMAGE:-circuithdl-dev}"

for t in "$VO" "$V2M"; do
  [ -x "$t" ] || { echo "veirblur.sh: missing $t; build it in ../veir" >&2; exit 1; }
done

# `llvm` runs one LLVM tool. `$W` is the directory the tool sees, which differs between the two
# arms: the scratch directory itself when running inside the container, and the mount point when
# docker is started from outside. Every path handed to a tool is written `$W/...`, and every
# path handed to a host command `$WORK/...`, so the two name one file.
if [ -x "${LLVM_BIN:-}/llc" ]; then
  W=$WORK
  llvm() { tool=$1; shift; "$LLVM_BIN/$tool" "$@"; }
else
  command -v docker >/dev/null 2>&1 || {
    echo "veirblur.sh: no \$LLVM_BIN/llc and no docker; see .devcontainer/README.md" >&2; exit 2; }
  docker image inspect "$IMAGE" >/dev/null 2>&1 || {
    echo "veirblur.sh: docker image '$IMAGE' not built; run:" >&2
    echo "  docker build -f .devcontainer/Dockerfile -t $IMAGE .devcontainer" >&2; exit 2; }
  W=/w
  # `-u` because the scratch directory belongs to the host user and the image's own user is
  # someone else, so the default would make every output unwritable.
  llvm() { tool=$1; shift
           docker run --rm -u "$(id -u):$(id -g)" -v "$WORK:/w" "$IMAGE" \
                  "/usr/lib/llvm-18/bin/$tool" "$@"; }
fi

FLAGS="-mtriple=riscv64-unknown-linux-gnu -target-abi=lp64d"
# `-p=riscv` stops before register allocation, so these are the passes that finish the job.
# `riscv-post-ra-expand-pseudo` is deliberately absent: it serves large stack frames, and this
# function is a leaf with none.
PASSES=phi-node-elimination,twoaddressinstruction,register-coalescer,greedy
PASSES=$PASSES,virtregrewriter,prologepilog,postrapseudos,riscv-expand-pseudo

python3 -I "$ROOT/scripts/genblur.py" > "$WORK/blur.mlir"
"$VO" "$WORK/blur.mlir" -p=riscv > "$WORK/blur.riscv.mlir"
"$V2M" "$WORK/blur.riscv.mlir" > "$WORK/blur.mir"
llvm llc "$W/blur.mir" $FLAGS -x mir -run-pass=$PASSES -o "$W/blur.lowered.mir"
llvm llc "$W/blur.lowered.mir" $FLAGS -x mir -start-after=riscv-expand-pseudo -o "$W/blur.s"

# The frame the core's testbench attaches: input pixels at word 0, output at word 20. `jal ra`
# leaves the return address on the jump to the halt, so the halt is the last word of the image
# and `blurInstrs` can find it without being told where it is.
{ printf '\t.text\n_start:\n\tli a0, 0\n\tli a1, 160\n\tjal ra, blur\n\tj halt\n'
  sed -n '/^blur:/,$p' "$WORK/blur.s" | grep -vE '\.section|\.option'
  printf '\t.text\nhalt:\n\tj halt\n'
} > "$WORK/image.s"

llvm llvm-mc -triple=riscv64 -filetype=obj "$W/image.s" -o "$W/image.o"
llvm llvm-objcopy -O binary --only-section=.text "$W/image.o" "$W/image.bin"
od -An -tx4 -v "$WORK/image.bin" | tr -s ' ' '\n' | grep -v '^$' > "$WORK/image.hex"
N=$(wc -l < "$WORK/image.hex")

# Disassemble, so the committed file shows instructions rather than 155 opaque words. The words
# are reassembled from objdump's own little-endian byte columns and then checked against the
# binary objcopy produced: two routes to the same image, and a disagreement means the listing
# describes something other than what Lean will execute.
# `--no-print-imm-hex` because LLVM 18 defaults to hex and 15 did not, and a decimal
# immediate is the spelling an assembly reader expects for a shift amount or an offset.
# The choice reaches the comment column alone; the words are identical either way.
llvm llvm-objdump -d --no-print-imm-hex "$W/image.o" > "$WORK/image.dis"
awk '$1 ~ /^[0-9a-f]+:$/ && NF >= 6 {
       addr = $1; sub(/:$/, "", addr)
       text = $6
       for (i = 7; i <= NF; i++) text = text " " $i
       printf "%s\t%s%s%s%s\t%s\n", addr, $5, $4, $3, $2, text
       next
     }
     NF == 2 && $2 ~ /^<.*>:$/ { lbl = $2; sub(/^</, "", lbl); sub(/>:$/, "", lbl)
                                 printf "\t\tLABEL %s\n", lbl }' \
  "$WORK/image.dis" > "$WORK/image.lst"

awk -F'\t' '$1 != "" {print $2}' "$WORK/image.lst" > "$WORK/image.fromdis"
if ! diff -q "$WORK/image.hex" "$WORK/image.fromdis" > /dev/null; then
  echo "veirblur.sh: disassembly and binary disagree on the instruction words" >&2
  diff "$WORK/image.hex" "$WORK/image.fromdis" | head >&2
  exit 1
fi

{ sed -n '2,6p' "$ROOT/scripts/veirblur.sh" | sed 's/^# /-- /; s/^#$/--/'
  cat <<EOF

/-!
The 3x3 blur compiled to RV64I by VeIR's own backend, as \`scripts/veirblur.sh\` emits it.

**Generated. Do not edit.** The source is \`scripts/genblur.py\` and the chain that turns it into
these words is in that script's header, along with what is third-party about it and what is not.

$N instructions: a four-instruction prologue pointing the function at the testbench's frame, the
$(( N - 5 ))-instruction \`blur\` itself, and a halt.
-/

namespace CircuitHdl

/-- The instruction image, one word per entry, as \`RiscvModel.fetch\` indexes it.

The disassembly beside each word is \`llvm-objdump\`'s, and is a comment: Lean reads the words.
A byte offset rather than a word index labels each line, since that is what the branch targets
in the listing are expressed in. -/
def veirBlurProgram : List (BitVec 32) := [
EOF
  awk -F'\t' -v n="$N" '
    $1 == "" { printf "  -- %s:\n", substr($3, 7); next }
    { k++
      printf "  0x%s%s  -- %3s  %s\n", $2, (k < n ? "," : " "), $1, $3 }' "$WORK/image.lst"
  printf '  ]\n\nend CircuitHdl\n'
} > "$WORK/BlurVeirProgram.lean"

if [ -f "$OUT" ] && diff -q "$OUT" "$WORK/BlurVeirProgram.lean" > /dev/null; then
  echo "veirblur.sh: $N instructions, up to date"
else
  cp "$WORK/BlurVeirProgram.lean" "$OUT"
  echo "veirblur.sh: $N instructions, wrote $OUT"
fi
