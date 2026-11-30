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
# compiler binaries nor LLVM 15 can be assumed present. It is therefore capable of going stale
# -- editing scripts/genblur.py without regenerating leaves Lean checking the previous program.
# Run this after touching the generator. Not part of `lake test`, same reason as arccheck.sh.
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
# Two things about the backend are load-bearing and were each found by hitting them:
#
#  * `llvm.select` lowers to `CZERO_EQZ`, which is the Zicond extension. LLVM 15 does not know
#    the instruction and RV64I certainly does not have it, and there is no flag to pick the
#    target features. So genblur.py expresses its four clamps out of `llvm.zext` of an `icmp`
#    instead, which the backend turns into `xor`/`sltiu` -- plain RV64I, and the same idiom the
#    hand-written program uses.
#  * block argument names have to be unique across the whole module, not merely within a block.
#
# `--only-section=.text` is why the halt is re-prefixed with `.text`: llc ends a function with a
# `.section ".note.GNU-stack"` directive, and anything appended after it lands in that section
# and is dropped by objcopy. That produced an image one instruction short, which ran off the end
# of the program rather than halting.

set -e

cd "$(dirname "$0")/.."
ROOT=$(pwd)
OUT=$ROOT/CircuitHdlTest/Riscv/BlurVeirProgram.lean
WORK=${TMPDIR:-/tmp}/veirblur.$$
mkdir -p "$WORK"
trap 'rm -rf "$WORK"' EXIT

VEIR=${VEIR:-$ROOT/../veir}
LLVM=${LLVM:-/usr/lib/llvm-15}
VO=$VEIR/.lake/build/bin/veir-opt
V2M=$VEIR/.lake/build/bin/veir2mir

for t in "$VO" "$V2M" "$LLVM/bin/llc" "$LLVM/bin/llvm-mc" "$LLVM/bin/llvm-objcopy"; do
  [ -x "$t" ] || { echo "veirblur.sh: missing $t" >&2; exit 1; }
done

FLAGS="-mtriple=riscv64-unknown-linux-gnu -target-abi=lp64d"
# `-p=riscv` stops before register allocation, so these are the passes that finish the job.
# llvm-15 spells several of them differently from later releases; riscv-post-ra-expand-pseudo
# does not exist here and is only needed for large stack frames, which a leaf function has none
# of.
PASSES=phi-node-elimination,twoaddressinstruction,simple-register-coalescing,greedy
PASSES=$PASSES,virtregrewriter,prologepilog,postrapseudos,riscv-expand-pseudo

python3 -I "$ROOT/scripts/genblur.py" > "$WORK/blur.mlir"
"$VO" "$WORK/blur.mlir" -p=riscv > "$WORK/blur.riscv.mlir"
"$V2M" "$WORK/blur.riscv.mlir" > "$WORK/blur.mir"
"$LLVM/bin/llc" "$WORK/blur.mir" $FLAGS -x mir -run-pass=$PASSES -o "$WORK/blur.lowered.mir" 2>/dev/null
"$LLVM/bin/llc" "$WORK/blur.lowered.mir" $FLAGS -x mir -start-after=riscv-expand-pseudo \
  -o "$WORK/blur.s" 2>/dev/null

# The frame the core's testbench attaches: input pixels at word 0, output at word 20. `jal ra`
# leaves the return address on the jump to the halt, so the halt is the last word of the image
# and `blurInstrs` can find it without being told where it is.
{ printf '\t.text\n_start:\n\tli a0, 0\n\tli a1, 160\n\tjal ra, blur\n\tj halt\n'
  sed -n '/^blur:/,$p' "$WORK/blur.s" | grep -v '\.section'
  printf '\t.text\nhalt:\n\tj halt\n'
} > "$WORK/image.s"

"$LLVM/bin/llvm-mc" -triple=riscv64 -filetype=obj "$WORK/image.s" -o "$WORK/image.o"
"$LLVM/bin/llvm-objcopy" -O binary --only-section=.text "$WORK/image.o" "$WORK/image.bin"
od -An -tx4 -v "$WORK/image.bin" | tr -s ' ' '\n' | grep -v '^$' > "$WORK/image.hex"
N=$(wc -l < "$WORK/image.hex")

# Disassemble, so the committed file shows instructions rather than 155 opaque words. The words
# are reassembled from objdump's own little-endian byte columns and then checked against the
# binary objcopy produced: two routes to the same image, and a disagreement means the listing
# describes something other than what Lean will execute.
"$LLVM/bin/llvm-objdump" -d "$WORK/image.o" > "$WORK/image.dis"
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
