#!/usr/bin/env python3
# This file is licensed under the Apache License v2.0 with LLVM Exceptions.
# See https://llvm.org/LICENSE.txt for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates
"""Emit the 3x3 blur as LLVM-dialect MLIR, for VeIR's RISC-V backend to compile.

The same computation `CircuitHdl/Examples/Blur.lean` does in hardware and
`CircuitHdlTest/Riscv/Blur.lean` does as hand-written RV64I: one 0x00RRGGBB pixel per
doubleword, input frame at one pointer and output at another, edge pixels replicated.

A generator rather than a hand-written file because the nine taps are 120-odd operations in
generic MLIR; the loop structure stays readable this way. Everything is i64 and every address is
a byte offset computed by shifting, so nothing here needs a multiply -- the core this is aimed at
is RV64I with no M extension, and `w * 8` is not a power of two at `w = 5`.

The clamping is computed at run time, in the emitted code, for the reason the hand-written
program clamps at run time: an unrolled program would take its edge replication from the same
`clampIdx` the comparison is against, and a convention both sides follow cannot be checked by
comparing them.
"""

W, H = 5, 4
WB = W * 8                      # bytes in a row

# LLVM dialect predicate numbering, confirmed against the backend: 6 lowered to `bltu`.
EQ, ULT = 0, 6

out = []
n = [0]


def v():
    n[0] += 1
    return f"%v{n[0]}"


def emit(line):
    out.append("    " + line)


def const(k):
    r = v()
    emit(f'{r} = "llvm.mlir.constant"() <{{value = {k} : i64}}> : () -> i64')
    return r


def bin2(name, x, y):
    r = v()
    emit(f'{r} = "{name}"({x}, {y}) : (i64, i64) -> i64')
    return r


def icmp(pred, x, y):
    r = v()
    emit(f'{r} = "llvm.icmp"({x}, {y}) <{{predicate = {pred} : i64}}> : (i64, i64) -> i1')
    return r


def isZero(x, k):
    """`x == k` as an i64 that is one or zero.

    Not `llvm.select`: VeIR's instruction selector lowers a select to `CZERO_EQZ`, which is the
    Zicond extension. The core this targets is plain RV64I, so the four clamps below are written
    branchlessly out of this instead -- which is also what the backend makes of it, `xor`
    followed by `sltiu`, and what the hand-written program does by hand.
    """
    r = v()
    emit(f'{r} = "llvm.zext"({icmp(EQ, x, const(k))}) : (i1) -> i64')
    return r


def load(addr):
    p = v()
    emit(f'{p} = "llvm.inttoptr"({addr}) : (i64) -> !llvm.ptr')
    r = v()
    emit(f'{r} = "llvm.load"({p}) : (!llvm.ptr) -> i64')
    return r


def store(val, addr):
    p = v()
    emit(f'{p} = "llvm.inttoptr"({addr}) : (i64) -> !llvm.ptr')
    emit(f'"llvm.store"({val}, {p}) : (i64, !llvm.ptr) -> ()')


def br(args, dest):
    a = ", ".join(args)
    t = ", ".join("i64" for _ in args)
    emit(f'"llvm.br"({a})[{dest}] : ({t}) -> ()')


def cond_br(c, targs, fargs, tdest, fdest):
    a = ", ".join([c] + targs + fargs)
    t = ", ".join(["i1"] + ["i64"] * (len(targs) + len(fargs)))
    seg = f"array<i32: 1, {len(targs)}, {len(fargs)}>"
    emit(f'"llvm.cond_br"({a})[{tdest}, {fdest}] '
         f'<{{operandSegmentSizes = {seg}}}> : ({t}) -> ()')


# The kernel, as the weight of each (row, col) of the 3x3 window, and the shift each weight is.
# Written here rather than imported: see the module docstring.
WEIGHT = [[1, 2, 1], [2, 4, 2], [1, 2, 1]]
SHIFT = {1: None, 2: 1, 4: 2}

out.append('"builtin.module"() ({')
out.append('  "llvm.func"() <{function_type = !llvm.func<void (ptr, ptr)>, '
           'sym_name = "blur"}> ({')
out.append('  ^bb0(%inp: !llvm.ptr, %outp: !llvm.ptr):')

bin_ = v()
emit(f'{bin_} = "llvm.ptrtoint"(%inp) : (!llvm.ptr) -> i64')
bout = v()
emit(f'{bout} = "llvm.ptrtoint"(%outp) : (!llvm.ptr) -> i64')
br([const(0), bin_, bout], "^row")

# ---- row loop: pick the two neighbouring row bases, replicating at the frame's edges --------
out.append('  ^row(%r: i64, %mid: i64, %ro: i64):')
rowBytes = const(WB)
# A row base one row out, pulled back to this row when there is no such row: the mask is all
# ones exactly at the frame's edge, so `and`ing it with the stride adds the row back.
mFirst = bin2("llvm.sub", const(0), isZero("%r", 0))
mLast = bin2("llvm.sub", const(0), isZero("%r", H - 1))
up = bin2("llvm.add", bin2("llvm.sub", "%mid", rowBytes), bin2("llvm.and", mFirst, rowBytes))
dn = bin2("llvm.sub", bin2("llvm.add", "%mid", rowBytes), bin2("llvm.and", mLast, rowBytes))
br([const(0), "%ro", up, "%mid", dn], "^col")

# ---- column loop: one output pixel a trip -----------------------------------------------
out.append('  ^col(%c: i64, %co: i64, %up: i64, %mb: i64, %dn: i64):')
one = const(1)
# The column clamps need no mask: the correction is one either way, which is what the indicator
# already is. `c - 1 + (c == 0)` and `c + 1 - (c == W-1)`.
cl = bin2("llvm.add", bin2("llvm.sub", "%c", one), isZero("%c", 0))
cr = bin2("llvm.sub", bin2("llvm.add", "%c", one), isZero("%c", W - 1))
three = const(3)
cols = [bin2("llvm.shl", cl, three),
        bin2("llvm.shl", "%c", three),
        bin2("llvm.shl", cr, three)]

mask = const(0xFF)
accs = [const(0), const(0), const(0)]
for i, rb in enumerate(["%up", "%mb", "%dn"]):
    for j, cb in enumerate(cols):
        val = load(bin2("llvm.add", rb, cb))
        sh = SHIFT[WEIGHT[i][j]]
        for ch in range(3):
            x = val if ch == 0 else bin2("llvm.lshr", val, const(8 * ch))
            x = bin2("llvm.and", x, mask)
            if sh is not None:
                x = bin2("llvm.shl", x, const(sh))
            accs[ch] = bin2("llvm.add", accs[ch], x)

# The weights sum to 16, so the divide is a shift by four.
four = const(4)
chans = [bin2("llvm.lshr", a, four) for a in accs]
packed = chans[0]
for ch in (1, 2):
    packed = bin2("llvm.or", packed, bin2("llvm.shl", chans[ch], const(8 * ch)))
store(packed, "%co")

nxtO = bin2("llvm.add", "%co", const(8))
nxtC = bin2("llvm.add", "%c", const(1))
cond_br(icmp(ULT, nxtC, const(W)),
        [nxtC, nxtO, "%up", "%mb", "%dn"], ["%r", "%mb", nxtO], "^col", "^rowend")

out.append('  ^rowend(%r2: i64, %mid2: i64, %o2: i64):')
nxtMid = bin2("llvm.add", "%mid2", const(WB))
nxtR = bin2("llvm.add", "%r2", const(1))
cond_br(icmp(ULT, nxtR, const(H)), [nxtR, nxtMid, "%o2"], [], "^row", "^done")

out.append('  ^done():')
emit('"llvm.return"() : () -> ()')
out.append('  }) : () -> ()')
out.append('}) : () -> ()')

print("\n".join(out))
