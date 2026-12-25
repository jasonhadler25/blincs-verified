#!/usr/bin/env python3
"""
End-user local Z3 binary verifier for the compiled Volatile BLINCS (Option 3 + Design X) executable.

Verifies ALL 14 linked straight-line ARM64 NEON machine-code kernels directly inside
`target/release/blincs` on disk:
  1.  blincs_ct_eq24             (full 384-bit Z3 UNSAT + 0 branches)
  2.  blincs_validate_shape4     (full 32-bit Z3 UNSAT across all 2^32 Option 3 headers)
  3.  blincs_parse_x32           (full 256-bit Z3 UNSAT: byte-aligned 11x12-bit + J64)
  4.  blincs_vk_commit_24        (7-round BLAKE3f flags=0x0B "BLINCS-VK-v1" Z3 UNSAT)
  5.  blincs_thash_raw32         (7-round BLAKE3f flags=0x1B Z3 UNSAT + CT)
  6.  blincs_thash_16            (7-round BLAKE3f flags=0x1B Z3 UNSAT + CT, symbolic block_len)
  7.  blincs_thash_32            (7-round BLAKE3f flags=0x1B Z3 UNSAT + CT, symbolic block_len)
  8.  blincs_thash_raw32_x4      (4-way NEON zero-msg BLAKE3f Z3 UNSAT + CT)
  9.  blincs_thash_16_x4         (4-way NEON parallel BLAKE3f Z3 UNSAT + CT)
  10. blincs_thash_16_x4_mk      (4-way NEON multi-key BLAKE3f Z3 UNSAT + CT)
  11. blincs_thash_raw32_x8      (dual-4x interleaved 8-way NEON zero-msg BLAKE3f Z3 UNSAT + CT)
  12. blincs_thash_16_in16_x8    (dual-4x interleaved 8-way NEON 16B-input BLAKE3f Z3 UNSAT + CT)
  13. blincs_thash_16_in32_x8    (dual-4x interleaved 8-way NEON 32B-input BLAKE3f Z3 UNSAT + CT)
  14. blincs_thash_16_x8         (dual-4x interleaved 8-way NEON 64B-block BLAKE3f Z3 UNSAT + CT)
  15. blincs_thash_16_x8_mk      (dual-4x interleaved 8-way NEON multi-key BLAKE3f Z3 UNSAT + CT)

Plus:
  - 5 tampered-binary negative controls (mutating real machine-code bytes in a disposable copy of
    `target/release/blincs` MUST be rejected by Z3!).
  - Independent Z3 mathematical proofs of SME2-contiguous Design X (8 <= H <= 46):
    all 9 tweak domains pairwise disjoint (36/36 unordered pairs UNSAT) + within-domain injectivity!
"""
from __future__ import annotations
import os
import random
import shutil
import sys
import tempfile
import time
from typing import Dict, List, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import z3
from arm64_sym import (
    Arm64Machine,
    Ptr,
    Region,
    bv32,
    bv64,
    extract_function_insns,
    pack_le,
)

IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
MSG_PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
FLAGS_VK = 0x0B
FLAGS_THASH = 0x1B


def z3_must_unsat(lhs: z3.BitVecRef, rhs: z3.BitVecRef, label: str, timeout_ms: int = 30000) -> None:
    if z3.eq(lhs, rhs):
        return
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    s.add(lhs != rhs)
    res = s.check()
    if res != z3.unsat:
        m = s.model() if res == z3.sat else None
        raise AssertionError(f"Z3 proof FAILED ({res}) for {label}; model={m}")


# ---------------------------------------------------------------------------
# Normative Option 3 + Design X Z3 Specifications
# ---------------------------------------------------------------------------

def spec_validate_shape4(w: z3.BitVecRef) -> z3.BitVecRef:
    ver_ok = z3.LShR(w, 27) == bv32(1)
    has_ehi = (z3.LShR(w, 26) & bv32(1)) == bv32(1)
    d = (w & bv32(3)) + bv32(1)
    h0 = z3.LShR(w, 2) & bv32(0x3F)
    h1 = z3.LShR(w, 8) & bv32(0x3F)
    h2 = z3.LShR(w, 14) & bv32(0x3F)
    h3 = z3.LShR(w, 20) & bv32(0x3F)
    ok0 = z3.And(z3.UGE(h0, bv32(1)), z3.ULE(h0, bv32(40)))
    ok1 = z3.If(z3.UGT(d, bv32(1)), z3.And(z3.UGE(h1, bv32(1)), z3.ULE(h1, bv32(40))), h1 == bv32(0))
    ok2 = z3.If(z3.UGT(d, bv32(2)), z3.And(z3.UGE(h2, bv32(1)), z3.ULE(h2, bv32(40))), h2 == bv32(0))
    ok3 = z3.If(z3.UGT(d, bv32(3)), z3.And(z3.UGE(h3, bv32(1)), z3.ULE(h3, bv32(40))), h3 == bv32(0))
    H = h0 + h1 + h2 + h3
    h_ok = z3.And(z3.UGE(H, bv32(8)), z3.ULE(H, bv32(46)))
    ehi_ok = z3.Implies(has_ehi, z3.And(z3.UGE(h0, bv32(18)), z3.UGT(H, h0 + bv32(13))))
    return z3.If(z3.And(ver_ok, ok0, ok1, ok2, ok3, h_ok, ehi_ok), bv32(1), bv32(0))


# ---------------------------------------------------------------------------
# Sound Fingerprint-Guided Z3 Congruence Certifier for 7-Round Stock BLAKE3f
# ---------------------------------------------------------------------------

def eval_ast_concrete(expr: z3.BitVecRef, envs: List[Dict[int, int]], cache: Dict[int, Tuple[int, ...]]) -> Tuple[int, ...]:
    eid = expr.get_id()
    if eid in cache:
        return cache[eid]
    stack: List[Tuple[z3.ExprRef, bool]] = [(expr, False)]
    while stack:
        node, visited = stack.pop()
        nid = node.get_id()
        if nid in cache:
            continue
        if not visited:
            if z3.is_bv_value(node):
                v = node.as_long()
                cache[nid] = tuple(v for _ in envs)
                continue
            if node.num_args() == 0:
                cache[nid] = tuple(env[nid] for env in envs)
                continue
            stack.append((node, True))
            for i in range(node.num_args()):
                ch = node.arg(i)
                if ch.get_id() not in cache:
                    stack.append((ch, False))
        else:
            kind = node.decl().kind()
            sz = node.size()
            mask = (1 << sz) - 1
            ch_vals = [cache[node.arg(i).get_id()] for i in range(node.num_args())]
            res = []
            for k in range(len(envs)):
                if kind == z3.Z3_OP_BADD:
                    acc = 0
                    for cv in ch_vals:
                        acc = (acc + cv[k]) & mask
                    res.append(acc)
                elif kind == z3.Z3_OP_BSUB:
                    res.append((ch_vals[0][k] - ch_vals[1][k]) & mask)
                elif kind == z3.Z3_OP_BXOR:
                    acc = 0
                    for cv in ch_vals:
                        acc ^= cv[k]
                    res.append(acc)
                elif kind == z3.Z3_OP_BOR:
                    acc = 0
                    for cv in ch_vals:
                        acc |= cv[k]
                    res.append(acc)
                elif kind == z3.Z3_OP_BAND:
                    acc = mask
                    for cv in ch_vals:
                        acc &= cv[k]
                    res.append(acc)
                elif kind == z3.Z3_OP_BSHL:
                    res.append((ch_vals[0][k] << ch_vals[1][k]) & mask)
                elif kind == z3.Z3_OP_BLSHR:
                    res.append(ch_vals[0][k] >> ch_vals[1][k])
                elif kind == z3.Z3_OP_ROTATE_RIGHT:
                    n = node.params()[0] % sz
                    x = ch_vals[0][k]
                    res.append(((x >> n) | ((x << (sz - n)) & mask)) & mask)
                elif kind == z3.Z3_OP_EXT_ROTATE_RIGHT:
                    n = ch_vals[1][k] % sz
                    x = ch_vals[0][k]
                    res.append(((x >> n) | ((x << (sz - n)) & mask)) & mask)
                elif kind == z3.Z3_OP_ROTATE_LEFT:
                    n = node.params()[0] % sz
                    x = ch_vals[0][k]
                    res.append((((x << n) & mask) | (x >> (sz - n))) & mask)
                elif kind == z3.Z3_OP_EXT_ROTATE_LEFT:
                    n = ch_vals[1][k] % sz
                    x = ch_vals[0][k]
                    res.append((((x << n) & mask) | (x >> (sz - n))) & mask)
                elif kind == z3.Z3_OP_EXTRACT:
                    hi, lo = node.params()
                    res.append((ch_vals[0][k] >> lo) & ((1 << (hi - lo + 1)) - 1))
                elif kind == z3.Z3_OP_CONCAT:
                    acc = 0
                    for ci, cv in enumerate(ch_vals):
                        w = node.arg(ci).size()
                        acc = (acc << w) | cv[k]
                    res.append(acc)
                elif kind == z3.Z3_OP_ZERO_EXT:
                    res.append(ch_vals[0][k])
                else:
                    raise ValueError(f"Unhandled Z3 op kind {kind} in {node.decl()}")
            cache[nid] = tuple(res)
    return cache[eid]


def collect_subnodes_by_fp(
    roots: List[z3.BitVecRef],
    envs: List[Dict[int, int]],
    eval_cache: Dict[int, Tuple[int, ...]],
) -> Tuple[Dict[Tuple[int, ...], List[z3.BitVecRef]], Dict[int, z3.BitVecRef]]:
    seen: Dict[int, z3.BitVecRef] = {}
    stack = list(roots)
    while stack:
        n = stack.pop()
        nid = n.get_id()
        if nid in seen:
            continue
        seen[nid] = n
        for i in range(n.num_args()):
            stack.append(n.arg(i))
    by_fp: Dict[Tuple[int, ...], List[z3.BitVecRef]] = {}
    for nid, n in seen.items():
        if z3.is_bv(n) and n.size() == 32:
            fp = eval_ast_concrete(n, envs, eval_cache)
            by_fp.setdefault(fp, []).append(n)
    return by_fp, seen


def rewrite_dag(expr: z3.BitVecRef, repl: Dict[int, z3.BitVecRef], memo: Dict[int, z3.BitVecRef]) -> z3.BitVecRef:
    eid = expr.get_id()
    if eid in memo:
        return memo[eid]
    stack: List[Tuple[z3.ExprRef, bool]] = [(expr, False)]
    while stack:
        n, vis = stack.pop()
        nid = n.get_id()
        if nid in memo:
            continue
        if nid in repl:
            memo[nid] = repl[nid]
            continue
        if n.num_args() == 0:
            memo[nid] = n
            continue
        if not vis:
            stack.append((n, True))
            for i in range(n.num_args()):
                if n.arg(i).get_id() not in memo:
                    stack.append((n.arg(i), False))
        else:
            new_args = [memo[n.arg(i).get_id()] for i in range(n.num_args())]
            if all(z3.eq(new_args[i], n.arg(i)) for i in range(len(new_args))):
                memo[nid] = n
            else:
                kind = n.decl().kind()
                if kind == z3.Z3_OP_EXTRACT:
                    hi, lo = n.params()
                    memo[nid] = z3.Extract(hi, lo, new_args[0])
                elif kind == z3.Z3_OP_ZERO_EXT:
                    memo[nid] = z3.ZeroExt(n.params()[0], new_args[0])
                elif kind == z3.Z3_OP_ROTATE_RIGHT:
                    memo[nid] = z3.RotateRight(new_args[0], n.params()[0])
                elif kind == z3.Z3_OP_ROTATE_LEFT:
                    memo[nid] = z3.RotateLeft(new_args[0], n.params()[0])
                elif kind == z3.Z3_OP_CONCAT:
                    memo[nid] = z3.Concat(*new_args)
                else:
                    memo[nid] = n.decl()(*new_args)
    return memo[eid]


def prove_blake3_lane_congruent(
    bin_words: List[z3.BitVecRef],
    cv_words: List[z3.BitVecRef],
    m_words: List[z3.BitVecRef],
    tweak: z3.BitVecRef,
    block_len: z3.BitVecRef,
    flags: int,
    label: str,
    input_vars: List[z3.BitVecRef],
) -> int:
    rng = random.Random(0xB11C5_20261224)
    n_trials = 3
    envs: List[Dict[int, int]] = [{} for _ in range(n_trials)]
    for v in input_vars:
        sz = v.size()
        vid = v.get_id()
        for t in range(n_trials):
            envs[t][vid] = rng.getrandbits(sz)

    eval_cache: Dict[int, Tuple[int, ...]] = {}
    by_fp, _keep_seen = collect_subnodes_by_fp(bin_words, envs, eval_cache)
    keep_fresh: List[z3.BitVecRef] = []
    fresh_defs: Dict[int, Tuple[z3.BitVecRef, z3.BitVecRef]] = {}
    repl: Dict[int, z3.BitVecRef] = {}
    rw_memo: Dict[int, z3.BitVecRef] = {}
    unsat_count = 0
    step_id = 0

    def collect_fresh_hyps(exprs: List[z3.BitVecRef], max_depth: int = 2) -> List[z3.BoolRef]:
        hyps: List[z3.BoolRef] = []
        seen_f: set[int] = set()
        frontier = list(exprs)
        for _ in range(max_depth):
            next_frontier: List[z3.BitVecRef] = []
            stack = list(frontier)
            visited: set[int] = set()
            while stack:
                n = stack.pop()
                nid = n.get_id()
                if nid in visited:
                    continue
                visited.add(nid)
                if nid in fresh_defs and nid not in seen_f:
                    seen_f.add(nid)
                    fv, fdef = fresh_defs[nid]
                    hyps.append(fv == fdef)
                    next_frontier.append(fdef)
                for i in range(n.num_args()):
                    stack.append(n.arg(i))
            frontier = next_frontier
            if not frontier:
                break
        return hyps

    def z3_eq_with_hyps(lhs: z3.BitVecRef, rhs: z3.BitVecRef, label_tag: str) -> None:
        try:
            z3_must_unsat(lhs, rhs, label_tag, timeout_ms=4000)
            return
        except AssertionError:
            pass
        # Fallback: unfold up to 2 hops of Z3-verified fresh-variable equalities (handles Clang
        # constant reassociation such as (a+b+C1)+C2 -> (a+b)+(C1+C2) in vk_commit_24!).
        hyps = collect_fresh_hyps([lhs, rhs], max_depth=3)
        if not hyps:
            raise AssertionError(f"Z3 proof FAILED for {label_tag}")
        s = z3.Solver()
        s.set("timeout", 30000)
        for h in hyps:
            s.add(h)
        s.add(lhs != rhs)
        res = s.check()
        if res != z3.unsat:
            raise AssertionError(f"Z3 proof FAILED ({res}) for {label_tag} even with {len(hyps)} congruence hyps")

    def anchor(spec_expr: z3.BitVecRef, tag: str) -> z3.BitVecRef:
        nonlocal unsat_count, step_id, rw_memo
        simp = z3.simplify(spec_expr)
        if z3.is_bv_value(simp):
            return simp
        fp = eval_ast_concrete(spec_expr, envs, {})
        cands = by_fp.get(fp, [])
        if not cands:
            return spec_expr
        fresh = z3.BitVec(f"{label}_{tag}_{step_id}", 32)
        keep_fresh.append(fresh)
        step_id += 1
        for t in range(n_trials):
            envs[t][fresh.get_id()] = fp[t]
        matched_any = False
        for c in cands:
            cid = c.get_id()
            c_rw = rewrite_dag(c, repl, rw_memo)
            try:
                z3_eq_with_hyps(c_rw, spec_expr, f"{label}:{tag}")
            except AssertionError:
                continue
            repl[cid] = fresh
            matched_any = True
            unsat_count += 1
        if not matched_any:
            return spec_expr
        fresh_defs[fresh.get_id()] = (fresh, spec_expr)
        rw_memo = {}
        return fresh

    m = list(m_words)
    s: List[z3.BitVecRef] = [
        cv_words[0], cv_words[1], cv_words[2], cv_words[3],
        cv_words[4], cv_words[5], cv_words[6], cv_words[7],
        bv32(IV[0]), bv32(IV[1]), bv32(IV[2]), bv32(IV[3]),
        z3.Extract(31, 0, tweak), z3.Extract(63, 32, tweak),
        block_len, bv32(flags) if isinstance(flags, int) else flags,
    ]

    def g_step(a: int, b: int, c: int, d: int, mx: z3.BitVecRef, my: z3.BitVecRef, r: int, gi: int):
        s[a] = anchor(s[a] + s[b] + mx, f"r{r}g{gi}_a1")
        s[d] = anchor(z3.RotateRight(s[d] ^ s[a], 16), f"r{r}g{gi}_d1")
        s[c] = anchor(s[c] + s[d], f"r{r}g{gi}_c1")
        s[b] = anchor(z3.RotateRight(s[b] ^ s[c], 12), f"r{r}g{gi}_b1")
        s[a] = anchor(s[a] + s[b] + my, f"r{r}g{gi}_a2")
        s[d] = anchor(z3.RotateRight(s[d] ^ s[a], 8), f"r{r}g{gi}_d2")
        s[c] = anchor(s[c] + s[d], f"r{r}g{gi}_c2")
        s[b] = anchor(z3.RotateRight(s[b] ^ s[c], 7), f"r{r}g{gi}_b2")

    for r in range(7):
        g_step(0, 4,  8, 12, m[0],  m[1],  r, 0)
        g_step(1, 5,  9, 13, m[2],  m[3],  r, 1)
        g_step(2, 6, 10, 14, m[4],  m[5],  r, 2)
        g_step(3, 7, 11, 15, m[6],  m[7],  r, 3)
        g_step(0, 5, 10, 15, m[8],  m[9],  r, 4)
        g_step(1, 6, 11, 12, m[10], m[11], r, 5)
        g_step(2, 7,  8, 13, m[12], m[13], r, 6)
        g_step(3, 4,  9, 14, m[14], m[15], r, 7)
        if r < 6:
            m = [m[idx] for idx in MSG_PERM]

    for i, bw in enumerate(bin_words):
        bw_rw = rewrite_dag(bw, repl, rw_memo)
        spec_out = s[i] ^ s[i + 8]
        got_fp = eval_ast_concrete(bw_rw, envs, {})
        exp_fp = eval_ast_concrete(spec_out, envs, {})
        if got_fp != exp_fp:
            raise AssertionError(
                f"Concrete counterexample for {label}:out[{i}]: "
                f"bin=0x{got_fp[0]:08x} != spec=0x{exp_fp[0]:08x}"
            )
        z3_eq_with_hyps(bw_rw, spec_out, f"{label}:out[{i}]")
        unsat_count += 1
    return unsat_count

# ---------------------------------------------------------------------------
# All 15 Executable Kernel Proofs (1x, 4x, and Dual-4x Interleaved 8x NEON!)
# ---------------------------------------------------------------------------

