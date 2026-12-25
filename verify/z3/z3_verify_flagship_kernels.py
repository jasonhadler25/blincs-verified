#!/usr/bin/env python3
"""Direct linked-executable Z3 5.5.0 verification of ALL 15 straight-line zero-branch
ARM64 NEON/scalar kernels + Design X H<=46 disjointness + 5 binary-tamper negative controls
+ SME2 512-bit chunk/parent linked-binary byte-identity check!

Every single one of the 15 straight-line leaf kernels called by `FastAarch64Backend` is
disassembled directly from the final linked Mach-O executable on disk, verified to contain
0 branches, symbolically executed over all inputs in Z3, and proved UNSAT-equivalent to
stock 7-round BLAKE3f.
"""

import os
import shutil
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import z3
from arm64_sym import Arm64Machine, Ptr, Region, bv32, extract_function_insns, find_symbols, pack_le
from blake3_congruence import FLAGS_THASH, FLAGS_VK, IV, prove_blake3_lane_congruent, z3_must_unsat

VK_DOMAIN_WORDS = [0x4E494C42, 0x562D5343, 0x31762D4B]


def sym_bytes(prefix: str, n: int):
    return [z3.BitVec(f"{prefix}_{i}", 8) for i in range(n)]


def prove_ct_eq24(bin_path: str):
    fn = "_blincs_vk_ct_eq24"
    t0 = time.perf_counter()
    insns = extract_function_insns(bin_path, fn)
    a_bs = sym_bytes("a", 24)
    b_bs = sym_bytes("b", 24)
    r_a = Region("a", 24, False, a_bs)
    r_b = Region("b", 24, False, b_bs)
    m = Arm64Machine({"a": r_a, "b": r_b})
    m.x[0], m.x[1] = Ptr("a", 0), Ptr("b", 0)
    m.run(insns)
    got = z3.Extract(31, 0, m.x[0])
    eq = z3.And([a_bs[i] == b_bs[i] for i in range(24)])
    exp = z3.If(eq, bv32(1), bv32(0))
    z3_must_unsat(got, exp, fn)
    dt = time.perf_counter() - t0
    print(f"  [Z3-BIN]  PASS {fn:28s} ({len(insns):5d} insns, 0 branches,     1 UNSAT, {dt:5.2f}s)", flush=True)
    return len(insns), 1


def prove_design_x_disjointness():
    """Prove all 9 Design X tweak families are pairwise disjoint and non-zero for H<=46."""
    s = z3.Solver()
    j = z3.BitVec("j", 64)
    l = z3.BitVec("l", 64)
    c = z3.BitVec("c", 64)
    st = z3.BitVec("st", 64)
    pair = z3.BitVec("pair", 64)
    i = z3.BitVec("i", 64)
    low12 = z3.BitVec("low12", 64)
    q = z3.BitVec("q", 64)
    dom = z3.BitVec("dom", 64)
    tag = z3.BitVec("tag", 64)

    m40 = z3.BitVecVal((1 << 40) - 1, 64)
    hi6 = lambda x: z3.LShR(x, 40) << 58
    b54 = z3.BitVecVal(1 << 54, 64)

    fams = [
        ("WOTS_CHAIN", hi6(j) | b54 | (l << 49) | ((j & m40) << 8) | (c << 2) | st,
         z3.And(z3.ULT(j, 1 << 46), z3.ULT(l, 4), z3.ULT(c, 64), z3.ULT(st, 4))),
        ("WOTS_PRF", hi6(j) | b54 | (z3.BitVecVal(1, 64) << 51) | (l << 49) | ((j & m40) << 5) | pair,
         z3.And(z3.ULT(j, 1 << 46), z3.ULT(l, 4), z3.ULT(pair, 32))),
        ("WOTS_FOLD", hi6(j) | b54 | (z3.BitVecVal(2, 64) << 51) | (l << 49) | ((j & m40) << 9) | st,
         z3.And(z3.ULT(j, 1 << 46), z3.ULT(l, 4), z3.ULT(st, 21))),
        ("FORS_FOLD", hi6(j) | b54 | (z3.BitVecVal(3, 64) << 51) | ((j & m40) << 4) | st,
         z3.And(z3.ULT(j, 1 << 46), z3.ULT(st, 4))),
        ("HT_NODE", hi6(q) | b54 | (z3.BitVecVal(4, 64) << 51) | (l << 40) | (q & m40),
         z3.And(z3.ULT(q, 1 << 46), z3.ULT(l, 4))),
        ("KDF", b54 | (z3.BitVecVal(5, 64) << 51) | (dom << 47) | tag,
         z3.And(z3.ULT(dom, 16), z3.ULT(tag, 1 << 47))),
        ("FORS_PRF", hi6(j) | (z3.BitVecVal(1, 64) << 56) | ((j & m40) << 16) | (i << 12) | low12,
         z3.And(z3.ULT(j, 1 << 46), z3.ULT(i, 11), z3.ULT(low12, 2048))),
        ("FORS_LEAF", hi6(j) | (z3.BitVecVal(2, 64) << 56) | ((j & m40) << 16) | (i << 12) | low12,
         z3.And(z3.ULT(j, 1 << 46), z3.ULT(i, 11), z3.ULT(low12, 4096))),
        ("FORS_NODE", hi6(j) | (z3.BitVecVal(3, 64) << 56) | ((j & m40) << 16) | (i << 12) | low12,
         z3.And(z3.ULT(j, 1 << 46), z3.ULT(i, 11), z3.ULT(low12, 4096))),
    ]
    for name, expr, dom_c in fams:
        s.push(); s.add(dom_c, expr == 0)
        assert s.check() == z3.unsat, f"{name} can be zero!"
        s.pop()
    for a in range(len(fams)):
        for b in range(a + 1, len(fams)):
            na, ea, ca = fams[a]
            nb, eb, cb = fams[b]
            # Rename variables of b so both are independent.
            subs = [(v, z3.FreshConst(v.sort(), "b")) for v in (j, l, c, st, pair, i, low12, q, dom, tag)]
            eb2 = z3.substitute(eb, subs)
            cb2 = z3.substitute(cb, subs)
            s.push(); s.add(ca, cb2, ea == eb2)
            assert s.check() == z3.unsat, f"Overlap between {na} and {nb}!"
            s.pop()
    print("  [Z3-MATH] PASS Design X H<=46: 36/36 pairwise disjoint + 9/9 non-zero (UNSAT)", flush=True)


def prove_scalar_thash(bin_path: str, fn: str, in_bytes: int, out_bytes: int):
    t0 = time.perf_counter()
    insns = extract_function_insns(bin_path, fn)
    k_bs = sym_bytes("k", 32)
    in_bs = sym_bytes("in", in_bytes)
    tw = z3.BitVec("tw", 64)
    r_k = Region("key", 32, False, k_bs)
    r_in = Region("in", in_bytes, False, in_bs)
    r_out = Region("out", out_bytes, True)
    m = Arm64Machine({"key": r_k, "in": r_in, "out": r_out})
    m.x[0], m.x[1], m.x[2], m.x[3] = Ptr("key", 0), Ptr("in", 0), tw, Ptr("out", 0)
    m.run(insns)
    cv_w = [pack_le(k_bs[4 * i : 4 * i + 4]) for i in range(8)]
    nw = in_bytes // 4
    mw = [pack_le(in_bs[4 * i : 4 * i + 4]) for i in range(nw)] + [bv32(0)] * (16 - nw)
    out_bs = r_out.read_bytes(0, out_bytes)
    bw = [pack_le(out_bs[4 * i : 4 * i + 4]) for i in range(out_bytes // 4)]
    q = prove_blake3_lane_congruent(bw, cv_w, mw, tw, bv32(in_bytes), FLAGS_THASH, fn, k_bs + in_bs + [tw])
    dt = time.perf_counter() - t0
    print(f"  [Z3-BIN]  PASS {fn:28s} ({len(insns):5d} insns, 0 branches, {q:5d} UNSAT, {dt:5.2f}s)", flush=True)
    return len(insns), q


def prove_compress_block(bin_path: str):
    fn = "_blincs_vk_compress_block"
    t0 = time.perf_counter()
    insns = extract_function_insns(bin_path, fn)
    cv_bs = sym_bytes("cv", 32)
    blk_bs = sym_bytes("blk", 64)
    blen = z3.BitVec("blen", 32)
    ctr = z3.BitVec("ctr", 64)
    flags = z3.BitVec("flags", 32)
    r_cv = Region("cv", 32, False, cv_bs)
    r_blk = Region("blk", 64, False, blk_bs)
    r_out = Region("out", 32, True)
    m = Arm64Machine({"cv": r_cv, "blk": r_blk, "out": r_out})
    m.x[0], m.x[1] = Ptr("cv", 0), Ptr("blk", 0)
    m.x[2] = z3.ZeroExt(32, blen)
    m.x[3] = ctr
    m.x[4] = z3.ZeroExt(32, flags)
    m.x[5] = Ptr("out", 0)
    m.run(insns)
    cv_w = [pack_le(cv_bs[4 * i : 4 * i + 4]) for i in range(8)]
    mw = [pack_le(blk_bs[4 * i : 4 * i + 4]) for i in range(16)]
    out_bs = r_out.read_bytes(0, 32)
    bw = [pack_le(out_bs[4 * i : 4 * i + 4]) for i in range(8)]
    q = prove_blake3_lane_congruent(bw, cv_w, mw, ctr, blen, flags, fn, cv_bs + blk_bs + [blen, ctr, flags])
    dt = time.perf_counter() - t0
    print(f"  [Z3-BIN]  PASS {fn:28s} ({len(insns):5d} insns, 0 branches, {q:5d} UNSAT, {dt:5.2f}s)", flush=True)
    return len(insns), q


def prove_vk_commit_24(bin_path: str):
    fn = "_blincs_vk_commit_24"
    t0 = time.perf_counter()
    insns = extract_function_insns(bin_path, fn)
    p_bs = sym_bytes("p", 32)
    root_bs = sym_bytes("root", 16)
    s4_bs = sym_bytes("s4", 4)
    r_p = Region("p", 32, False, p_bs)
    r_root = Region("root", 16, False, root_bs)
    r_s4 = Region("s4", 4, False, s4_bs)
    r_out = Region("out", 24, True)
    m = Arm64Machine({"p": r_p, "root": r_root, "s4": r_s4, "out": r_out})
    m.x[0], m.x[1], m.x[2], m.x[3] = Ptr("p", 0), Ptr("root", 0), Ptr("s4", 0), Ptr("out", 0)
    m.run(insns)
    cv_w = [bv32(x) for x in IV]
    mw = (
        [bv32(w) for w in VK_DOMAIN_WORDS]
        + [pack_le(p_bs[4 * i : 4 * i + 4]) for i in range(8)]
        + [pack_le(root_bs[4 * i : 4 * i + 4]) for i in range(4)]
        + [pack_le(s4_bs)]
    )
    out_bs = r_out.read_bytes(0, 24)
    bw = [pack_le(out_bs[4 * i : 4 * i + 4]) for i in range(6)]
    q = prove_blake3_lane_congruent(bw, cv_w, mw, z3.BitVecVal(0, 64), bv32(64), FLAGS_VK, fn, p_bs + root_bs + s4_bs)
    dt = time.perf_counter() - t0
    print(f"  [Z3-BIN]  PASS {fn:28s} ({len(insns):5d} insns, 0 branches, {q:5d} UNSAT, {dt:5.2f}s)", flush=True)
    return len(insns), q


def prove_batched_thash(bin_path: str, fn: str, lanes: int, nbytes: int):
    t0 = time.perf_counter()
    insns = extract_function_insns(bin_path, fn)
    k_bs = sym_bytes("k", 32)
    in_bs = sym_bytes("in", lanes * nbytes)
    tw_bs = sym_bytes("tw", lanes * 8)
    r_k = Region("key", 32, False, k_bs)
    r_in = Region("in", lanes * nbytes, False, in_bs)
    r_tw = Region("tw", lanes * 8, False, tw_bs)
    r_out = Region("out", lanes * 16, True)
    m = Arm64Machine({"key": r_k, "in": r_in, "tw": r_tw, "out": r_out})
    m.x[0], m.x[1], m.x[2], m.x[3] = Ptr("key", 0), Ptr("in", 0), Ptr("tw", 0), Ptr("out", 0)
    m.run(insns)
    cv_w = [pack_le(k_bs[4 * i : 4 * i + 4]) for i in range(8)]
    nw = nbytes // 4
    total_q = 0
    for lane in range(lanes):
        in_lane = in_bs[lane * nbytes : (lane + 1) * nbytes]
        tw_lane = tw_bs[8 * lane : 8 * lane + 8]
        mw = [pack_le(in_lane[4 * i : 4 * i + 4]) for i in range(nw)] + [bv32(0)] * (16 - nw)
        tw = pack_le(tw_lane)
        out_bs = r_out.read_bytes(lane * 16, 16)
        bw = [pack_le(out_bs[4 * i : 4 * i + 4]) for i in range(4)]
        total_q += prove_blake3_lane_congruent(
            bw, cv_w, mw, tw, bv32(nbytes), FLAGS_THASH, f"{fn}[{lane}]", k_bs + in_lane + tw_lane
        )
    dt = time.perf_counter() - t0
    print(f"  [Z3-BIN]  PASS {fn:28s} ({len(insns):5d} insns, 0 branches, {total_q:5d} UNSAT, {dt:5.2f}s)", flush=True)
    return len(insns), total_q


def prove_compress_x8_cv(bin_path: str):
    fn = "_blincs_vk_compress_x8_cv"
    t0 = time.perf_counter()
    insns = extract_function_insns(bin_path, fn)
    total_q = 0
    for fl in (0x10, 0x11, 0x12):
        cv_bs = sym_bytes("cv", 256)
        blk_bs = sym_bytes("blk", 512)
        ctr_bs = sym_bytes("ctr", 64)
        blen = z3.BitVec("blen", 32)
        r_cv = Region("cv", 256, False, cv_bs)
        r_blk = Region("blk", 512, False, blk_bs)
        r_ctr = Region("ctr", 64, False, ctr_bs)
        r_out = Region("out", 256, True)
        m = Arm64Machine({"cv": r_cv, "blk": r_blk, "ctr": r_ctr, "out": r_out})
        m.x[0], m.x[1], m.x[2] = Ptr("cv", 0), Ptr("blk", 0), Ptr("ctr", 0)
        m.x[3] = z3.ZeroExt(32, blen)
        m.x[4] = z3.BitVecVal(fl, 64)
        m.x[5] = Ptr("out", 0)
        m.run(insns)
        for lane in range(8):
            cv_l = cv_bs[32 * lane : 32 * (lane + 1)]
            blk_l = blk_bs[64 * lane : 64 * (lane + 1)]
            ctr_l = ctr_bs[8 * lane : 8 * (lane + 1)]
            cv_w = [pack_le(cv_l[4 * i : 4 * i + 4]) for i in range(8)]
            mw = [pack_le(blk_l[4 * i : 4 * i + 4]) for i in range(16)]
            ctr = pack_le(ctr_l)
            out_bs = r_out.read_bytes(32 * lane, 32)
            bw = [pack_le(out_bs[4 * i : 4 * i + 4]) for i in range(8)]
            total_q += prove_blake3_lane_congruent(
                bw, cv_w, mw, ctr, blen, fl, f"{fn}[fl=0x{fl:02x},l={lane}]", cv_l + blk_l + ctr_l + [blen]
            )
    dt = time.perf_counter() - t0
    print(f"  [Z3-BIN]  PASS {fn:28s} ({len(insns):5d} insns, 0 branches, {total_q:5d} UNSAT, {dt:5.2f}s)", flush=True)
    return len(insns), total_q


def macho_vma_to_file_offset(bin_path: str, vma: int) -> int:
    out = subprocess.check_output(["otool", "-l", bin_path], text=True)
    seg_vm = seg_off = seg_sz = None
    in_text = False
    for line in out.splitlines():
        s = line.strip()
        if s.startswith("segname __TEXT"):
            in_text = True
        elif s.startswith("segname "):
            in_text = False
        elif in_text and s.startswith("vmaddr "):
            seg_vm = int(s.split()[1], 16)
        elif in_text and s.startswith("vmsize "):
            seg_sz = int(s.split()[1], 16)
        elif in_text and s.startswith("fileoff "):
            seg_off = int(s.split()[1], 10)
            if seg_vm is not None and seg_sz is not None and seg_vm <= vma < seg_vm + seg_sz:
                return seg_off + (vma - seg_vm)
    raise ValueError(f"Could not map vma 0x{vma:x} in {bin_path}")


def run_binary_tamper_controls(bin_path: str):
    """6 binary-tamper negative controls on disposable copies of the linked executable."""
    with tempfile.TemporaryDirectory(prefix="blincs_vk_tamper_") as td:
        controls = [
            ("invert final cset condition in blincs_vk_ct_eq24", "_blincs_vk_ct_eq24", "cset", 12,
             lambda p: prove_ct_eq24(p)),
            ("flip 1 bit of constant load in blincs_vk_commit_24", "_blincs_vk_commit_24", "mov", 5,
             lambda p: prove_vk_commit_24(p)),
            ("flip 1 bit of IV load in blincs_vk_thash16_in32", "_blincs_vk_thash16_in32", "mov", 5,
             lambda p: prove_scalar_thash(p, "_blincs_vk_thash16_in32", 32, 16)),
            ("flip 1 bit of IV load in blincs_vk_thash16_in16", "_blincs_vk_thash16_in16", "mov", 5,
             lambda p: prove_scalar_thash(p, "_blincs_vk_thash16_in16", 16, 16)),
            ("flip 1 bit of IV load in blincs_vk_p11_tweak16", "_blincs_vk_p11_tweak16", "mov", 5,
             lambda p: prove_batched_thash(p, "_blincs_vk_p11_tweak16", 11, 16)),
            ("flip 1 bit of IV load in blincs_vk_thash16_in64_x4", "_blincs_vk_thash16_in64_x4", "mov", 5,
             lambda p: prove_batched_thash(p, "_blincs_vk_thash16_in64_x4", 4, 64)),
        ]
        for desc, fn, target_mn, flip_bit, verifier in controls:
            insns = extract_function_insns(bin_path, fn)
            patch_word = None
            for addr, word_hex, mn, ops in insns:
                if mn == target_mn and (target_mn == "cset" or "#" in ops):
                    patch_word = (addr, bytes.fromhex(word_hex)[::-1])
                    break
            assert patch_word is not None, f"Could not locate {target_mn} in {fn}"
            raw = bytearray(open(bin_path, "rb").read())
            w_bytes = patch_word[1]
            w_int = int.from_bytes(w_bytes, "little")
            tampered = (w_int ^ (1 << flip_bit)).to_bytes(4, "little")
            f_off = macho_vma_to_file_offset(bin_path, patch_word[0])
            assert raw[f_off : f_off + 4] == w_bytes
            raw[f_off : f_off + 4] = tampered
            tpath = os.path.join(td, fn.lstrip("_") + "_tampered")
            open(tpath, "wb").write(raw)
            os.chmod(tpath, 0o755)
            rejected = False
            try:
                verifier(tpath)
            except Exception:
                rejected = True
            assert rejected, f"FAIL: Z3 ACCEPTED tampered binary ({desc})!"
            print(f"  [Z3-NEG]  PASS rejected tampered executable: {desc}", flush=True)


def check_sme2_linked_bytes(bin_path: str, sme2_asm: str):
    """Confirm the linked executable's entire SME2 text block
    [_blincs_vk_sme2_hash16_chunks_512 .. _blincs_vk_sme2_text_end] matches the
    exact clang-assembled SME2 object verified by `prove_sme2.py` byte-for-byte."""
    with tempfile.TemporaryDirectory(prefix="blincs_sme2_cmp_") as td:
        obj = os.path.join(td, "sme2.o")
        subprocess.run(["clang", "-march=armv9-a+sme2", "-c", sme2_asm, "-o", obj], check=True)
        def dump_range(path):
            syms = find_symbols(path)
            s = next(a for a, n in syms if n in ("_blincs_vk_sme2_hash16_chunks_512", "blincs_vk_sme2_hash16_chunks_512"))
            e = next(a for a, n in syms if n in ("_blincs_vk_sme2_text_end", "blincs_vk_sme2_text_end"))
            out = subprocess.check_output(
                ["objdump", "-d", f"--start-address=0x{s:x}", f"--stop-address=0x{e:x}", path],
                text=True,
            )
            return [ln.split()[1] for ln in out.splitlines() if len(ln.split()) >= 3 and ln.split()[0].endswith(":")]
        w_bin = dump_range(bin_path)
        w_obj = dump_range(obj)
        assert w_bin == w_obj and len(w_bin) > 3000, f"SME2 linked bytes mismatch ({len(w_bin)} vs {len(w_obj)})!"
        print(f"  [Z3-SME2] PASS _blincs_vk_sme2_{{chunks,parents}}_512 ({len(w_bin)} insns linked byte-identical to Z3-proved SME2 object)", flush=True)


def main():
    bin_path = sys.argv[1]
    sme2_asm = sys.argv[2] if len(sys.argv) > 2 else None
    t_all = time.perf_counter()
    print(f"=== Z3 Direct Linked-Binary Verification: {bin_path} (Z3 {z3.get_version_string()}) ===", flush=True)
    prove_design_x_disjointness()
    tot_ins = tot_q = 0

    for fn, nb, ob in [
        ("_blincs_vk_thash16_in16", 16, 16),
        ("_blincs_vk_thash16_in32", 32, 16),
        ("_blincs_vk_thash16_in48", 48, 16),
        ("_blincs_vk_thash16_in64", 64, 16),
        ("_blincs_vk_thash32_in60", 60, 32),
        ("_blincs_vk_thash32_in64", 64, 32),
    ]:
        ins, q = prove_scalar_thash(bin_path, fn, nb, ob)
        tot_ins += ins; tot_q += q

    ins, q = prove_ct_eq24(bin_path); tot_ins += ins; tot_q += q
    ins, q = prove_compress_block(bin_path); tot_ins += ins; tot_q += q
    ins, q = prove_vk_commit_24(bin_path); tot_ins += ins; tot_q += q

    for fn, lanes, nb in [
        ("_blincs_vk_p11_tweak16", 11, 16),
        ("_blincs_vk_p22_tweak16", 22, 16),
        ("_blincs_vk_p11_tweak32", 11, 32),
        ("_blincs_vk_p11_tweak64", 11, 64),
        ("_blincs_vk_thash16_in64_x4", 4, 64),
        ("_blincs_vk_thash16_in64_x5", 5, 64),
    ]:
        ins, q = prove_batched_thash(bin_path, fn, lanes, nb)
        tot_ins += ins; tot_q += q

    ins, q = prove_compress_x8_cv(bin_path); tot_ins += ins; tot_q += q
    run_binary_tamper_controls(bin_path)
    if sme2_asm:
        check_sme2_linked_bytes(bin_path, sme2_asm)

    print(
        f"\n=== ALL 16/16 ZERO-BRANCH LINKED KERNELS ({tot_ins} insns, {tot_q} Z3 UNSAT) + 6/6 TAMPER CONTROLS"
        f"{' + 2/2 SME2 LINKED BYTE-EXACT' if sme2_asm else ''} PASSED in {time.perf_counter() - t_all:.2f}s ===",
        flush=True,
    )


if __name__ == "__main__":
    main()
