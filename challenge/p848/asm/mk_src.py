"""Generate src/f5d_sign.s and src/f5d_verify.s: N's sources (src/f5_*.s, written by disasm.py from N's images) with
the dense patch applied word by word. Every immediate that depends on the wire comes from params.py, so a change of
the record is a regeneration. Each patched line carries `PATCH: <why> (was `<N's text>`)`; build_f5d.py lists them.

    python3 -B mk_src.py
"""
import re
from pathlib import Path

import params as PR

HERE = Path(__file__).resolve().parent
SRC = HERE / "src"


def pc(word):
    return 0x1000 + 4 * word


def patches():
    """word -> (new text, why[, label]), generated from params.py; EXPECT holds K's text at each word (checked).
    A patch whose text equals K's (e.g. the top shifts when REM_MID_BITS = 24) is dropped."""
    R, TB, mid = PR.REM_MID_BITS, PR.TOP_BITS, PR.MID_BYTES
    assert 17 <= R <= 24 and TB - 224 >= 0          # the shapes below: remMid in 3 bytes, ctr2 starts in the 4th word
    tail_off = PR.SIG_ADDR + PR.TAIL_AT - 0x1000
    P = [x["P"] for x in PR.LAYERS]
    SH = f"entry shim: the data now starts below {PR.LEGACY_BASE:#x}; set sp = {PR.LEGACY_BASE:#x} (the base's initial sp) first"
    sign = {
        0: ("jal ra, sg_entry_shim", "entry: through the sp shim, which tail-jumps to gc_tb (ra = 0x1004 as in the base)"),
        344: ("jal zero, dense_eval", "wots_eval_digest -> the dense decoder (appended); the old body is dead or shims"),
        345: ("lui sp, 0x1000", SH, "sg_entry_shim"),
        346: (f"addi sp, sp, {PR.LEGACY_BASE - 0x1000000}", SH),
        347: ("jal zero, gc_tb", "entry shim: the base's word 0 called gc_tb; gc_tb returns to word 1"),
        495: (f"addi s5, zero, {P[0]}", "carried layer-0 slot: P"), 498: (f"addi s5, zero, {P[1]}", "carried layer-1 slot: P"),
        501: (f"addi s5, zero, {P[2]}", "carried layer-2 slot: P"), 504: (f"addi s5, zero, {P[3]}", "carried layer-3 slot: P"),
        558: (f"addi t3, zero, {mid}", f"{mid} middle bytes"),
        565: (f"lbu t1, {mid}(t0)", f"remMid ({R} bits) from MIDBUF byte {mid}"),
        566: (f"lbu t2, {mid + 1}(t0)", "remMid"), 569: (f"lbu t2, {mid + 2}(t0)", "remMid"),
        583: (f"slli t5, t2, {R}", f"salt at top bit {R}"), 585: (f"srli t6, t2, {64 - R}", f"salt at top bit {R}"),
        586: (f"slli a4, t3, {R}", f"salt at top bit {R}"), 588: (f"srli a4, t3, {64 - R}", f"salt at top bit {R}"),
        589: (f"slli a5, t4, {R}", f"salt bit 128 at top bit {R + 128}"),
        591: (f"slli a5, a0, {R + 1}", f"ctr0 at top bit {R + 129}"),
        593: (f"slli a5, a1, {R + 24}", f"ctr1 at top bit {R + 152}"), 595: (f"srli a5, a1, {40 - R}", "ctr1: its bits above top bit 191"),
        596: (f"slli a6, a2, {R - 17}", f"ctr2 at top bit {R + 175}"), 598: (f"slli a6, a3, {R + 6}", f"ctr3 at top bit {R + 198}"),
        663: (f"addi s0, s0, {tail_off}", f"tail at wire byte {PR.TAIL_AT}"),
    }
    verify = {
        0: ("jal ra, vf_entry_shim", "entry: through the sp shim (ra = 0x1004; unpack_sig returns to word 1)"),
        317: ("jal zero, dense_eval", "wots_eval_digest -> the dense decoder (appended); the old body is dead or shims"),
        318: ("lui sp, 0x1000", SH, "vf_entry_shim"),
        319: (f"addi sp, sp, {PR.LEGACY_BASE - 0x1000000}", SH),
        320: ("jal zero, unpack_sig", "entry shim: tail-jump to unpack_sig (returns to 0x1004)"),
        441: (f"addi s0, s0, {tail_off}", f"tail at wire byte {PR.TAIL_AT}"),
        487: (f"srli t2, t2, {TB - 224}", f"canonical tail: top < 2^{TB} (limb 7 >> {TB - 224})"),
        511: (f"slli s5, t1, {64 - R}", f"remMid {R} bits"), 512: (f"srli s5, s5, {64 - R}", f"remMid {R} bits"),
        515: (f"srli t5, t1, {R}", f"salt at top bit {R}"), 516: (f"slli t6, t2, {64 - R}", f"salt at top bit {R}"),
        519: (f"srli t5, t2, {R}", f"salt at top bit {R}"), 520: (f"slli t6, t3, {64 - R}", f"salt at top bit {R}"),
        523: (f"srli t5, t3, {R}", f"salt bit 128 at top bit {R + 128}"),
        528: (f"srli t5, t3, {R + 1}", f"ctr0 at top bit {R + 129}"),
        532: (f"srli t5, t3, {R + 24}", f"ctr1 at top bit {R + 152}"),
        533: (f"andi t6, t4, {(1 << (R - 17)) - 1}", "ctr1: its bits in the fourth word"),
        534: (f"slli t6, t6, {40 - R}", "ctr1: after its bits in the third word"),
        537: (f"srli t5, t4, {R - 17}", f"ctr2 at top bit {R + 175}"), 541: (f"srli t5, t4, {R + 6}", f"ctr3 at top bit {R + 198}"),
        555: (f"addi t3, zero, {mid}", f"{mid} middle bytes"),
        562: (f"sb s5, {mid}(t1)", f"remMid to MIDBUF byte {mid}"), 564: (f"sb t5, {mid + 1}(t1)", "remMid"),
        566: (f"sb t5, {mid + 2}(t1)", "remMid"),
        594: (f"addi s5, zero, {P[0]}", "carried layer-0 slot: P"), 597: (f"addi s5, zero, {P[1]}", "carried layer-1 slot: P"),
        600: (f"addi s5, zero, {P[2]}", "carried layer-2 slot: P"), 603: (f"addi s5, zero, {P[3]}", "carried layer-3 slot: P"),
    }
    out = {"sign": sign, "verify": verify}
    for prog in out:
        out[prog] = {i: e for i, e in out[prog].items() if e[0] != EXPECT[prog][i]}
    return out


EXPECT = {   # K's text at every word the patch may touch (pull request 496, read from its Images.lean)
    "sign": {0: "jal ra, gc_tb", 344: "lui t0, 0x1", 345: "addi t0, t0, 64", 346: "ld t3, 0(t0)", 347: "ld t4, 8(t0)",
             495: "addi s5, zero, 13", 498: "addi s5, zero, 13", 501: "addi s5, zero, 13", 504: "addi s5, zero, 11",
             558: "addi t3, zero, 101", 565: "lbu t1, 101(t0)", 566: "lbu t2, 102(t0)", 569: "lbu t2, 103(t0)",
             583: "slli t5, t2, 24", 585: "srli t6, t2, 40", 586: "slli a4, t3, 24", 588: "srli a4, t3, 40",
             589: "slli a5, t4, 24", 591: "slli a5, a0, 25", 593: "slli a5, a1, 48", 595: "srli a5, a1, 16",
             596: "slli a6, a2, 7", 598: "slli a6, a3, 30", 663: "addi s0, s0, -1311"},
    "verify": {0: "jal ra, unpack_sig", 317: "lui t0, 0x1", 318: "addi t0, t0, 64", 319: "ld t3, 0(t0)", 320: "ld t4, 8(t0)",
               441: "addi s0, s0, -1311", 487: "srli t2, t2, 20", 511: "slli s5, t1, 40", 512: "srli s5, s5, 40",
               515: "srli t5, t1, 24", 516: "slli t6, t2, 40", 519: "srli t5, t2, 24", 520: "slli t6, t3, 40",
               523: "srli t5, t3, 24", 528: "srli t5, t3, 25", 532: "srli t5, t3, 48", 533: "andi t6, t4, 127",
               534: "slli t6, t6, 16", 537: "srli t5, t4, 7", 541: "srli t5, t4, 30", 555: "addi t3, zero, 101",
               562: "sb s5, 101(t1)", 564: "sb t5, 102(t1)", 566: "sb t5, 103(t1)",
               594: "addi s5, zero, 13", 597: "addi s5, zero, 13", 600: "addi s5, zero, 13", 603: "addi s5, zero, 11"},
}
KEEP = {"sign": {507: "addi s5, zero, 16"}, "verify": {606: "addi s5, zero, 16"}}


def main():
    for prog, P in patches().items():
        out, seen = [], set()
        for line in (SRC / f"f5_{prog}.s").read_text().splitlines():
            m = re.match(r"^    (.+?)\s+# +(\d+) (0x[0-9a-f]+)$", line)
            if line.startswith("# ") and "leader's" in line and "generated by disasm.py" in line:
                out.append(f"# {prog}: the 2,852-byte dense image's {prog}Code: K's src/f5_{prog}.s with the dense patch "
                           "(mk_src.py, from params.py);")
                out.append("# lines marked PATCH changed; build_f5d.py appends src/f5d_dense.s.")
                continue
            if m and int(m.group(2)) in EXPECT[prog]:
                assert m.group(1).strip() == EXPECT[prog][int(m.group(2))], (prog, m.group(2), m.group(1).strip())
            if m and int(m.group(2)) in KEEP[prog]:
                assert m.group(1).strip() == KEEP[prog][int(m.group(2))], (prog, m.group(2), m.group(1).strip())
            if m and int(m.group(2)) in P:
                i = int(m.group(2)); seen.add(i); e = P[i]
                if len(e) == 3:
                    out.append(f"{e[2]}:")
                out.append(f"    {e[0]:<36s}# {i:4d} {m.group(3)}  PATCH: {e[1]} (was `{m.group(1).strip()}`)")
                continue
            out.append(line)
        assert seen == set(P), (prog, sorted(set(P) - seen))
        (SRC / f"f5d_{prog}.s").write_text("\n".join(out) + "\n")
        print(f"{prog}: {len(P)} patched lines")
    print("MK_SRC DONE")


if __name__ == "__main__":
    main()
