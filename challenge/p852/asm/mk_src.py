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
    o = PR.top_offsets()
    R = PR.REM_MID_BITS
    salt, c0, c1, c2, c3 = (o[k][0] for k in ("salt", "ctr0", "ctr1", "ctr2Lo", "ctr3"))
    # the code shapes below assume this split of the top over its 64-bit words t1, t2, t3 and the 32-bit limb 6
    assert salt == R and c0 == R + 129 and 128 <= c0 < 192 and 128 <= c1 < 192 and c2 < 192 < c2 + 20
    assert 192 <= c3 < 224 < c3 + 22 <= 256 and PR.TOP_BITS - 224 == 1
    tail_off = PR.SIG_ADDR + PR.TAIL_AT - 0x1000                    # 2852 - 4096 = -1244
    mid = PR.MID_BYTES
    SH = "entry shim: the data now starts below 0xfffcb0 (LAYOUT.md); set sp = 0xfffcb0 (N's initial sp) first"
    sign = {
        0: ("jal ra, sg_entry_shim", "entry: through the sp shim, which tail-jumps to N's gc_tb (ra = 0x1004 as in N)"),
        340: ("jal zero, dense_eval", "wots_eval_digest -> the dense decoder (appended); the old body is dead or shims"),
        341: ("lui sp, 0x1000", SH, "sg_entry_shim"),
        342: ("addi sp, sp, -848", SH),
        343: ("jal zero, gc_tb", "entry shim: N's word 0 called gc_tb; gc_tb ends by jumping to word 1"),
        344: ("slli t1, a5, 32", "pack top shim: limb 6 = the low 32 bits of the top's last word", "ps_top_shim"),
        345: ("srli t1, t1, 32", "pack top shim"),
        346: ("sd t1, 48(t0)", "pack top shim: limb 6"),
        347: ("srli t1, a5, 32", f"pack top shim: limb 7 = top bits 224..{PR.TOP_BITS - 1}"),
        348: ("sd t1, 56(t0)", "pack top shim: limb 7"),
        349: (f"jal zero, {pc(611):#x}", "pack top shim: back to the tail-zero loop"),
        490: (f"addi s5, zero, {PR.CARRIED_P[5]}", "carried slot 5: P"),
        493: (f"addi s5, zero, {PR.CARRIED_P[15]}", "carried slot 15: P"),
        496: (f"addi s5, zero, {PR.CARRIED_P[25]}", "carried slot 25: P"),
        499: (f"addi s5, zero, {PR.CARRIED_P[34]}", "carried slot 34: P"),
        554: (f"addi t3, zero, {mid}", f"{mid} middle bytes"),
        561: (f"lbu t0, {mid}(t0)", f"remMid = MIDBUF byte {mid}"),
        576: (f"slli t5, t2, {R}", f"salt at top bit {R}"),
        578: (f"srli t6, t2, {64 - R}", f"salt at top bit {R}"),
        579: (f"slli a4, t3, {R}", f"salt at top bit {R}"),
        581: (f"srli a4, t3, {64 - R}", f"salt at top bit {R}"),
        582: (f"slli a5, t4, {salt + 128 - 128}", f"salt bit 128 at top bit {salt + 128}"),
        584: (f"slli a5, a0, {c0 - 128}", f"ctr0 at top bit {c0}"),
        586: (f"slli a5, a1, {c1 - 128}", f"ctr1 at top bit {c1}"),
        588: (f"slli a5, a2, {c2 - 128}", f"ctr2Lo at top bit {c2}"),
        590: (f"srli a5, a2, {192 - c2}", f"ctr2Lo: its bits above top bit 191"),
        591: (f"slli a6, a3, {c3 - 192}", f"ctr3 at top bit {c3}"),
        610: ("jal zero, ps_top_shim", "the top's last word has 33 bits: limbs 6 and 7 stored by the shim"),
        612: ("addi t1, t1, -1728", "tail-zero loop from limb 8 (limb 7 written by the shim)"),
        652: (f"addi s0, s0, {tail_off}", f"tail at wire byte {PR.TAIL_AT}"),
    }
    verify = {
        0: ("jal ra, vf_entry_shim", "entry: through the sp shim (ra = 0x1004; unpack_sig returns to word 1)"),
        313: ("jal zero, dense_eval", "wots_eval_digest -> the dense decoder (appended); the old body is dead or shims"),
        314: ("lui sp, 0x1000", SH, "vf_entry_shim"),
        315: ("addi sp, sp, -848", SH),
        316: ("jal zero, unpack_sig", "entry shim: tail-jump to unpack_sig (returns to 0x1004)"),
        317: ("lui t6, 0x2", "unpack ctr3 shim: limb 7 holds top bit 224", "us_c3_shim"),
        318: ("ld t6, -1736(t6)", "unpack ctr3 shim: limb 7 (0 or 1 after the range check)"),
        319: (f"slli t6, t6, {224 - c3}", "unpack ctr3 shim"),
        320: ("or t5, t5, t6", "unpack ctr3 shim"),
        321: (f"jal zero, {pc(538):#x}", "unpack ctr3 shim: back to the store of ctr3"),
        436: (f"addi s0, s0, {tail_off}", f"tail at wire byte {PR.TAIL_AT}"),
        480: ("addi t0, t0, -1728", "range check: the OR loop from limb 8"),
        481: ("addi t1, t0, 96", "range check: to limb 19"),
        483: (f"srli t2, t2, {PR.TOP_BITS - 224}", f"range check: top < 2^{PR.TOP_BITS} (limb 7 above bit 0)"),
        504: (f"andi s5, t1, {(1 << R) - 1}", f"remMid {R} bits"),
        505: (f"srli t5, t1, {R}", f"salt at top bit {R}"),
        506: (f"slli t6, t2, {64 - R}", f"salt at top bit {R}"),
        511: (f"srli t5, t2, {R}", f"salt at top bit {R}"),
        512: (f"slli t6, t3, {64 - R}", f"salt at top bit {R}"),
        515: (f"srli t5, t3, {salt + 128 - 128}", f"salt bit 128 at top bit {salt + 128}"),
        520: (f"srli t5, t3, {c0 - 128}", f"ctr0 at top bit {c0}"),
        524: (f"srli t5, t3, {c1 - 128}", f"ctr1 at top bit {c1}"),
        528: (f"srli t5, t3, {c2 - 128}", f"ctr2Lo at top bit {c2}"),
        529: (f"andi t6, t4, {(1 << (c2 + 20 - 192)) - 1}", "ctr2Lo: its bits in limb 6"),
        530: (f"slli t6, t6, {192 - c2}", "ctr2Lo: after its bits in the third word"),
        535: (f"srli t5, t4, {c3 - 192}", f"ctr3 at top bit {c3}: 21 bits from limb 6"),
        536: ("jal zero, us_c3_shim", "ctr3: its last bit from limb 7 (shim)"),
        551: (f"addi t3, zero, {mid}", f"{mid} middle bytes"),
        558: (f"sb s5, {mid}(t1)", f"remMid = MIDBUF byte {mid}"),
        588: (f"addi s5, zero, {PR.CARRIED_P[5]}", "carried slot 5: P"),
        592: (f"addi s5, zero, {PR.CARRIED_P[15]}", "carried slot 15: P"),
        596: (f"addi s5, zero, {PR.CARRIED_P[25]}", "carried slot 25: P"),
        600: (f"addi s5, zero, {PR.CARRIED_P[34]}", "carried slot 34: P"),
    }
    return {"sign": sign, "verify": verify}


def main():
    for prog, P in patches().items():
        out, seen = [], set()
        for line in (SRC / f"f5_{prog}.s").read_text().splitlines():
            m = re.match(r"^    (.+?)\s+# +(\d+) (0x[0-9a-f]+)$", line)
            if line.startswith("# ") and "leader's" in line and "generated by disasm.py" in line:
                out.append(f"# {prog}: the 2,852-byte dense image's {prog}Code: N's src/f5_{prog}.s with the dense patch "
                           "(mk_src.py, from params.py);")
                out.append("# lines marked PATCH changed; build_f5d.py appends src/f5d_dense.s.")
                continue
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
