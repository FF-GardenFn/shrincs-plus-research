"""E5 (part): test the test. Single-word defects of the dense images and single-byte defects of their data; each
must make test_f5d.py fail.

    python3 -B plant_f5d.py [--work DIR]      (after test_f5d.py: the verify-side mutants reuse its signatures)

Verify-side code mutants (the decoder, the codec patches, the shims) and data mutants (a count entry, a split
prefix, a legacy dense field; verify data only) run test_f5d.py --reuse on the mutated verify image. Sign-side
mutants (pack_sig's patches) run test_f5d.py on 1 key x 1 message with the mutated sign image, in a separate work
directory (DIR/plant_sign) so the main signature cache stays valid. Each word's original text is checked first.
Last line ALL <n> PLANTED DEFECTS CAUGHT, or the survivors. Not a defect, so not listed: copying 171 middle bytes
instead of 170 (the extra byte lands in MIDBUF byte 170, which the next word overwrites with remMid), and leaving sp
at the loader's value (the frames then sit below the tables, in free RAM: the shim only keeps the leader's stack
addresses for the proofs).
"""
from pathlib import Path
import argparse, contextlib, io, json, sys

import rv
import test_f5 as T5
import test_f5d

HERE = Path(__file__).resolve().parent
NOP = ("addi", "zero", "zero", 0)

CODE = [  # (name, image, label, words after it, original text, replacement)
    ("decoder: borrow of X - 1 dropped", "verify", "dense_eval", 14, "sltiu t1, t3, 1", ("addi", "t1", "zero", 0)),
    ("decoder: range check, high word above T*C not rejected", "verify", "dense_eval", 23, "bne t4, t1, +328", NOP),
    ("decoder: range check, X - 1 = T*C not rejected", "verify", "dense_eval", 25, "bgeu t3, t2, +320", NOP),
    ("decoder: label mask T instead of T - 1", "verify", "dense_eval", 29, "addi t6, t6, -1", ("addi", "t6", "t6", 0)),
    ("decoder: signer's target not compared", "verify", "dense_eval", 32, "bne t6, a2, +292", NOP),
    ("decoder: rank shift loses the high word's bits", "verify", "dense_eval", 36, "sub t1, t1, t5", ("addi", "t1", "t1", 0)),
    ("decoder: split search compares the low word of H as the high", "verify", "dense_eval", 49, "ld t5, 8(t2)", ("ld", "t5", 0, "t2")),
    ("decoder: borrow of r - H[k-1] dropped", "verify", "dense_eval", 66, "sub t4, t4, t1", NOP),
    ("decoder: u0 read from the m field", "verify", "dense_eval", 67, "lwu t1, 72(t0)", ("lwu", "t1", 76, "t0")),
    ("decoder: division quotient bit not set", "verify", "dense_eval", 88, "ori t3, t3, 1", ("ori", "t3", "t3", 0)),
    ("decoder: division 63 steps", "verify", "dense_eval", 81, "addi t1, zero, 64", ("addi", "t1", "zero", 63)),
    ("decoder: half's row not stepped", "verify", "dense_eval", 124, "sub t1, t1, t2", NOP),
    ("decoder: last digit of a half wrong", "verify", "dense_eval", 127, "sd a4, 0(a7)", ("sd", "t5", 0, "a7")),
    ("decoder: probe comparison reversed", "verify", "dense_eval", 116, "bltu a3, t6, +20", ("bgeu", "a3", "t6", 0x2488)),
    ("unpack: tail at byte 2791", "verify", "unpack_sig", 9, "addi s0, s0, -1226", ("addi", "s0", "s0", -1225)),
    ("unpack: bit 223 of the top (limb 6 bit 31) not checked", "verify", "us_top_shim", 1, "srli t2, t2, 31", ("srli", "t2", "t2", 32)),
    ("unpack: ctr3 at top bit 203", "verify", "unpack_sig", 108, "srli t5, t4, 10", ("srli", "t5", "t4", 11)),
    ("unpack: carried slot 15 with P = 15", "verify", "unpack_sig", 165, "addi s5, zero, 16", ("addi", "s5", "zero", 15)),
    ("unpack: 169 middle bytes", "verify", "unpack_sig", 124, "addi t3, zero, 170", ("addi", "t3", "zero", 169)),
    ("unpack: remMid stored at MIDBUF byte 171", "verify", "unpack_sig", 131, "sb s5, 170(t1)", ("sb", "s5", 171, "t1")),
    ("entry shim: sp = 2^24 (frames over the legacy data)", "verify", "vf_entry_shim", 1,
     "addi sp, sp, -848", ("addi", "sp", "sp", 0)),
    ("pack: remMid from MIDBUF byte 171", "sign", "pack_sig", 111, "lbu t0, 170(t0)", ("lbu", "t0", 171, "t0")),
    ("pack: ctr0 at top bit 136", "sign", "pack_sig", 134, "slli a5, a0, 7", ("slli", "a5", "a0", 8)),
    ("pack: carried slot 34 with P = 13", "sign", "pack_sig", 54, "addi s5, zero, 14", ("addi", "s5", "zero", 13)),
]

DATA = [  # (name, address function of the layout, xor mask)
    ("table: count n(1, 5) of layer 0 (1 -> 0x101)",
     lambda L: L["layers"][0]["count_base"] + 8 * (L["layers"][0]["cols"] * 1 + 5) + 1, 0x01),
    ("table: split prefix H at the middle of layer 2 (low byte)",
     lambda L: L["layers"][2]["split_base"] + 16 * (L["layers"][2]["m"] // 2), 0x01),
    ("table: split prefix H at the middle of layer 1 (high word)",
     lambda L: L["layers"][1]["split_base"] + 16 * (L["layers"][1]["m"] // 2) + 8, 0x01),
    ("legacy data: T*C low word of layer 3", lambda L: 0xFFFCB0 + 128 * 3 + 32, 0x01),
    ("legacy data: P of layer 1 (16 -> 17)", lambda L: 0xFFFCB0 + 128 * 1 + 88, 0x01),
]


def run_test(args):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = test_f5d.main(args + ["--quiet"])
    return rc, buf.getvalue().strip().splitlines()[-1]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=str(T5.WORK_DEFAULT))
    a = ap.parse_args()
    work = Path(a.work)
    if not (work / "cache_f5d.json").exists():
        raise SystemExit("run test_f5d.py first")
    lay = json.loads((HERE / "images/f5d_layout.json").read_text())
    labels = {p: dict(json.loads((HERE / "images/labels.json").read_text())["labels"][p], **lay["new_labels"][p])
              for p in ("sign", "verify")}
    pdir = work / "plant_f5d"
    pdir.mkdir(parents=True, exist_ok=True)
    survivors, n = [], 0
    for name, prog, label, off, orig, new in CODE:
        base = bytearray((HERE / f"build/f5d_{prog}.code").read_bytes())
        pc = labels[prog][label] + 4 * off
        i = pc - 0x1000
        w = int.from_bytes(base[i:i + 4], "little")
        assert rv.text(w, pc) == orig, (name, rv.text(w, pc), orig)
        asm = rv.Asm(pc)
        asm(*new)
        nw = asm.assemble()[0]
        assert nw != w, name
        base[i:i + 4] = nw.to_bytes(4, "little")
        (pdir / f"f5d_{prog}.code").write_bytes(base)
        if prog == "verify":
            rc, msg = run_test(["--work", str(work), "--reuse", "--code-dir", str(pdir)])
        else:
            rc, msg = run_test(["--work", str(work / "plant_sign"), "--keys", "1", "--msgs", "1", "--sweep", "2",
                                "--no-unit", "--sign-dir", str(pdir)])
        (pdir / f"f5d_{prog}.code").unlink()
        n += 1
        print(f"{'CAUGHT' if rc else 'SURVIVED'}: {name} ({prog} word {i // 4}, {label} +{off}: `{orig}` -> "
              f"`{rv.text(nw, pc)}`): {msg}")
        if not rc:
            survivors.append(name)
    for name, addr_of, mask in DATA:
        data = bytearray((HERE / "build/f5d_verify.data").read_bytes())
        addr = addr_of(lay)
        off = addr - lay["data_base"]
        data[off] ^= mask
        (pdir / "f5d_verify.data").write_bytes(data)
        rc, msg = run_test(["--work", str(work), "--reuse", "--vdata", str(pdir / "f5d_verify.data")])
        (pdir / "f5d_verify.data").unlink()
        n += 1
        print(f"{'CAUGHT' if rc else 'SURVIVED'}: {name} (byte {addr:#x} ^= {mask:#x}): {msg}")
        if not rc:
            survivors.append(name)
    if survivors:
        print("SURVIVORS: " + "; ".join(survivors))
        sys.exit(1)
    print(f"ALL {n} PLANTED DEFECTS CAUGHT")


if __name__ == "__main__":
    main()
