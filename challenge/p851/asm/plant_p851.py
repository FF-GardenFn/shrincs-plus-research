"""p852 step 4 (part): test the test. Single-word defects of the dense images and single-byte defects of their data;
each must make test_p851.py fail. Ported from f5/asm/plant_f5d.py (the decoder mutants are last night's, at the same
offsets in the same routine; the codec, shim and data mutants are re-chosen for the 2,852 wire).

    python3 -B plant_p851.py [--work DIR]

Each mutant runs test_p851.py on 1 key x 2 messages (unit test on, 100 flips per signature) with the mutated image.
Each word's original text is checked first. Last line ALL <n> PLANTED DEFECTS CAUGHT, or the survivors.
Not defects, so not listed: the OR loop over tail limbs 8..19 (any 640-bit tail has top < 2^227, so those limbs are
zero for every input; only limb 7 >> 1 can reject); the last split prefix of each layer (= C: the search runs
over [0, m - 1] with m - 1 as its default, so the routine never reads it; measured: flipping its low byte
survived the whole test); and the signer's limb-7 store for the honest runs (ctr3 stays far
below 2^21; the poked ctr3 = 2^22 - 1 case of test_p852 covers it).
"""
from pathlib import Path
import argparse, contextlib, io, json, sys

import rv
import test_p851 as TP

HERE = Path(__file__).resolve().parent
NOP = ("addi", "zero", "zero", 0)

CODE = [  # (name, image, label, words after it, original text, replacement; a callable gets the pc)
    ("decoder: borrow of X - 1 dropped", "verify", "dense_eval", 14, "sltiu t1, t3, 1", ("addi", "t1", "zero", 0)),
    ("decoder: range check, high word above T*C not rejected", "verify", "dense_eval", 23, "bne t4, t1, +328", NOP),
    ("decoder: range check, X - 1 = T*C not rejected", "verify", "dense_eval", 25, "bgeu t3, t2, +320", NOP),
    ("decoder: label mask T instead of T - 1", "verify", "dense_eval", 29, "addi t6, t6, -1", ("addi", "t6", "t6", 0)),
    ("decoder: signer's target not compared", "sign", "dense_eval", 32, "bne t6, a2, +292", NOP),
    ("decoder: rank shift loses the high word's bits", "verify", "dense_eval", 36, "sub t1, t1, t5", ("addi", "t1", "t1", 0)),
    ("decoder: split search compares the low word of H as the high", "verify", "dense_eval", 49, "ld t5, 8(t2)", ("ld", "t5", 0, "t2")),
    ("decoder: borrow of r - H[k-1] dropped", "verify", "dense_eval", 66, "sub t4, t4, t1", NOP),
    ("decoder: u0 read from the m field", "verify", "dense_eval", 67, "lwu t1, 72(t0)", ("lwu", "t1", 76, "t0")),
    ("decoder: division quotient bit not set", "verify", "dense_eval", 88, "ori t3, t3, 1", ("ori", "t3", "t3", 0)),
    ("decoder: division 63 steps", "verify", "dense_eval", 81, "addi t1, zero, 64", ("addi", "t1", "zero", 63)),
    ("decoder: half's row not stepped", "verify", "dense_eval", 124, "sub t1, t1, t2", NOP),
    ("decoder: last digit of a half wrong", "verify", "dense_eval", 127, "sd a4, 0(a7)", ("sd", "t5", 0, "a7")),
    ("decoder: probe comparison reversed", "verify", "dense_eval", 116, "bltu a3, t6, +20", lambda pc: ("bgeu", "a3", "t6", pc + 20)),
    ("entry shim: sp = 2^24 (verify frames over the legacy data)", "verify", "vf_entry_shim", 1, "addi sp, sp, -848", ("addi", "sp", "sp", 0)),
    ("entry shim: sp = 2^24 (sign frames over the legacy data)", "sign", "sg_entry_shim", 1, "addi sp, sp, -848", ("addi", "sp", "sp", 0)),
    ("entry shim: tail-jump to the old unpack_sig", "verify", "vf_entry_shim", 2, "jal zero, +3568", lambda pc: ("jal", "zero", 0x16AC)),
    ("unpack_sig2: tail at byte 2663", "verify", "unpack_sig2", 9, "addi s0, s0, -1354", ("addi", "s0", "s0", -1353)),
    ("unpack_sig2: canonical tail topBits < 2^205", "verify", "unpack_sig2", 62, "srli t2, t2, 12", ("srli", "t2", "t2", 13)),
    ("unpack_sig2: 58 middle bytes", "verify", "unpack_sig2", 131, "addi t3, zero, 59", ("addi", "t3", "zero", 58)),
    ("unpack_sig2: leftover stored at MIDBUF byte 60", "verify", "unpack_sig2", 138, "sb s5, 59(t1)", ("sb", "s5", 60, "t1")),
    ("unpack_sig2: carried slot 5 with P = 14", "verify", "unpack_sig2", 165, "addi s5, zero, 15", ("addi", "s5", "zero", 14)),
    ("unpack_sig2: carried slot 34 with P = 11 (the base's)", "verify", "unpack_sig2", 174, "addi s5, zero, 15", ("addi", "s5", "zero", 11)),
    ("pack_sig2: carried slot 5 with P = 14", "sign", "pack_sig2", 39, "addi s5, zero, 15", ("addi", "s5", "zero", 14)),
    ("pack_sig2: carried slot 34 with P = 12", "sign", "pack_sig2", 48, "addi s5, zero, 15", ("addi", "s5", "zero", 12)),
    ("pack_sig2: 58 middle bytes", "sign", "pack_sig2", 105, "addi t3, zero, 59", ("addi", "t3", "zero", 58)),
    ("pack_sig2: leftover from MIDBUF byte 60", "sign", "pack_sig2", 112, "lbu s5, 59(t0)", ("lbu", "s5", 60, "t0")),
    ("pack_sig2: tail at byte 2663", "sign", "pack_sig2", 198, "addi s0, s0, -1354", ("addi", "s0", "s0", -1353)),
]

DATA = [  # (name, address function of the layout, xor mask)
    ("table: count n(1, 5) of layer 0 (1 -> 0x101)",
     lambda L: L["layers"][0]["count_base"] + 8 * (L["layers"][0]["cols"] * 1 + 5) + 1, 0x01),
    ("table: split prefix H at the middle of layer 2 (low byte)",
     lambda L: L["layers"][2]["split_base"] + 16 * (L["layers"][2]["m"] // 2), 0x01),
    ("table: split prefix H at the middle of layer 1 (high word)",
     lambda L: L["layers"][1]["split_base"] + 16 * (L["layers"][1]["m"] // 2) + 8, 0x01),
    ("table: next-to-last split prefix of layer 3 (low byte)",
     lambda L: L["layers"][3]["split_base"] + 16 * (L["layers"][3]["m"] - 2), 0x01),
    ("legacy data: T*C low word of layer 3", lambda L: 0xFFFCB0 + 128 * 3 + 32, 0x01),
    ("legacy data: P of layer 1 (15 -> 14)", lambda L: 0xFFFCB0 + 128 * 1 + 88, 0x01),
    ("legacy data: target sum of layer 1 (508 -> 509)", lambda L: 0xFFFCB0 + 128 * 1 + 80, 0x01),
]


def run_test(args):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = TP.main(args + ["--quiet", "--keys", "1", "--msgs", "2", "--flips", "100"])
    return rc, buf.getvalue().strip().splitlines()[-1]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=str(TP.WORK_DEFAULT))
    ap.add_argument("--only", default=None, help="substring of the mutants to run")
    a = ap.parse_args()
    work = Path(a.work)
    lay = json.loads((HERE / "images/f5d_layout.json").read_text())
    labels = {p: dict(json.loads((HERE / "images/labels.json").read_text())["labels"][p], **lay["new_labels"][p])
              for p in ("sign", "verify")}
    pdir = work / "plant_p851"
    pdir.mkdir(parents=True, exist_ok=True)
    survivors, n = [], 0
    for name, prog, label, off, orig, new in CODE:
        if a.only and a.only not in name:
            continue
        base = bytearray((HERE / f"build/f5d_{prog}.code").read_bytes())
        pc = labels[prog][label] + 4 * off
        i = pc - 0x1000
        w = int.from_bytes(base[i:i + 4], "little")
        assert rv.text(w, pc) == orig, (name, rv.text(w, pc), orig)
        asm = rv.Asm(pc)
        asm(*(new(pc) if callable(new) else new))
        nw = asm.assemble()[0]
        assert nw != w, name
        base[i:i + 4] = nw.to_bytes(4, "little")
        f = pdir / f"f5d_{prog}.code"
        f.write_bytes(base)
        rc, msg = run_test(["--work", str(work / "plant_run"), f"--{prog}-code", str(f)])
        f.unlink()
        n += 1
        print(f"{'CAUGHT' if rc else 'SURVIVED'}: {name} ({prog} word {i // 4}, {label} +{off}: `{orig}` -> "
              f"`{rv.text(nw, pc)}`): {msg}", flush=True)
        if not rc:
            survivors.append(name)
    for name, addr_of, mask in DATA:
        if a.only and a.only not in name:
            continue
        data = bytearray((HERE / "build/f5d_verify.data").read_bytes())
        addr = addr_of(lay)
        data[addr - lay["data_base"]] ^= mask
        f = pdir / "f5d_verify.data"
        f.write_bytes(data)
        rc, msg = run_test(["--work", str(work / "plant_run"), "--verify-data", str(f)])
        f.unlink()
        n += 1
        print(f"{'CAUGHT' if rc else 'SURVIVED'}: {name} (verify data byte {addr:#x} ^= {mask:#x}): {msg}", flush=True)
        if not rc:
            survivors.append(name)
    if survivors:
        print("SURVIVORS: " + "; ".join(survivors))
        sys.exit(1)
    print(f"ALL {n} PLANTED DEFECTS CAUGHT")


if __name__ == "__main__":
    main()
