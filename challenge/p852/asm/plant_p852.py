"""p852 step 4 (part): test the test. Single-word defects of the dense images and single-byte defects of their data;
each must make test_p852.py fail. Ported from f5/asm/plant_f5d.py (the decoder mutants are last night's, at the same
offsets in the same routine; the codec, shim and data mutants are re-chosen for the 2,852 wire).

    python3 -B plant_p852.py [--work DIR]

Each mutant runs test_p852.py on 1 key x 2 messages (unit test on, 100 flips per signature) with the mutated image.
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
import test_p852 as TP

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
    ("unpack: tail at byte 2773", "verify", "unpack_sig", 9, "addi s0, s0, -1244", ("addi", "s0", "s0", -1243)),
    ("unpack: top bit 225 (limb 7 bit 1) not checked", "verify", "unpack_sig", 56, "srli t2, t2, 1", ("srli", "t2", "t2", 2)),
    ("unpack: remMid 7 bits", "verify", "unpack_sig", 77, "andi s5, t1, 255", ("andi", "s5", "t1", 127)),
    ("unpack: salt at top bit 7", "verify", "unpack_sig", 78, "srli t5, t1, 8", ("srli", "t5", "t1", 7)),
    ("unpack: ctr1 at top bit 159", "verify", "unpack_sig", 97, "srli t5, t3, 32", ("srli", "t5", "t3", 31)),
    ("unpack: ctr3 at top bit 204", "verify", "unpack_sig", 108, "srli t5, t4, 11", ("srli", "t5", "t4", 12)),
    ("unpack: ctr3's bit 21 not taken from limb 7", "verify", "us_c3_shim", 3, "or t5, t5, t6", NOP),
    ("unpack: limb 7 shifted to bit 22", "verify", "us_c3_shim", 2, "slli t6, t6, 21", ("slli", "t6", "t6", 22)),
    ("unpack: carried slot 15 with P = 14", "verify", "unpack_sig", 165, "addi s5, zero, 15", ("addi", "s5", "zero", 14)),
    ("unpack: carried slot 34 with P = 11 (N's)", "verify", "unpack_sig", 173, "addi s5, zero, 15", ("addi", "s5", "zero", 11)),
    ("unpack: 168 middle bytes", "verify", "unpack_sig", 124, "addi t3, zero, 169", ("addi", "t3", "zero", 168)),
    ("unpack: remMid stored at MIDBUF byte 170", "verify", "unpack_sig", 131, "sb s5, 169(t1)", ("sb", "s5", 170, "t1")),
    ("pack: remMid from MIDBUF byte 170", "sign", "pack_sig", 111, "lbu t0, 169(t0)", ("lbu", "t0", 170, "t0")),
    ("pack: ctr0 at top bit 138", "sign", "pack_sig", 134, "slli a5, a0, 9", ("slli", "a5", "a0", 10)),
    ("pack: ctr3 at top bit 202", "sign", "pack_sig", 141, "slli a6, a3, 11", ("slli", "a6", "a3", 10)),
    ("pack: carried slot 34 with P = 14", "sign", "pack_sig", 49, "addi s5, zero, 15", ("addi", "s5", "zero", 14)),
    ("pack: tail at byte 2773", "sign", "pack_sig", 202, "addi s0, s0, -1244", ("addi", "s0", "s0", -1243)),
    ("pack shim: limb 6 keeps 33 bits' worth", "sign", "ps_top_shim", 0, "slli t1, a5, 32", ("slli", "t1", "a5", 31)),
    ("pack shim: limb 7 from bit 33", "sign", "ps_top_shim", 3, "srli t1, a5, 32", ("srli", "t1", "a5", 33)),
    ("pack: tail-zero loop from limb 7 (wipes the shim's limb 7)", "sign", "pack_sig", 162, "addi t1, t1, -1728", ("addi", "t1", "t1", -1736)),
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
    ("legacy data: target sum of layer 0 (508 -> 509)", lambda L: 0xFFFCB0 + 128 * 0 + 80, 0x01),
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
    pdir = work / "plant_p852"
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
