"""PREPARED BEFORE THE MERGE OF 496: DO NOT RUN until it is merged.
p852 step 4 (part): test the test. Single-word defects of the dense images and single-byte defects of their data;
each must make test_p848.py fail. Ported from f5/asm/plant_f5d.py (the decoder mutants are last night's, at the same
offsets in the same routine; the codec, shim and data mutants are re-chosen for the 2,852 wire).

    python3 -B plant_p848.py [--work DIR]

Each mutant runs test_p848.py on 1 key x 2 messages (unit test on, 100 flips per signature) with the mutated image.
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
import params as PR
import test_p848 as TP

HERE = Path(__file__).resolve().parent
NOP = ("addi", "zero", "zero", 0)

CODE = [  # (name, image, label, words after it, original text, replacement; a callable gets the pc)
    ("decoder: borrow of X - 1 dropped", "verify", "dense_eval", 15, "sltiu t1, t3, 1", ("addi", "t1", "zero", 0)),
    ("decoder: range check, high word above T*C not rejected", "verify", "dense_eval", 24, "bne t4, t1, +328", NOP),
    ("decoder: range check, X - 1 = T*C not rejected", "verify", "dense_eval", 26, "bgeu t3, t2, +320", NOP),
    ("decoder: label mask T instead of T - 1", "verify", "dense_eval", 30, "addi t6, t6, -1", ("addi", "t6", "t6", 0)),
    ("decoder: signer's target not compared", "sign", "dense_eval", 33, "bne t6, a2, +292", NOP),
    ("decoder: rank shift loses the high word's bits", "verify", "dense_eval", 37, "sub t1, t1, t5", ("addi", "t1", "t1", 0)),
    ("decoder: split search compares the low word of H as the high", "verify", "dense_eval", 50, "ld t5, 8(t2)", ("ld", "t5", 0, "t2")),
    ("decoder: borrow of r - H[k-1] dropped", "verify", "dense_eval", 67, "sub t4, t4, t1", NOP),
    ("decoder: u0 read from the m field", "verify", "dense_eval", 68, "lwu t1, 72(t0)", ("lwu", "t1", 76, "t0")),
    ("decoder: division quotient bit not set", "verify", "dense_eval", 89, "ori t3, t3, 1", ("ori", "t3", "t3", 0)),
    ("decoder: division 63 steps", "verify", "dense_eval", 82, "addi t1, zero, 64", ("addi", "t1", "zero", 63)),
    ("decoder: half's row not stepped", "verify", "dense_eval", 125, "sub t1, t1, t2", NOP),
    ("decoder: last digit of a half wrong", "verify", "dense_eval", 128, "sd a4, 0(a7)", ("sd", "t5", 0, "a7")),
    ("decoder: probe comparison reversed", "verify", "dense_eval", 117, "bltu a3, t6, +20", lambda pc: ("bgeu", "a3", "t6", pc + 20)),
    ("entry shim: sp = 2^24 (verify frames over the base's data)", "verify", "vf_entry_shim", 1, "addi sp, sp, -1200", ("addi", "sp", "sp", 0)),
    ("entry shim: sp = 2^24 (sign frames over the base's data)", "sign", "sg_entry_shim", 1, "addi sp, sp, -1200", ("addi", "sp", "sp", 0)),
    ("decoder: digest symbol without the << 4 of w3", "verify", "dense_eval", 10, "slli t2, t2, 4", ("slli", "t2", "t2", 0)),
    ("decoder: w1 mod 2^61 (the 2,852 parse)", "verify", "dense_eval", 4, "srli t4, t4, 6", ("srli", "t4", "t4", 3)),
    ("unpack: tail at byte 2705 (the base's)", "verify", "unpack_sig", 9, "addi s0, s0, -1312", ("addi", "s0", "s0", -1311)),
    ("unpack: 99 middle bytes", "verify", "unpack_sig", 123, "addi t3, zero, 100", ("addi", "t3", "zero", 99)),
    ("unpack: remMid stored at MIDBUF byte 101", "verify", "unpack_sig", 130, "sb s5, 100(t1)", ("sb", "s5", 101, "t1")),
    ("unpack: carried layer-0 slot with P = 13 (the base's)", "verify", "unpack_sig", 162, "addi s5, zero, 14", ("addi", "s5", "zero", 13)),
    ("unpack: carried layer-3 slot with P = 11 (the base's)", "verify", "unpack_sig", 171, "addi s5, zero, 14", ("addi", "s5", "zero", 11)),
    ("pack: carried layer-0 slot with P = 13", "sign", "pack_sig", 40, "addi s5, zero, 14", ("addi", "s5", "zero", 13)),
    ("pack: carried layer-3 slot with P = 12", "sign", "pack_sig", 49, "addi s5, zero, 14", ("addi", "s5", "zero", 12)),
    ("pack: 99 middle bytes", "sign", "pack_sig", 103, "addi t3, zero, 100", ("addi", "t3", "zero", 99)),
    ("pack: remMid from MIDBUF byte 101", "sign", "pack_sig", 110, "lbu t1, 100(t0)", ("lbu", "t1", 101, "t0")),
    ("pack: tail at byte 2705", "sign", "pack_sig", 208, "addi s0, s0, -1312", ("addi", "s0", "s0", -1311)),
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
    ("legacy data: T*C low word of layer 3", lambda L: PR.LEGACY_BASE + 128 * 3 + 32, 0x01),
    ("legacy data: P of layer 1 (15 -> 14)", lambda L: PR.LEGACY_BASE + 128 * 1 + 88, 0x01),
    ("legacy data: target sum of layer 0 (446 -> 447)", lambda L: PR.LEGACY_BASE + 128 * 0 + 80, 0x01),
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
    pdir = work / "plant_p848"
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
