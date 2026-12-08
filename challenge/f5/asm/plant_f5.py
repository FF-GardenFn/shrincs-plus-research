"""D7: test the test. Single-word changes of the leader's verify image; each must make test_f5.py fail.

    python3 -B plant_f5.py [--work DIR]      (run test_f5.py once first: the mutants reuse its keys and signatures)

Each mutant replaces one word of images/f5_verify.code (the original word's text is checked first), is written to
DIR/plant/, and test_f5.main is run on it with --reuse (the keygen and sign images are unchanged). A mutant is
caught when test_f5 reports a failure; the first failing check is printed. Last line ALL <n> PLANTED DEFECTS
CAUGHT, or the list of survivors.
"""
from pathlib import Path
import argparse, contextlib, io, json, sys

import rv
import test_f5

HERE = Path(__file__).resolve().parent
IMG = HERE / "images"
NOP = "addi zero, zero, 0"

# (name, routine label, words after it, original text, replacement (mnemonic, operands...))
MUTANTS = [
    ("decode: q0 < R not checked", "wots_eval_digest", 23, "bgeu t5, t2, +160", ("addi", "zero", "zero", 0)),
    ("decode: q1 < Q1 not checked", "wots_eval_digest", 28, "bgeu t6, a3, +140", ("addi", "zero", "zero", 0)),
    ("decode: last digit < w not checked", "wots_eval_digest", 58, "bgeu t2, a5, +20", ("addi", "zero", "zero", 0)),
    ("decode: payload Q1 q1 + q0 instead of R q1 + q0", "wots_eval_digest", 29, "mul a4, t2, t6", ("mul", "a4", "a3", "t6")),
    ("splice: payload not spliced into auth[l][0]", "ht_verify", 151, "or t2, t2, s4", ("or", "t2", "t2", "zero")),
    ("splice: spliced into every auth node but auth[l][0]", "ht_verify", 150, "bne s5, zero, +8", ("beq", "s5", "zero", 0x2180)),
    ("tail check: none", "unpack_sig", 61, "bne t2, zero, +664", ("addi", "zero", "zero", 0)),
    ("tail check: limb 7 (top bits 224..255) not checked", "unpack_sig", 53, "addi t0, t0, -1736", ("addi", "t0", "t0", -1728)),
    ("counter bound: ctr3 read as 20 bits", "unpack_sig", 109, "slli t5, t5, 43", ("slli", "t5", "t5", 44)),
    ("counter bound: ctr2's base-5 top digit dropped", "unpack_sig", 105, "slli s4, s4, 20", ("slli", "s4", "s4", 63)),
    ("counter bound: ctr0 read as 24 bits", "unpack_sig", 94, "slli t5, t5, 41", ("slli", "t5", "t5", 40)),
    ("chain steps: w - 2 - d instead of w - 1 - d", "ht_verify", 102, "addi t2, s7, -1", ("addi", "t2", "s7", -2)),
    ("message gate: w0 >> 37 < 1390 not checked", "check_hmsg", 7, "bgeu t2, t3, +36", ("addi", "zero", "zero", 0)),
]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=str(test_f5.WORK_DEFAULT))
    a = ap.parse_args()
    work = Path(a.work)
    if not (work / "cache.json").exists():
        raise SystemExit("run test_f5.py first (its keys and signatures are reused)")
    lab = json.loads((IMG / "labels.json").read_text())["labels"]["verify"]
    base = bytearray((IMG / "f5_verify.code").read_bytes())
    pdir = work / "plant"
    pdir.mkdir(parents=True, exist_ok=True)
    survivors, rows = [], []
    for name, label, off, orig, new in MUTANTS:
        pc = lab[label] + 4 * off
        i = pc - 0x1000
        w = int.from_bytes(base[i:i + 4], "little")
        assert rv.text(w, pc) == orig, (name, rv.text(w, pc), orig)
        asm = rv.Asm(pc)
        asm(*new)
        nw = asm.assemble()[0]
        assert nw != w
        code = bytearray(base)
        code[i:i + 4] = nw.to_bytes(4, "little")
        (pdir / "f5_verify.code").write_bytes(code)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = test_f5.main(["--work", str(work), "--reuse", "--quiet", "--code-dir", str(pdir)])
        msg = buf.getvalue().strip().splitlines()[-1]
        caught = rc != 0
        rows.append((name, label, off, orig, rv.text(nw, pc), caught, msg))
        print(f"{'CAUGHT' if caught else 'SURVIVED'}: {name} ({label} +{off}, word {i // 4}: `{orig}` -> "
              f"`{rv.text(nw, pc)}`): {msg}")
        if not caught:
            survivors.append(name)
    (pdir / "f5_verify.code").unlink()
    if survivors:
        print("SURVIVORS: " + "; ".join(survivors))
        sys.exit(1)
    print(f"ALL {len(MUTANTS)} PLANTED DEFECTS CAUGHT")


if __name__ == "__main__":
    main()
