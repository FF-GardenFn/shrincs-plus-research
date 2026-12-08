"""Planted defects for test.py (stage 2): mutants of the new sign and verify images, each must make the tests fail.

    python3 -B plant_flows.py [--work DIR]     (default DIR: ./work/carry1-asm/plant2)

Each mutant changes one word of a new stub (found by its instruction text inside the stub, labels from
images/layout.json), is written with the other image unchanged, and is run through
`test.py --img DIR --keys 1 --msgs 1 --quick` (the ninth with --msgs 2: it needs a counter >= 402,717, which the
signature of key 0, message 1 has on layer 0). Last line: ALL 10 PLANTED DEFECTS CAUGHT.
"""
from pathlib import Path
import argparse, json, shutil, subprocess, sys
import rv

HERE = Path(__file__).resolve().parent
IMG = HERE / "images"

# (name, image, stub, instruction text in the stub, replacement (mnemonic, operands) or a raw word)
MUTANTS = [
    ("splice: no q range check", "verify", "rsn179", "bgeu t1, a3,", 0x00000013),
    ("unpack: pad bit unchecked", "verify", "vf179n", "bne a2, zero,", 0x00000013),
    ("signer: target digit ignored", "sign", "sdec", "bne a2, t1,", 0x00000013),
    ("verifier: digit stored one layer off", "verify", "vdec", "sd a2, -320(t0)", ("sd", "a2", -312, "t0")),
    ("splice: q shifted to bit 57", "verify", "rsn179", "slli a3, a1, 58", ("slli", "a3", "a1", 57)),
    ("pack: node 179's digit x >> 121, not sq", "sign", "hdig", "bne s1, t0,", "always"),
    ("signer: targets of the own half", "sign", "htsel", "xori t0, t0, 1", 0x00000013),
    ("pack: counter radix from the wrong field", "sign", "ctr_radix", "ld a0, -960(a0)", ("ld", "a0", -952, "a0")),
    ("signer: counter stored mod 402,717 again", "sign", None, 0x1488, 0x02647433),
    ("splice back at level 8 (node 179, stage 2)", "verify", "rsn179", "addi t0, zero, 171", ("li", "t0", 179),
     [("addi a0, zero, 171", ("li", "a0", 179))]),
]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default="./work/carry1-asm/plant2")
    work = Path(ap.parse_args().work)
    work.mkdir(parents=True, exist_ok=True)
    lay = json.loads((IMG / "layout.json").read_text())
    caught = 0
    for i, (name, img, stub, text, repl, *more) in enumerate(MUTANTS):
        d = work / f"m{i}"
        d.mkdir(exist_ok=True)
        for f in ("sign", "verify"):
            for ext in ("code", "data"):
                shutil.copy(IMG / f"{f}.{ext}", d / f"{f}.{ext}")
        code = bytearray((d / f"{img}.code").read_bytes())
        if stub is None:                             # a patched leader word, by its pc
            hits = [text]
        else:
            lo, n = lay[img]["stubs"][stub]
            lo = int(lo, 16)
            hits = [pc for pc in range(lo, lo + 4 * n, 4)
                    if rv.text(int.from_bytes(code[pc - 0x1000:pc - 0x1000 + 4], "little"), pc).startswith(text)]
        assert len(hits) == 1, (name, hits)
        pc = hits[0]
        old = int.from_bytes(code[pc - 0x1000:pc - 0x1000 + 4], "little")
        if repl == "always":                         # bne s1, t0, X  ->  jal zero, X
            new = rv.enc_j(rv.decode(old, pc)[2] - pc, 0)
        elif isinstance(repl, int):
            new = repl
        else:
            A = rv.Asm(pc)
            A(*repl)
            new = A.assemble()[0]
        code[pc - 0x1000:pc - 0x1000 + 4] = new.to_bytes(4, "little")
        for text2, repl2 in (more[0] if more else []):         # further words of the same stub
            pc2 = next(q for q in range(lo, lo + 4 * n, 4)
                       if rv.text(int.from_bytes(code[q - 0x1000:q - 0x1000 + 4], "little"), q) == text2)
            A2 = rv.Asm(pc2)
            A2(*repl2)
            code[pc2 - 0x1000:pc2 - 0x1000 + 4] = A2.assemble()[0].to_bytes(4, "little")
        (d / f"{img}.code").write_bytes(bytes(code))
        p = subprocess.run([sys.executable, "-B", str(HERE / "test.py"), "--img", str(d), "--work", str(work / "w"),
                            "--keys", "1", "--msgs", "2" if stub is None else "1", "--quick"], capture_output=True, text=True, cwd=HERE)
        ok = "ALL CARRY1 TESTS PASSED" in p.stdout
        caught += not ok
        why = (p.stderr.strip().splitlines() or ["?"])[-1][:110]
        print(f"{name:42s} {img:6s} {pc:#x} {rv.text(old, pc):24s} -> {rv.text(new, pc):24s} "
              f"{'NOT CAUGHT' if ok else 'caught'}: {why}", flush=True)
    assert caught == len(MUTANTS), "a planted defect was not caught"
    print(f"ALL {caught} PLANTED DEFECTS CAUGHT")


if __name__ == "__main__":
    main()
