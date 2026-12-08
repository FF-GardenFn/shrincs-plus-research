"""p848, before the merge: test OUR routine alone (no word of K's images). dense_eval (src/f5d_dense.s, K's digest
read) is assembled by itself at 0x1000; the data is our tables, pad and stack room exactly as laid out
(images/f5d_layout.json), then a SYNTHETIC 1,200-byte block at 0xfffb50 holding only the row fields dense_eval reads
(+16 L, +32/+40 T*C, +48 count base, +56 split base, +64 stride, +72 u0 | m << 32, +80 s, +88 P; zeros elsewhere).
unit_dense.run_unit then drives it on 5,000+ digests (random, boundaries, X = 0, 1, T C, T C + 1, 35 * 2^122 - 1)
against dense_ref.py, with answers built for K's parse.

    python3 -B unit_p848.py [--work DIR]
"""
from pathlib import Path
import argparse, json, subprocess

import build as B
import dense_ref as D
import params as PR
import unit_dense as U

HERE = Path(__file__).resolve().parent


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default="./work/p848-asm")
    a = ap.parse_args()
    work = Path(a.work); work.mkdir(parents=True, exist_ok=True)
    exe = work / "f5run"
    if not exe.exists() or exe.stat().st_mtime < (HERE / "f5run.c").stat().st_mtime:
        subprocess.run(["cc", "-O2", "-o", str(exe), str(HERE / "f5run.c")], check=True)
    lay = json.loads((HERE / "images/f5d_layout.json").read_text())
    words, labels = B.assemble(HERE / "src/f5d_dense.s")
    assert labels["dense_eval"] == 0x1000
    code = work / "dense_only.code"
    code.write_bytes(b"".join(w.to_bytes(4, "little") for w in words))
    leg = bytearray(PR.LEGACY_BYTES)
    put = lambda off, v: leg.__setitem__(slice(off, off + 8), v.to_bytes(8, "little"))
    for b in lay["layers"]:
        l, sh = b["layer"], D.LAYERS[b["layer"]]
        r = 128 * l
        TC = sh.T * sh.C
        put(r + 16, sh.L); put(r + 32, TC & ((1 << 64) - 1)); put(r + 40, TC >> 64)
        put(r + 48, b["count_base"]); put(r + 56, b["split_base"]); put(r + 64, b["stride"])
        put(r + 72, b["u0"] | b["m"] << 32); put(r + 80, sh.s); put(r + 88, sh.P)
    tables = (HERE / "build/f5d_tables.bin").read_bytes()
    data = tables + bytes(lay["pad"] + lay["stack_room"]) + bytes(leg)
    assert len(data) == lay["data_bytes"]
    dfile = work / "dense_only.data"
    dfile.write_bytes(data)
    stats, n = U.run_unit(work, code, data=dfile, entry=0x1000)
    for l, s in stats.items():
        print(f"layer {l}: {s['n']} digests ({s['valid']} valid); cycles valid max {s['max_valid']}, rejected max {s['max_invalid']}")
    print(f"{n} digests agree with dense_ref.py (K's parse, widths {[p['P'] for p in PR.LAYERS]}); dense_eval {len(words)} words")
    print("UNIT_P848 PASSED")


if __name__ == "__main__":
    main()
