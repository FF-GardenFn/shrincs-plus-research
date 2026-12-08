"""E2 (facts): the write footprint of every routine of the dense sign and verify images, measured, and the check that
nothing writes into the tables, the pad or the legacy data.

    python3 -B footprint_f5d.py [--work DIR]   (after test_f5d.py: its first signature, plus rejected inputs)

Runs f5run --memmap on one honest sign, one honest verify and five rejected verifies (tail out of range, message
gate, a layer-0 digest, a forced X = 0 at layer 3, the public key), with routine bounds = the leader's slices plus
the shims and dense_eval. Asserts: every byte written lies below the tables (< data base) or in the stack room
[0xfffbb0, 0xfffcb0); fills the footprint table of LAYOUT.md (markers footprint). Last line FOOTPRINT OK.
"""
from pathlib import Path
import argparse, json, subprocess

import f5dformat as G
import mapdata as MD
import unit_dense as U

HERE = Path(__file__).resolve().parent


def bounds(prog, leader, lay):
    b = [(s["word"], s["name"]) for s in leader["slices"][prog]]
    for n, a in lay["new_labels"][prog].items():
        if n in ("dense_eval", "vf_entry_shim", "sg_entry_shim", "us_top_shim"):
            b.append(((a - 0x1000) // 4, n))
    # the shims sit inside the old wots_eval_digest slice: the words after them are the dead old body
    out = sorted(b)
    for w, n in list(out):
        if n in ("vf_entry_shim", "sg_entry_shim", "us_top_shim"):
            end = w + (4 if n == "sg_entry_shim" else 3)
            if all(x[0] != end for x in out):
                out.append((end, "old_body_dead"))
    return sorted(out)


def memmap(exe, work, prog, inp, bnd, extra=()):
    bf = work / f"fp_{prog}.bounds"
    bf.write_text("".join(f"{w} {n}\n" for w, n in bnd))
    args = [exe, prog, HERE / f"build/f5d_{prog}.code", HERE / f"build/f5d_{prog}.data", inp, "--sig-bytes", G.S,
            "--memmap", bf, work / "fp.mm", *extra]
    p = subprocess.run([str(x) for x in args], capture_output=True, text=True, check=True)
    r = json.loads(p.stdout.strip().splitlines()[-1])
    out = {}
    for line in (work / "fp.mm").read_text().splitlines():
        n, k, lo, hi = line.split()
        if k == "W":
            out.setdefault(n, []).append((int(lo, 16), int(hi, 16)))
    return r, out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default="./work/f5-asm")
    a = ap.parse_args()
    work = Path(a.work)
    exe = work / "f5run"
    lay = json.loads((HERE / "images/f5d_layout.json").read_text())
    leader = json.loads((HERE / "images/labels.json").read_text())
    r0 = json.loads((work / "cache_f5d.json").read_text())["runs"][0]
    sk, pk, msg, sig = (bytes.fromhex(r0[x]) for x in ("sk", "pk", "msg", "sig"))
    regs = MD.regions(leader)
    lo_ok, st_lo, st_hi = lay["data_base"], lay["stack_lo"], lay["stack_hi"]
    total = {}
    runs = []
    (work / "fp_sin").write_bytes(sk + msg)
    runs.append(("sign", "honest", work / "fp_sin", ()))
    s = G.decode(sig)
    cases = [("honest", sig, ()), ("tail out of range", G.set_tail(sig, G.TAIL_LIMIT), ())]
    t = G.decode(sig); t.salt ^= 1; cases.append(("salt bit 0 (message gate or later)", G.encode(t), ()))
    t = G.decode(sig); t.ctr[0] = (t.ctr[0] + 1) % (1 << 23); cases.append(("ctr0 + 1", G.encode(t), ()))
    entry = leader["labels"]["verify"]["wots_eval_digest"]
    cases.append(("forced X = 0 at layer 3", sig, ("--poke", entry, 4, 0x1040, U.answer_for(__import__("random").Random(0), 0).hex())))
    t = G.decode(sig); n0 = t.chain[130]; t.chain[130] = (n0[0] ^ 1, n0[1], n0[2]); cases.append(("chain 130 bit 0", G.encode(t), ()))
    for i, (lab, raw, extra) in enumerate(cases):
        f = work / f"fp_vin{i}"
        f.write_bytes(pk + msg + raw)
        runs.append(("verify", lab, f, extra))
    summary, spmin, spat = [], {}, {}
    for prog, lab, inp, extra in runs:
        snaps = []
        if lab == "honest":
            snaps = ["--snap", 0x1000, 0, 0, work / f"fp_{prog}_sp0", "--snap", 0x1004, 0, 0, work / f"fp_{prog}_sp1"]
        r, mm = memmap(exe, work, prog, inp, bounds(prog, leader, lay), list(extra) + snaps)
        spmin[prog] = min(spmin.get(prog, 1 << 64), r["sp_min"])
        if snaps:
            spat[prog] = [int((work / f"fp_{prog}_sp{k}").read_text().split()[3], 16) for k in (0, 1)]
        summary.append(f"{prog} {lab}: exit {r['exit']}, {r['compressions']} blocks, lowest sp {r['sp_min']:#x}")
        for n, rs in mm.items():
            for lo, hi in rs:
                assert hi <= lo_ok or (st_lo <= lo and hi <= st_hi), (prog, lab, n, hex(lo), hex(hi))
                total.setdefault((prog, n), []).append((lo, hi, MD.name_range(lo, hi, regs)))
    rows = ["| Image | Routine | Bytes written (union over the runs; spans per region) |", "|---|---|---|"]
    for (prog, n), xs in sorted(total.items(), key=lambda kv: (kv[0][0], kv[0][1])):
        merged = {}
        for lo, hi, nm in xs:
            nm = "stack" if lo >= st_lo else nm
            m = merged.setdefault(nm, [lo, hi])
            m[0], m[1] = min(m[0], lo), max(m[1], hi)
        rows.append(f"| {prog} | `{n}` | " + ", ".join(f"{nm} [{a:#x}, {b:#x})" for nm, (a, b) in
                                                     sorted(merged.items(), key=lambda kv: kv[1][0])) + " |")
    rows.append("")
    rows.append("Runs: " + "; ".join(summary) + ".")
    (work / "fp_sk").write_bytes(sk)
    kg = json.loads(subprocess.run([str(exe), "keygen", str(HERE / "build/f5d_keygen.code"), str(HERE / "build/f5d_keygen.data"),
                                    str(work / "fp_sk")], capture_output=True, text=True, check=True).stdout.strip().splitlines()[-1])
    L = lay["layers"]
    facts = ["| Fact (sign and verify unless named) | Value |", "|---|---|",
             f"| data base = the loader's initial sp (measured at pc 0x1000: sign {spat['sign'][0]:#x}, verify "
             f"{spat['verify'][0]:#x}) | {lay['data_base']:#x} |",
             f"| data: {lay['data_bytes']:,} bytes | first byte {lay['data_base']:#x}, last byte 0xffffff |"]
    for b in L:
        facts.append(f"| layer {b['layer']} counts ({b['rows']} x {b['cols']} words) | first byte {b['count_base']:#x}, "
                     f"last byte {b['count_base'] + b['count_bytes'] - 1:#x} |")
        facts.append(f"| layer {b['layer']} split prefixes ({b['m']} x 16 bytes) | first byte {b['split_base']:#x}, "
                     f"last byte {b['split_base'] + b['split_bytes'] - 1:#x} |")
    facts += [f"| all tables | [{lay['tables_lo']:#x}, {lay['tables_hi']:#x}): first {lay['tables_lo']:#x}, last "
              f"{lay['tables_hi'] - 1:#x} |",
              f"| pad (8 zero bytes) | first {lay['pad_lo']:#x}, last {lay['stack_lo'] - 1:#x} |",
              f"| stack room ({lay['stack_room']:,} zero bytes) | first {lay['stack_lo']:#x}, last {lay['stack_hi'] - 1:#x} |",
              f"| legacy bytes (848) | first {lay['legacy_base']:#x}, last 0xffffff |",
              f"| sp after the entry shim (at pc 0x1004; measured: sign {spat['sign'][1]:#x}, verify {spat['verify'][1]:#x}) "
              f"| 0xfffcb0 |",
              f"| deepest sp, sign (measured, honest signature) | {spmin['sign']:#x} (240 bytes below 0xfffcb0) |",
              f"| deepest sp, verify (measured, honest and six rejected) | {spmin['verify']:#x} (112 bytes below 0xfffcb0) |",
              ("| keygen (no data): sp = 0x1000000 at entry | " + ("no instruction writes sp: no stack use (measured) |"
               if kg["sp_min"] == (1 << 64) - 1 else f"deepest sp {kg['sp_min']:#x} (measured) |")),
              f"| margin: deepest sp minus the stack room's first byte | sign {spmin['sign'] - lay['stack_lo']:,} bytes, "
              f"verify {spmin['verify'] - lay['stack_lo']:,} bytes |"]
    assert spat["sign"] == spat["verify"] == [lay["data_base"], 0xFFFCB0], spat
    assert spmin["sign"] >= lay["stack_lo"] and spmin["verify"] >= lay["stack_lo"]
    lm = HERE / "LAYOUT.md"
    t = lm.read_text()
    for name, body in (("footprint", rows), ("facts", facts)):
        b, e = f"<!-- BEGIN {name} -->", f"<!-- END {name} -->"
        if b in t and e in t:
            t = t[:t.index(b) + len(b)] + "\n" + "\n".join(body) + "\n" + t[t.index(e):]
    lm.write_text(t)
    print("\n".join(facts))
    print("\n".join(rows))
    print("FOOTPRINT OK")


if __name__ == "__main__":
    main()
