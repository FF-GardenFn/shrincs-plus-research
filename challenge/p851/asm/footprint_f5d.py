"""p851 (facts): the write footprint of every routine of the dense sign and verify images, measured, and the
check that nothing writes into the tables, the pad or the legacy data. Ported from f5/asm/footprint_f5d.py; it no
longer needs the Python wire codec (N's wire is not last night's): the rejected inputs are made on the tail integer
and on raw bits.

    python3 -B footprint_f5d.py [--work DIR]

Runs f5run --memmap on one honest sign (key 0, message 0 of the tests), the honest verify and six rejected verifies
(tail out of range, salt bit 0, ctr0 + 1, a forced X = 0 at layer 3, chain field 130 bit 0), with routine bounds =
N's slices plus the shims and dense_eval. Asserts: every byte written lies below the data base or in the stack room;
the loader's sp is the data base and the shim's is 0xfffcb0. Fills the facts and footprint tables of LAYOUT.md.
Last line FOOTPRINT OK.
"""
from pathlib import Path
import argparse, hashlib, json, random, subprocess

import params as PR
import unit_dense as U

HERE = Path(__file__).resolve().parent
SHIMS = {"sg_entry_shim": 3, "vf_entry_shim": 3}


def regions(lab):
    a = lab["addr"]
    r = [("sk", 0, 32), ("pk", 32, 48), ("msg", 48, 80), ("sig", 80, 80 + PR.SIG_BYTES)]
    sizes = dict(ADDR_HBUF=64, ADDR_HOUT=32, ADDR_DIG=32, ADDR_CLAIM=32, ADDR_SALT=24, ADDR_CTRS=32,
                 ADDR_POS=8, ADDR_UINIT=8, ADDR_EDGES=96, ADDR_OWNERS=144, ADDR_DIGS=768, ADDR_WOTS_DIG=184,
                 ADDR_WBUF=384, ADDR_MIDBUF=192, ADDR_TAIL=160, ADDR_AUTH0=32, ADDR_MSTACK=512, ADDR_OSTACK=512,
                 ADDR_NARR=0x1700, ADDR_LIMBS=0x180, ADDR_ROW_A=8192, ADDR_ROW_B=8192, ADDR_TOP=1024)
    for k, v in a.items():
        r.append((k[5:], v, v + sizes[k]))
    r.append(("GC_TOPTABLE", 0x20000, 0x24000))
    r.append(("rodata", 0xFFFCB0, 1 << 24))
    return sorted(r, key=lambda t: t[1])


def name_range(lo, hi, regs):
    hit = [n for n, a, b in regs if a < hi and lo < b]
    return "/".join(hit) if hit else "?"


def bounds(prog, leader, lay):
    b = [(s["word"], s["name"]) for s in leader["slices"][prog]]
    for n, a in lay["new_labels"][prog].items():
        if n == "dense_eval" or n in SHIMS:
            b.append(((a - 0x1000) // 4, n))
    out = sorted(b)
    for w, n in list(out):
        if n in SHIMS and all(x[0] != w + SHIMS[n] for x in out):
            out.append((w + SHIMS[n], "old_body_dead"))
    return sorted(out)


def memmap(exe, work, prog, inp, bnd, extra=()):
    bf = work / f"fp_{prog}.bounds"
    bf.write_text("".join(f"{w} {n}\n" for w, n in bnd))
    args = [exe, prog, HERE / f"build/f5d_{prog}.code", HERE / f"build/f5d_{prog}.data", inp, "--sig-bytes", PR.SIG_BYTES,
            "--memmap", bf, work / "fp.mm", *extra]
    p = subprocess.run([str(x) for x in args], capture_output=True, text=True, check=True)
    r = json.loads(p.stdout.strip().splitlines()[-1])
    out = {}
    for line in (work / "fp.mm").read_text().splitlines():
        n, k, lo, hi = line.split()
        if k == "W":
            out.setdefault(n, []).append((int(lo, 16), int(hi, 16)))
    return r, out


def with_top(sig, f):
    """483's tail: replace topBits by f(topBits), keeping the symbols and ctrHi."""
    B = PR.SYM_RADIX ** PR.N_SYMS
    v = int.from_bytes(sig[PR.TAIL_AT:PR.TAIL_AT + PR.TAIL_BYTES], "little")
    q, rest = v % B, v // B
    h, top = rest % PR.CTR_HI_RADIX, rest // PR.CTR_HI_RADIX
    v = q + B * (h + PR.CTR_HI_RADIX * f(top))
    return sig[:PR.TAIL_AT] + v.to_bytes(PR.TAIL_BYTES, "little") + sig[PR.TAIL_AT + PR.TAIL_BYTES:]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default="./work/p851-asm")
    a = ap.parse_args()
    work = Path(a.work)
    exe = work / "f5run"
    lay = json.loads((HERE / "images/f5d_layout.json").read_text())
    leader = json.loads((HERE / "images/labels.json").read_text())
    regs = regions(leader)
    lo_ok, st_lo, st_hi = lay["data_base"], lay["stack_lo"], lay["stack_hi"]
    sk = hashlib.sha256(b"f5 test key 0").digest()
    msg = hashlib.sha256(b"f5 test message 0/0").digest()
    (work / "fp_sk").write_bytes(sk)
    kg = json.loads(subprocess.run([str(exe), "keygen", str(HERE / "build/f5d_keygen.code"), str(HERE / "build/f5d_keygen.data"),
                                    str(work / "fp_sk"), "--out", str(work / "fp_pk"), "16"], capture_output=True, text=True,
                                   check=True).stdout.strip().splitlines()[-1])
    pk = (work / "fp_pk").read_bytes()
    (work / "fp_sin").write_bytes(sk + msg)
    total, summary, spmin, spat = {}, [], {}, {}

    def account(prog, lab, r, mm):
        spmin[prog] = min(spmin.get(prog, 1 << 64), r["sp_min"])
        summary.append(f"{prog} {lab}: exit {r['exit']}, {r['compressions']} blocks, lowest sp {r['sp_min']:#x}")
        for n, rs in mm.items():
            for lo, hi in rs:
                assert hi <= lo_ok or (st_lo <= lo and hi <= st_hi), (prog, lab, n, hex(lo), hex(hi))
                total.setdefault((prog, n), []).append((lo, hi, name_range(lo, hi, regs)))

    snaps = lambda prog: ["--snap", 0x1000, 0, 0, work / f"fp_{prog}_sp0", "--snap", 0x1004, 0, 0, work / f"fp_{prog}_sp1"]
    r, mm = memmap(exe, work, "sign", work / "fp_sin", bounds("sign", leader, lay),
                   ["--out", work / "fp_sig", PR.SIG_BYTES] + snaps("sign"))
    assert r["status"] == "halt" and r["exit"] == 0, r
    spat["sign"] = [int((work / f"fp_sign_sp{k}").read_text().split()[3], 16) for k in (0, 1)]
    account("sign", "honest", r, mm)
    sig = (work / "fp_sig").read_bytes()
    cases = [("honest", sig, ()),
             ("tail out of range", sig[:PR.TAIL_AT] + PR.TAIL_LIMIT.to_bytes(PR.TAIL_BYTES, "little"), ()),
             ("salt bit 0 (message gate or later)", with_top(sig, lambda t: t ^ 1), ()),
             ("ctr0 bit 0 flipped", with_top(sig, lambda t: t ^ (1 << 129)), ()),
             ("forced X = 0 at layer 3", sig, ("--poke", leader["labels"]["verify"]["wots_eval_digest"], 4, 0x1040,
                                               U.answer_for(random.Random(0), 0).hex())),
             ("chain 130 bit 0", bytes(b ^ (1 if i == 15 * 130 else 0) for i, b in enumerate(sig)), ())]
    for i, (lab, raw, extra) in enumerate(cases):
        f = work / f"fp_vin{i}"
        f.write_bytes(pk + msg + raw)
        sn = snaps("verify") if lab == "honest" else []
        r, mm = memmap(exe, work, "verify", f, bounds("verify", leader, lay), list(extra) + sn)
        assert r["status"] == "halt" and (r["exit"] == 0) == (lab == "honest"), (lab, r)
        if sn:
            spat["verify"] = [int((work / f"fp_verify_sp{k}").read_text().split()[3], 16) for k in (0, 1)]
        account("verify", lab, r, mm)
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
              f"| pad ({lay['pad']} zero bytes) | first {lay['pad_lo']:#x}, last {lay['stack_lo'] - 1:#x} |",
              f"| stack room ({lay['stack_room']:,} zero bytes) | first {lay['stack_lo']:#x}, last {lay['stack_hi'] - 1:#x} |",
              f"| legacy bytes (848) | first {lay['legacy_base']:#x}, last 0xffffff |",
              f"| sp at pc 0x1004 (measured: sign {spat['sign'][1]:#x}, after the shim and N's gc_tb; verify "
              f"{spat['verify'][1]:#x}, after the shim and unpack_sig) | 0xfffcb0 |",
              f"| deepest sp, sign (measured, honest signature) | {spmin['sign']:#x} ({0xFFFCB0 - spmin['sign']} bytes below 0xfffcb0) |",
              f"| deepest sp, verify (measured, honest and five rejected) | {spmin['verify']:#x} "
              f"({0xFFFCB0 - spmin['verify']} bytes below 0xfffcb0) |",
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
