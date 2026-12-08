"""D5 data: the measured and static facts behind MAP.md, per routine of sign and verify.

    python3 -B mapdata.py [--work DIR]      (after test_f5.py: uses its first key, message and signature)

Static (from the images and labels.json): word range, size, callees, registers written (with callees), ECALLs, the
Machine/*.lean files that name the routine (`<P>_PC_<name>`, `codeAt_<P>_<name>`, `CODE_<name>`, AutoLayout and
Images excluded). Measured on one honest verify and one honest sign run of f5run: calls and inclusive cycles per
call (--measure; the count of callee-saved registers changed across a call, which must be 0), exclusive cycles
(--profile; a HASH's cycles count at its ECALL), the bytes each routine read and wrote (--memmap, named by the
AutoLayout regions), and the verifier's cycles split by phase (--snap at the phase boundaries). Writes
images/mapdata.json and prints the tables of MAP.md section (f) and the RAM columns.
"""
from pathlib import Path
import argparse, json, re, subprocess

import f5format as F
import rv

HERE = Path(__file__).resolve().parent
IMG = HERE / "images"
MACHINE = Path(__file__).resolve().parents[2] / ".cache/master871/tree/submission/ShrincsGolfCandidate/F5_2871/Machine"
PREFIX = {"sign": "SG", "verify": "VF"}
CALLER_SAVED = (1 << 1) | (7 << 5) | (0xFF << 10) | (0xF << 28)


def regions(lab):
    a = lab["addr"]
    r = [("sk", 0, 32), ("pk", 32, 48), ("msg", 48, 80), ("sig", 80, 80 + F.S)]
    sizes = dict(ADDR_HBUF=64, ADDR_HOUT=32, ADDR_DIG=32, ADDR_CLAIM=32, ADDR_SALT=24, ADDR_CTRS=32,
                 ADDR_POS=8, ADDR_UINIT=8, ADDR_EDGES=96, ADDR_OWNERS=144, ADDR_DIGS=768, ADDR_WOTS_DIG=184,
                 ADDR_WBUF=384, ADDR_MIDBUF=192, ADDR_TAIL=160, ADDR_AUTH0=32, ADDR_MSTACK=512, ADDR_OSTACK=512,
                 ADDR_NARR=32 * F.N_NODES, ADDR_ROW_A=8192, ADDR_ROW_B=8192, ADDR_TOP=1024)
    for k, v in a.items():
        r.append((k[5:], v, v + sizes[k]))
    r.append(("rodata", 0xFFFCB0, 1 << 24))
    r.append(("stack", 0xFF0000, 0xFFFCB0))
    return sorted(r, key=lambda t: t[1])


def name_range(lo, hi, regs):
    hit = [n for n, a, b in regs if a < hi and lo < b]
    return "/".join(hit) if hit else "?"


def fmt_ram(xs):
    """Per region: the span [lo, hi) of the touched bytes and how many bytes were touched."""
    by = {}
    for lo, hi, nm in xs:
        a = by.setdefault(nm, [lo, hi, 0])
        a[0], a[1], a[2] = min(a[0], lo), max(a[1], hi), a[2] + hi - lo
    return ", ".join(f"{nm} [{lo:#x},{hi:#x}) {n} B" for nm, (lo, hi, n) in sorted(by.items(), key=lambda kv: kv[1][0])) or "-"


def words(prog):
    b = (IMG / f"f5_{prog}.code").read_bytes()
    return [int.from_bytes(b[i:i + 4], "little") for i in range(0, len(b), 4)]


def static(prog, lab):
    ws = words(prog)
    sl = lab["slices"][prog]
    start = {s["addr"]: s["name"] for s in sl}
    out = {}
    for s in sl:
        callees, wr, ecalls = set(), set(), 0
        for i in range(s["word"], s["word"] + s["len"]):
            w, pc = ws[i], 0x1000 + 4 * i
            m, _, tgt = rv.decode(w, pc)
            rd = (w >> 7) & 31
            if m == "jal" and rd == 1:
                callees.add(start[tgt])
            if m == "ecall":
                ecalls += 1
            if m not in ("ecall",) and m not in rv.BRANCHES and m not in rv.STORES and rd:
                wr.add(rd)
        out[s["name"]] = dict(first=s["word"], len=s["len"], addr=s["addr"], callees=sorted(callees), wr=wr, ecalls=ecalls)
    changed = True                                   # registers written including callees
    while changed:
        changed = False
        for n, d in out.items():
            for c in d["callees"]:
                if not out[c]["wr"] <= d["wr"]:
                    d["wr"] |= out[c]["wr"]; changed = True
    names = {v: k for k, v in rv.REG.items() if not k.startswith("x") and k != "fp"}
    for d in out.values():
        d["wr"] = [names[r] for r in sorted(d["wr"])]
    texts = {f.name: f.read_text() for f in MACHINE.glob("*.lean") if f.name not in ("AutoLayout.lean", "Images.lean")}
    for n, d in out.items():
        P = PREFIX[prog]
        pat = re.compile(r"\b(%s_PC_%s|codeAt_%s_%s|%s_CODE_%s|CODE_%s)\b" % (P, n, P, n, P, n, n))
        d["proofs"] = sorted(f[:-5] for f, t in texts.items() if pat.search(t))
    return out


def run(exe, *args):
    p = subprocess.run([str(exe), *map(str, args)], capture_output=True, text=True, check=True)
    return json.loads(p.stdout.strip().splitlines()[-1])


def measured(exe, work, prog, st, inp):
    code, data = IMG / f"f5_{prog}.code", IMG / f"f5_{prog}.data"
    bounds = work / f"{prog}.bounds"
    bounds.write_text("".join(f"{d['first']} {n}\n" for n, d in sorted(st.items(), key=lambda kv: kv[1]["first"])))
    res = run(exe, prog, code, data, inp, "--profile", work / f"{prog}.prof", "--memmap", bounds, work / f"{prog}.mm")
    prof = {}
    for line in (work / f"{prog}.prof").read_text().splitlines():
        pc, n, cyc = line.split()
        prof[int(pc, 16)] = (int(n), int(cyc))
    for n, d in st.items():
        d["excl_cycles"] = sum(prof.get(d["addr"] + 4 * i, (0, 0))[1] for i in range(d["len"]))
        d["words_executed"] = sum(1 for i in range(d["len"]) if d["addr"] + 4 * i in prof)
    mm = {}
    for line in (work / f"{prog}.mm").read_text().splitlines():
        n, k, lo, hi = line.split()
        mm.setdefault(n, {"R": [], "W": []})[k].append((int(lo, 16), int(hi, 16)))
    called = [n for n in st if n != "start"]
    for i in range(0, len(called), 8):
        grp = called[i:i + 8]
        args = []
        for n in grp:
            args += ["--measure", st[n]["addr"], CALLER_SAVED, work / f"m_{prog}_{n}"]
        run(exe, prog, code, data, inp, *args)
        for n in grp:
            rows = [tuple(map(int, l.split())) for l in (work / f"m_{prog}_{n}").read_text().splitlines()]
            st[n]["calls"] = len(rows)
            st[n]["incl_min"] = min((r[0] for r in rows), default=0)
            st[n]["incl_max"] = max((r[0] for r in rows), default=0)
            st[n]["incl_sum"] = sum(r[0] for r in rows)
            st[n]["saved_changed"] = max((r[2] for r in rows), default=0)
    return res, prof, mm


def phases(exe, work, inp, lab):
    L = lab["labels"]["verify"]
    pts = [("start", 0x1000), ("unpack_sig returned", 0x1004), ("H_msg hashed", L["start"] + 4 * 28),
           ("check_hmsg returned", L["start"] + 4 * 29), ("decode_hmsg returned", L["start"] + 4 * 31),
           ("bgs_verify returned", L["start"] + 4 * 32), ("ht_verify returned", L["start"] + 4 * 33),
           ("layer start", L["hv_layer_loop"]), ("digest decoded", L["ht_verify"] + 4 * 66),
           ("chains done", L["ht_verify"] + 4 * 127), ("leaf compressed", L["ht_verify"] + 4 * 141),
           ("climb done", L["hv_xmss_done"])]
    args = []
    for i, (n, pc) in enumerate(pts):
        args += ["--snap", pc, 0, 0, work / f"ph{i}"]
    res = run(exe, "verify", IMG / "f5_verify.code", IMG / "f5_verify.data", inp, *args)
    t = {n: [int(l.split()[1]) for l in (work / f"ph{i}").read_text().splitlines()] for i, (n, _) in enumerate(pts)}
    tot = res["cycles"]
    rows = [("unpack_sig (wire decode, tail range check)", t["unpack_sig returned"][0] - t["start"][0]),
            ("H_msg request and hash (1 block)", t["H_msg hashed"][0] - t["unpack_sig returned"][0]),
            ("check_hmsg (message gate)", t["check_hmsg returned"][0] - t["H_msg hashed"][0]),
            ("decode_hmsg (pos, edges, BGS digits)", t["decode_hmsg returned"][0] - t["check_hmsg returned"][0]),
            ("bgs_verify (454 blocks)", t["bgs_verify returned"][0] - t["decode_hmsg returned"][0])]
    for l in range(4):
        a, b, c, d, e = (t[k][l] for k in ("layer start", "digest decoded", "chains done", "leaf compressed", "climb done"))
        end = t["layer start"][l + 1] if l < 3 else t["ht_verify returned"][0]
        p = F.LAYERS[l]
        rows += [(f"layer {l}: digest request, hash, decode (1 block)", b - a),
                 (f"layer {l}: {p['L']} chains, {p['verify_chains']} blocks", c - b),
                 (f"layer {l}: leaf compress (6 blocks)", d - c),
                 (f"layer {l}: climb ({p['h']} blocks)", e - d),
                 (f"layer {l}: " + ("copy root to CLAIM" if l < 3 else "public key compare"), end - e)]
    rows.append(("ht_verify prologue/epilogue, final HALT", tot - sum(r[1] for r in rows)))
    return rows, tot, res


def fill_map(sections):
    """Replace the text between `<!-- BEGIN name -->` and `<!-- END name -->` in MAP.md by the generated tables."""
    mp = HERE / "MAP.md"
    if not mp.exists():
        return 0
    t = mp.read_text()
    n = 0
    for name, body in sections.items():
        b, e = f"<!-- BEGIN {name} -->", f"<!-- END {name} -->"
        if b in t and e in t:
            t = t[:t.index(b) + len(b)] + "\n" + body.rstrip() + "\n" + t[t.index(e):]
            n += 1
    mp.write_text(t)
    return n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default="./work/f5-asm")
    a = ap.parse_args()
    work = Path(a.work)
    exe = work / "f5run"
    lab = json.loads((IMG / "labels.json").read_text())
    r0 = json.loads((work / "cache.json").read_text())["runs"][0]
    (work / "map_vin").write_bytes(bytes.fromhex(r0["pk"]) + bytes.fromhex(r0["msg"]) + bytes.fromhex(r0["sig"]))
    (work / "map_sin").write_bytes(bytes.fromhex(r0["sk"]) + bytes.fromhex(r0["msg"]))
    regs = regions(lab)
    doc, sections = {}, {}
    for prog, inp in (("verify", work / "map_vin"), ("sign", work / "map_sin")):
        st = static(prog, lab)
        res, prof, mm = measured(exe, work, prog, st, inp)
        for n, d in st.items():
            d["ram"] = {k: [(lo, hi, name_range(lo, hi, regs)) for lo, hi in mm.get(n, {}).get(k, [])] for k in "RW"}
        doc[prog] = dict(total=res, routines=st)
        L = [f"One honest {prog} run (key 0, message 0 of test_f5.py): {res['cycles']:,} cycles, "
             f"{res['compressions']:,} blocks.", "",
             "| Routine | Words | Size | Calls | Incl. cycles/call (min..max) | Excl. cycles | Callees | Proof files |",
             "|---|---|---|---|---|---|---|---|"]
        for n, d in sorted(st.items(), key=lambda kv: kv[1]["first"]):
            inc = "-" if n == "start" else f"{d['incl_min']:,}..{d['incl_max']:,}"
            L.append(f"| `{n}` | {d['first']}..{d['first'] + d['len'] - 1} | {d['len']} | {d.get('calls', 1):,} | {inc} | "
                     f"{d['excl_cycles']:,} | {', '.join(d['callees']) or '-'} | {', '.join(d['proofs']) or '-'} |")
        sections[f"{prog}-table"] = "\n".join(L)
        R = []
        for n, d in sorted(st.items(), key=lambda kv: kv[1]["first"]):
            R.append(f"- `{n}`: registers written (with callees) {' '.join(d['wr'])}; callee-saved registers changed "
                     f"across a call: {d.get('saved_changed', 0)}. Read: {fmt_ram(d['ram']['R'])}. "
                     f"Written: {fmt_ram(d['ram']['W'])}.")
        sections[f"{prog}-ram"] = "\n".join(R)
        for n, d in st.items():
            d["wr"] = list(d["wr"])
            d["ram"] = {k: fmt_ram(v) for k, v in d["ram"].items()}       # per-region spans in the JSON
    rows, tot, _ = phases(exe, work, work / "map_vin", lab)
    P = [f"| Phase | Cycles |", "|---|---|"] + [f"| {n} | {c:,} |" for n, c in rows] + [f"| total | {tot:,} |"]
    sections["verify-phases"] = "\n".join(P)
    doc["verify_phases"] = rows
    (IMG / "mapdata.json").write_text(json.dumps(doc, indent=1, default=list) + "\n")
    for name, body in sections.items():
        print(f"\n<!-- {name} -->\n{body}")
    n = fill_map(sections)
    print(f"\nfilled {n} sections of MAP.md")
    print("MAPDATA DONE")


if __name__ == "__main__":
    main()
