"""Data for PROOF-MAP.md (stage 3): per-routine measured cycles of the new code, and the leader proof files that pin
each patched word.

    python3 -B proofmap.py [--work DIR] [--keys N] [--msgs M]      (defaults 3 x 3)

1. Cycles: every appended routine of the new sign and verify images is measured on honest runs (keys and messages as
   in test.py): call-entered routines with `--measure` (entry to the return to `ra`, callees included), the two
   jump-entered stubs (`gcpk2`, `vf179n`) with `--interval` (entry to the pc they jump back to). Max and count.
2. Pinning: every leader Machine proof file (`.cache/master881/.../Bgs4/Machine/*.lean`) is scanned for the word
   ranges it fixes: `sb i n` / `hb i n` helpers, `(signCode|verifyCode).drop i).take n`, AutoLayout slices and
   `CodeAt` witnesses by name (`SG_CODE_x`, `codeAt_VR_x`, ...), Base.lean's aliases of those slices
   (`packSigCode`, ...), and literal code lists located in the leader images (`VerTree.verifyTopCode`, ...).
   A file pins a patched word when one of its ranges contains it.
Prints JSON; last line PROOFMAP DONE.
"""
from pathlib import Path
import argparse, hashlib, json, re, subprocess
import leanwords as L, build as B, fragments as F

HERE = Path(__file__).resolve().parent
IMG = HERE / "images"
MDIR = L.PARENT_BGS4 / "Machine"
ALL = 0xFFFFFFFE


def run(work, mode, img, inp, *opts):
    p = subprocess.run([str(work / "c1run"), mode, str(img) + ".code", str(img) + ".data", str(inp), *map(str, opts)],
                       capture_output=True, text=True)
    if p.returncode:
        raise SystemExit(p.stderr)
    return json.loads(p.stdout.strip().splitlines()[-1])


def cycles(work, keys, msgs):
    lay = json.loads((IMG / "layout.json").read_text())
    sl = {k: int(v, 16) for k, v in lay["sign"]["labels"].items()}
    vl = {k: int(v, 16) for k, v in lay["verify"]["labels"].items()}
    SG, VR = B.leader_labels("SG"), B.leader_labels("VR")
    sign_calls = ["cinit", "tsetup", "htsel", "sdec", "node_split", "hdig", "ctr_radix"]
    verify_calls = ["cinit", "vdec", "rsn179", "ctr_radix"]
    group = list(F.ROUTINES)
    out = {}

    def acc(key, xs):
        if xs:
            m = out.setdefault(key, dict(n=0, max=0))
            m["n"] += len(xs)
            m["max"] = max(m["max"], max(xs))

    for k in range(keys):
        sk = hashlib.sha256(b"carry1 test key %d" % k).digest()
        (work / "sk").write_bytes(sk)
        run(work, "keygen", IMG / "keygen", work / "sk", "--out", work / "pk", 16)
        pk = (work / "pk").read_bytes()
        for j in range(msgs):
            msg = hashlib.sha256(b"carry1 test message %d/%d" % (k, j)).digest()
            (work / "skmsg").write_bytes(sk + msg)
            for batch_names, img, mode, inp, extra, lab, ivs in (
                    (sign_calls, "sign", "sign", work / "skmsg", ["--out", work / "sig", 2874], sl,
                     [("gcpk2", sl["gcpk2"], B.addr(1437))]),
                    (group, "sign", "sign", work / "skmsg", [], sl, []),
                    (verify_calls, "verify", "verify", None, ["--sig-bytes", 2874], vl,
                     [("vf179n", vl["vf179n"], VR["us_ret"])]),
                    (group, "verify", "verify", None, ["--sig-bytes", 2874], vl, [])):
                if mode == "verify":
                    (work / "vin").write_bytes(pk + msg + (work / "sig").read_bytes())
                    inp = work / "vin"
                opts = []
                for n in batch_names:
                    opts += ["--measure", hex(lab[n]), hex(ALL), work / f"m_{img}_{n}.txt"]
                for n, a, b in ivs:
                    opts += ["--interval", hex(a), hex(b), work / f"i_{img}_{n}.txt"]
                r = run(work, mode, IMG / img, inp, *extra, *opts)
                assert r["status"] == "halt" and r["exit"] == 0, r
                for n in batch_names:
                    acc(f"{img}:{n}", [int(x.split()[0]) for x in (work / f"m_{img}_{n}.txt").read_text().splitlines()])
                for n, a, b in ivs:
                    acc(f"{img}:{n}", [int(x) for x in (work / f"i_{img}_{n}.txt").read_text().splitlines()])
    return out


def leader_slices():
    """name -> (image, first word, length) of the leader's AutoLayout slices."""
    text = (MDIR / "AutoLayout.lean").read_text()
    out = {}
    for m in re.finditer(r"def (KG|SG|VR)_IDX_(\w+) : Nat := (\d+)\ndef \1_LEN_\2 : Nat := (\d+)", text):
        img = {"KG": "keygen", "SG": "sign", "VR": "verify"}[m.group(1)]
        out[(m.group(1), m.group(2))] = (img, int(m.group(3)), int(m.group(4)))
    return out


def pinning():
    P = L.parent_lists()
    imgs = {"sign": P["signCode"], "verify": P["verifyCode"], "keygen": P["keygenCode"]}
    slices = leader_slices()
    base = (MDIR / "Base.lean").read_text()
    alias = {m.group(1): (m.group(2), m.group(3)) for m in
             re.finditer(r"def (\w+Code)\s*: List \(BitVec 32\) := AutoLayout\.(KG|SG|VR)_CODE_(\w+)", base)}
    files = {}
    literal = {}                                   # literal code lists: name -> (image, first word, length)
    for f in sorted(MDIR.glob("*.lean")):
        if f.name in ("AutoLayout.lean", "Images.lean"):
            continue
        for m in re.finditer(r"def (\w+) : List \(BitVec 32\) := \[(.*?)\]", f.read_text(), re.S):
            ws = [int(w, 16) for w in re.findall(r"0x([0-9a-fA-F]+)#32", m.group(2))]
            if len(ws) >= 3:
                for img, code in imgs.items():
                    hits = [i for i in range(len(code) - len(ws) + 1) if code[i:i + len(ws)] == ws]
                    if len(hits) == 1:
                        literal[m.group(1)] = (img, hits[0], len(ws))
    for f in sorted(MDIR.glob("*.lean")):
        if f.name in ("AutoLayout.lean", "Images.lean", "Base.lean"):   # Base only aliases slices (generic CodeAt)
            continue
        t = f.read_text()
        rs = set()
        for m in re.finditer(r"\((sb|hb) (\d+) (\d+)\)", t):
            rs.add(("sign", int(m.group(2)), int(m.group(3))))
        for m in re.finditer(r"\((signCode|verifyCode|keygenCode)\.drop (\d+)\)\.take (\d+)", t):
            rs.add(({"signCode": "sign", "verifyCode": "verify", "keygenCode": "keygen"}[m.group(1)], int(m.group(2)), int(m.group(3))))
        for m in re.finditer(r"\b(?:codeAt_)?(KG|SG|VR)_(?:CODE|PC|IDX)_(\w+)", t):
            key = (m.group(1), m.group(2))
            if key in slices:
                rs.add(slices[key])
        for name, key in alias.items():
            if re.search(r"\b%s\b" % name, t) and key in slices:
                rs.add(slices[key])
        for name, r in literal.items():
            if re.search(r"\b%s\b" % name, t):
                rs.add(r)
        files[f.name] = sorted(rs)
    return files


def importers():
    """file -> the Machine files that import it (directly)."""
    imp = {}
    for f in sorted(MDIR.glob("*.lean")):
        for m in re.finditer(r"^import ShrincsGolfCandidate\.Bgs4\.Machine\.(\w+)", f.read_text(), re.M):
            imp.setdefault(m.group(1) + ".lean", []).append(f.name)
    return imp


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default="./work/carry1-asm/pmap")
    ap.add_argument("--keys", type=int, default=3)
    ap.add_argument("--msgs", type=int, default=3)
    args = ap.parse_args()
    work = Path(args.work)
    work.mkdir(parents=True, exist_ok=True)
    subprocess.run(["clang", "-O2", "-Wall", "-o", str(work / "c1run"), str(HERE / "c1run.c")], check=True)
    lay = json.loads((IMG / "layout.json").read_text())
    patched = {img: sorted(int(i) for i in lay[img]["replaced"]) for img in ("sign", "verify")}
    files = pinning()
    pins = {img: {i: [] for i in patched[img]} for img in patched}
    for fname, rs in files.items():
        for img, lo, n in rs:
            for i in patched.get(img, []):
                if lo <= i < lo + n and fname not in pins[img][i]:
                    pins[img][i].append(fname)
    direct = sorted({f for img in pins for fs in pins[img].values() for f in fs})
    imp = importers()
    down, todo = set(), list(direct)
    while todo:
        f = todo.pop()
        for g in imp.get(f, []):
            if g not in down and g not in direct:
                down.add(g)
                todo.append(g)
    cyc = cycles(work, args.keys, args.msgs) if args.keys else {}
    print(json.dumps(dict(pins=pins, direct=direct, downstream=sorted(down), cycles=cyc), indent=1))
    print("PROOFMAP DONE")


if __name__ == "__main__":
    main()
