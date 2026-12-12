"""Independent check of the scan (2026-12-11).

Its own block parser, its own snapshot writer, its own derivation of what is published, and two crafted blocks that
hold one case per rule of the definition. It runs the tool's three steps on nine real blocks plus the two crafted
ones and compares every cell of the four tables with values computed here. Nothing is imported from the tool.

usage: python3 -I -B check/check.py census/census.py FIXTURES NEW_WORK
       python3 -I -B check/check.py census/census.py --constructed
The second command substitutes a fixed public point and one input for the
publication in the historical sample. It runs the eighteen cases alone.
"""
import csv, hashlib, json, pathlib, struct, subprocess, sys, datetime, tempfile

TOOL = pathlib.Path(sys.argv[1])
constructed = sys.argv[2:] == ["--constructed"]
if constructed:
    scratch = tempfile.TemporaryDirectory(dir=pathlib.Path(__file__).resolve().parent)
    WORK = pathlib.Path(scratch.name) / "work"
else:
    INPUTS, WORK = map(pathlib.Path, sys.argv[2:4])
OWN, AWAY = "its own script was spent before", "the key was shown elsewhere"
MAGIC = bytes.fromhex("f9beb4d9")
sha = lambda b: hashlib.sha256(b).digest()
dsha = lambda b: sha(sha(b))
h160 = lambda b: hashlib.new("ripemd160", sha(b)).digest()

# ---------- serialization, written from the protocol, not from the tool
def cs(n):
    return bytes([n]) if n < 253 else b"\xfd" + struct.pack("<H", n) if n < 65536 else b"\xfe" + struct.pack("<I", n)
def push(b):
    n = len(b)
    return bytes([n]) + b if n <= 75 else b"\x4c" + bytes([n]) + b if n < 256 else b"\x4d" + struct.pack("<H", n) + b
def tx(vin, vout):
    """vin: (prev32, index, scriptSig, [witness items]); vout: (sats, script). Returns (txid, raw)."""
    body = cs(len(vin)) + b"".join(p + struct.pack("<I", i) + cs(len(s)) + s + b"\xff\xff\xff\xff" for p, i, s, _ in vin)
    body += cs(len(vout)) + b"".join(struct.pack("<q", v) + cs(len(s)) + s for v, s in vout)
    legacy = struct.pack("<i", 2) + body + bytes(4)
    if not any(w for *_, w in vin):
        return dsha(legacy), legacy
    wit = b"".join(cs(len(w)) + b"".join(cs(len(x)) + x for x in w) for *_, w in vin)
    return dsha(legacy), struct.pack("<i", 2) + b"\x00\x01" + body + wit + bytes(4)
def merkle(ids):
    ids = list(ids)
    while len(ids) > 1:
        if len(ids) % 2: ids.append(ids[-1])
        ids = [dsha(ids[i] + ids[i + 1]) for i in range(0, len(ids), 2)]
    return ids[0]
def block(prev, time, txs):
    head = struct.pack("<i", 0x20000000) + prev + merkle(t for t, _ in txs) + struct.pack("<III", time, 0x17053894, 7)
    return dsha(head), head + cs(len(txs)) + b"".join(r for _, r in txs)

# ---------- an independent parser
class R:
    def __init__(s, b): s.b, s.p = b, 0
    def take(s, n):
        v = s.b[s.p:s.p + n]; assert len(v) == n; s.p += n; return v
    def u(s, f): return struct.unpack("<" + f, s.take(struct.calcsize(f)))[0]
    def n(s):
        v = s.take(1)[0]
        return v if v < 253 else s.u("H") if v == 253 else s.u("I") if v == 254 else s.u("Q")
def parse(raw):
    r = R(raw); head = r.take(80); out = []
    for _ in range(r.n()):
        start = r.p; r.take(4); seg = raw[r.p:r.p + 2] == b"\x00\x01"
        if seg: r.take(2)
        a = r.p
        vin = [(r.take(32), r.u("I"), r.take(r.n()), r.take(4)) for _ in range(r.n())]
        vout = [(r.u("q"), r.take(r.n())) for _ in range(r.n())]
        b = r.p
        wits = [[r.take(r.n()) for _ in range(r.n())] for _ in vin] if seg else [[] for _ in vin]
        lock = r.take(4)
        txid = dsha(raw[start:start + 4] + raw[a:b] + lock)
        out.append((txid, [(p, i, s, w) for (p, i, s, _), w in zip(vin, wits)], vout))
    assert r.p == len(raw)
    assert merkle(t for t, *_ in out) == head[36:68], "merkle"
    return dsha(head), head[4:36], struct.unpack("<I", head[68:72])[0], out

# ---------- the definition, written from the brief
def kkind(k):
    if len(k) == 33 and k[0] in (2, 3): return "compressed"
    if len(k) == 65 and k[0] == 4: return "uncompressed"
    if len(k) == 65 and k[0] in (6, 7): return "hybrid"
def pushes(s):
    out, p = [], 0
    while p < len(s):
        op = s[p]; p += 1
        if op <= 75: n = op
        elif op in (76, 77, 78):
            w = 1 << (op - 76)
            if p + w > len(s): return out, False
            n = int.from_bytes(s[p:p + w], "little"); p += w
        else:
            out.append((op, None)); continue
        if p + n > len(s): return out, False
        out.append((op, s[p:p + n])); p += n
    return out, True
def encodings(k):
    yield k
    if len(k) == 65:
        x, y = k[1:33], k[33:]
        odd = y[-1] & 1
        for e in (bytes([2 + odd]) + x, b"\x04" + x + y, bytes([6 + odd]) + x + y):
            if e != k: yield e
def multisig(s):
    ops, ok = pushes(s)
    if not ok or len(ops) < 4 or ops[-1] != (0xae, None): return None
    def num(o):
        op, d = o
        if 81 <= op <= 96 and d is None: return op - 80
        if op == 1 and d and 17 <= d[0] <= 20: return d[0]
        return 0
    m, n, keys = num(ops[0]), num(ops[-2]), [d for _, d in ops[1:-2]]
    if 1 <= m <= n == len(keys) and all(d and kkind(d) for d in keys): return m, n, keys
def skind(s):
    ms = multisig(s)
    if ms:
        return f"multisig-{ms[0]}-of-{ms[1]}-" + ("all-compressed" if all(len(k) == 33 for k in ms[2]) else "not-all-compressed")
    if len(s) == 22 and s[:2] == b"\x00\x14": return "wrapped-p2wpkh"
    if len(s) == 34 and s[:2] == b"\x00\x20": return "wrapped-p2wsh"
    return "other"
def classify(s):
    if len(s) == 25 and s[:3] == b"\x76\xa9\x14" and s[23:] == b"\x88\xac": return "p2pkh", s[3:23]
    if len(s) == 23 and s[:2] == b"\xa9\x14" and s[22] == 0x87: return "p2sh", s[2:22]
    if len(s) == 22 and s[:2] == b"\x00\x14": return "p2wpkh", s[2:]
    if len(s) == 34 and s[:2] == b"\x00\x20": return "p2wsh", s[2:]
    if len(s) == 34 and s[:2] == b"\x51\x20": return "p2tr", None
    if len(s) in (35, 67) and s[0] == len(s) - 2 and s[-1] == 0xac and kkind(s[1:-1]): return "p2pk", s[1:-1]
    if multisig(s): return "multisig", None
    return "nonstandard", None
def shown_by_key(k, found):
    for e in encodings(k):
        d = h160(e)
        found.add(("p2pkh", d, kkind(e), False)); found.add(("p2wpkh", d, kkind(e), False))
        found.add(("p2sh", h160(b"\x00\x14" + d), "wrapped-p2wpkh", False))
def shown_by_script(s, witness, found):
    if witness:
        d = sha(s)
        found.add(("p2wsh", d, skind(s), False)); found.add(("p2sh", h160(b"\x00\x20" + d), "wrapped-p2wsh", False))
    else:
        found.add(("p2sh", h160(s), skind(s), False))
    for _, d in pushes(s)[0]:
        if d and kkind(d): shown_by_key(d, found)
def input_publications(script, wit):
    """Set of (class, digest, kind, own)."""
    found = set()
    ops, _ = pushes(script)
    datas = [d for _, d in ops if d is not None]
    for d in datas:
        if kkind(d): shown_by_key(d, found)
    final = ops[-1][1] if ops and ops[-1][1] is not None else None
    if final is not None:
        shown_by_script(final, False, found)
    for w in wit:
        if kkind(w): shown_by_key(w, found)
    tail = None
    if wit:
        tail = wit[-2] if len(wit) >= 2 and wit[-1][:1] == b"\x50" else wit[-1]
        shown_by_script(tail, True, found)
    own = set()
    if final is not None and kkind(final) and not wit:
        own.add(("p2pkh", h160(final)))
    if not script and len(wit) == 2 and kkind(wit[-1]):
        own.add(("p2wpkh", h160(wit[-1])))
    if final is not None:
        own.add(("p2sh", h160(final)))
    if not script and tail is not None:
        own.add(("p2wsh", sha(tail)))
    return {(c, d, k, (c, d) in own) for c, d, k, _ in found}

# ---------- snapshot writer (Bitcoin Core's coin compression)
def varint(n):
    out, more = [], 0
    while True:
        out.append((n & 0x7f) | more)
        if n <= 0x7f: break
        n = (n >> 7) - 1; more = 0x80
    return bytes(reversed(out))
def camount(n):
    if n == 0: return 0
    e = 0
    while n % 10 == 0 and e < 9: n //= 10; e += 1
    if e < 9:
        d = n % 10; n //= 10
        return 1 + (n * 9 + d - 1) * 10 + e
    return 1 + (n - 1) * 10 + 9
def cscript(s):
    c, d = classify(s)
    if c == "p2pkh": return b"\x00" + d
    if c == "p2sh": return b"\x01" + d
    if c == "p2pk" and len(d) == 33: return d
    if c == "p2pk" and d[0] == 4: return bytes([4 + (d[-1] & 1)]) + d[1:33]
    return varint(len(s) + 6) + s
def write_snapshot(path, base, coins):
    """coins: (txid, vout, height, coinbase, sats, script)"""
    by = {}
    for t, v, h, cb, a, s in coins: by.setdefault(t, []).append((v, h, cb, a, s))
    with open(path, "wb") as f:
        f.write(b"utxo\xff" + struct.pack("<H", 2) + MAGIC + base + struct.pack("<Q", len(coins)))
        for t in sorted(by):
            f.write(t + cs(len(by[t])))
            for v, h, cb, a, s in sorted(by[t]):
                f.write(cs(v) + varint(h * 2 + cb) + varint(camount(a)) + cscript(s))

# ---------- material
if constructed:
    real = {}
    top, tophash, toptime = 0, bytes(32), 1600000000
    Ku = bytes.fromhex("0479be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
                       "483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8")
else:
    man = json.loads(pathlib.Path(__file__).with_name("fixtures-MANIFEST.json").read_text())
    real = {m["height"]: (INPUTS / f"blocks/{m['height']}.bin").read_bytes() for m in man}
    for m in man:
        if sha(real[m["height"]]).hex() != m["raw_sha256"]:
            sys.exit("block differs from manifest")
    top = max(real)
    tophash, _, toptime, _ = parse(real[top])

    # keys: one real uncompressed key (a valid point), the rest only key-shaped
    Ku = None
    for _, vin, _ in parse(real[100000])[3]:
        for _, _, s, _ in vin:
            for _, d in pushes(s)[0]:
                if d and kkind(d) == "uncompressed": Ku = d
    assert Ku

def K(i): return bytes([2 + i % 2]) + sha(b"lead key %d" % i)
Kc, K2, K3, K4, K5, Km1, Km2, Km3 = (K(i) for i in range(8))
Kh = bytes([6 + (Ku[-1] & 1)]) + Ku[1:]
Kcomp = bytes([2 + (Ku[-1] & 1)]) + Ku[1:33]
W = push(K(20)) + b"\xac\x63\x51\x67\x52\x68"                      # a non-standard witness script
R3 = b"\x52" + push(Km1) + push(Km2) + push(Km3) + b"\x53\xae"      # 2-of-3
R2 = b"\x51" + push(K(30)) + b"\x51\xae"                            # never shown
NS = b"\x63" + push(Ku) + b"\xac\x67\x51\x68"                       # non-multisig script holding the real key
pkh = lambda d: b"\x76\xa9\x14" + d + b"\x88\xac"
p2sh = lambda d: b"\xa9\x14" + d + b"\x87"
wpkh = lambda d: b"\x00\x14" + d
wsh = lambda d: b"\x00\x20" + d
SIG = b"\x30" + bytes(70)
outs = [  # (label, script, expected exposed?, kind, route)
 ("wpkh of Kc", wpkh(h160(Kc)), "compressed", AWAY),
 ("sh-wpkh of Kc", p2sh(h160(wpkh(h160(Kc)))), "wrapped-p2wpkh", AWAY),
 ("pkh of Kc", pkh(h160(Kc)), "compressed", OWN),
 ("pkh of compressed(Ku)", pkh(h160(Kcomp)), "compressed", AWAY),
 ("wsh of W", wsh(sha(W)), "other", OWN),
 ("sh-wsh of W", p2sh(h160(wsh(sha(W)))), "wrapped-p2wsh", AWAY),
 ("pkh of hybrid(Ku)", pkh(h160(Kh)), "hybrid", AWAY),
 ("wpkh of K2", wpkh(h160(K2)), "compressed", AWAY),
 ("pkh of K3", pkh(h160(K3)), None, None),
 ("sh of R3", p2sh(h160(R3)), "multisig-2-of-3-all-compressed", OWN),
 ("wpkh of Km2", wpkh(h160(Km2)), "compressed", AWAY),
 ("wsh of R2", wsh(sha(R2)), None, None),
 ("wpkh of K4", wpkh(h160(K4)), "compressed", OWN),
 ("pkh of K4", pkh(h160(K4)), "compressed", AWAY),
 ("sh-wpkh of K5", p2sh(h160(wpkh(h160(K5)))), "wrapped-p2wpkh", OWN),
 ("wpkh of K5", wpkh(h160(K5)), "compressed", AWAY),
 ("pkh of Ku", pkh(h160(Ku)), "uncompressed", OWN),      # block 100000 really spends this key's address
 ("sh of NS", p2sh(h160(NS)), "other", OWN),
]
coinbase = lambda n: tx([(bytes(32), 0xffffffff, push(b"lead %d" % n), [])], [(5000000000, b"\x6a")])
T1 = tx([(sha(b"x"), 0, push(SIG) + (push(Ku) if constructed else b""), [])], [(1000 * (i + 1) + 7, s) for i, (_, s, *_e) in enumerate(outs)])
s1h, s1 = block(tophash, toptime + 600, [coinbase(1), T1])
o = lambda i: (T1[0], i)
T2 = tx([
 (*o(2), push(SIG) + push(Kc), []),                       # p2pkh shape: own for pkh(Kc)
 (*o(4), b"", [SIG, W, b"\x50annex"]),                    # p2wsh with an annex: own for wsh(W)
 (sha(b"a"), 1, push(K2) + push(SIG) + push(b"\x51"), []), # a key that is not the final push
 (*o(9), b"\x00" + push(SIG) + push(SIG) + push(R3), []),  # p2sh multisig: own for sh(R3), keys elsewhere
 (*o(12), b"", [SIG, K4]),                                 # p2wpkh shape: own for wpkh(K4)
 (*o(14), push(wpkh(h160(K5))), [SIG, K5]),                # wrapped p2wpkh: own for the p2sh, elsewhere for wpkh(K5)
 (*o(17), push(SIG) + push(NS), []),                       # p2sh of a non-multisig script holding the real key
], [(4242, b"\x6a")])
s2h, s2 = block(s1h, toptime + 1200, [coinbase(2), T2])
chain = dict(real); chain[top + 1] = s1; chain[top + 2] = s2

# ---------- brute force over all eleven blocks
paid, shown = {}, {}     # (class,digest) -> first height ; -> [first (height, kind), own, away]
times, created, hashes = {}, [], {}
for h in sorted(chain):
    bh, _, t, txs = parse(chain[h]); times[h] = t; hashes[h] = bh
    for ti, (txid, vin, vout) in enumerate(txs):
        for i, (v, s) in enumerate(vout):
            c, d = classify(s)
            created.append((txid, i, h, ti == 0, v, s))
            if c in ("p2pkh", "p2sh", "p2wpkh", "p2wsh"):
                paid.setdefault((c, d), h)
            elif c == "p2pk" or c == "multisig":
                found = set()
                for k in ([d] if c == "p2pk" else multisig(s)[2]): shown_by_key(k, found)
                for cc, dd, kk, _ in found:
                    e = shown.setdefault((cc, dd), [(h, kk), False, False]); e[2] = True
        if ti == 0: continue
        for _, _, s, w in vin:
            for cc, dd, kk, own in input_publications(s, w):
                e = shown.setdefault((cc, dd), [(h, kk), False, False])
                e[1] |= own; e[2] |= not own
year = lambda h: datetime.datetime.fromtimestamp(times[h], datetime.timezone.utc).year

# snapshot coins: every output of the two small real blocks and of the crafted T1, plus a spread of real outputs
spent = {(p, i) for h in chain for _, vin, _ in parse(chain[h])[3] for p, i, *_ in vin}
coins = [c for c in created if c[2] in (170, 100000)] + [c for c in created if c[0] == T1[0]]
pool = [c for c in created if c[2] not in (170, 100000, top + 1, top + 2) and classify(c[5])[0] != "nonstandard"]
exposed_pool = [c for c in pool if classify(c[5]) in shown]
coins += exposed_pool[:400] + pool[::37][:1500]
coins = list({(c[0], c[1]): c for c in coins}.values())
exp = {n: {} for n in ("by-type", "hashed-all", "exposed-hashed", "p2pk")}
def add(t, key, sats):
    e = exp[t].setdefault(tuple(str(x) for x in key), [0, 0]); e[0] += 1; e[1] += sats
tool_class = {"nonstandard": "nonstandard"}
for txid, i, h, cb, v, s in coins:
    c, d = classify(s)
    if c == "nonstandard" and 4 <= len(s) <= 42 and 0x51 <= s[0] <= 0x60 and s[1] == len(s) - 2:
        c = "p2a" if s == b"\x51\x02\x4e\x73" else "witness_unknown"
    add("by-type", (c,), v)
    if c in ("p2pkh", "p2sh", "p2wpkh", "p2wsh"):
        e = shown.get((c, d))
        add("hashed-all", (c, "yes" if e else "no", year(h)), v)
        if e:
            add("exposed-hashed", (c, year(paid[(c, d)]), e[0][1], OWN if e[1] else AWAY, year(h)), v)
    elif c == "p2pk":
        add("p2pk", (year(h), "yes" if cb else "no", kkind(d)), v)

# the crafted cases must come out as designed (a check of this file's own expectations)
for i, (label, s, kind, route) in enumerate(outs):
    e = shown.get(classify(s))
    got = (None, None) if not e else (e[0][1], OWN if e[1] else AWAY)
    assert got == (kind, route), (label, got, (kind, route))

# ---------- run the tool
if WORK.exists(): sys.exit("Choose an unused work directory")
(WORK / "blocks").mkdir(parents=True)
order = sorted(chain, key=lambda h: sha(b"%d" % h))                 # shuffled, three files
for n in range(3):
    with open(WORK / "blocks" / f"blk{n:05d}.dat", "wb") as f:
        for h in order[n::3]:
            f.write(MAGIC + struct.pack("<I", len(chain[h])) + chain[h])
(WORK / "heights.csv").write_text("height,hash,time\n" + "".join(f"{h},{hashes[h][::-1].hex()},{times[h]}\n" for h in sorted(chain)))
write_snapshot(WORK / "utxo.dat", s2h, coins)
def run(*a):
    r = subprocess.run([sys.executable, "-I", "-B", str(TOOL), *a], capture_output=True, text=True)
    if r.returncode: print(r.stderr[-1500:]); sys.exit(f"tool step failed: {a[0]} exit {r.returncode}")
extra = sys.argv[4:]
run("snapshot", "--snapshot", str(WORK / "utxo.dat"), "--work", str(WORK / "w"), *extra)
run("scan", "--blocks", str(WORK / "blocks"), "--heights", str(WORK / "heights.csv"), "--workers", "2", "--work", str(WORK / "w"))
run("tables", "--out", str(WORK / "tables"), "--work", str(WORK / "w"))

bad = 0
for name, want in exp.items():
    rows = list(csv.reader(open(WORK / "tables" / f"{name}.csv")))
    got = {tuple(r[:-2]): [int(r[-2]), int(r[-1])] for r in rows[1:] if int(r[-2]) or int(r[-1])}
    keys = sorted(set(got) | set(want))
    diff = [(k, want.get(k), got.get(k)) for k in keys if want.get(k) != got.get(k)]
    print(f"{name:16} cells expected {len(want):4}  tool {len(got):4}  differing {len(diff)}")
    for d in diff[:12]: print("   ", d)
    bad += len(diff)
n_exposed = sum(v[0] for v in exp["exposed-hashed"].values())
print(f"snapshot coins {len(coins)}; exposed hashed coins expected {n_exposed}; crafted cases {len(outs)}")
if constructed: scratch.cleanup()
print("INDEPENDENT CHECK", "PASS" if not bad else "FAIL")
sys.exit(1 if bad else 0)
