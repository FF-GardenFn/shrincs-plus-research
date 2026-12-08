"""Carry1: unit tests of the decoder group (fragments.py, leader constants) in the interpreter, on the free-standing
test image `images/group.code` (run build.py first). Nothing here links the group into sign or verify.

    python3 -B test_group.py [--work DIR] [--n N] [--seed S]

The image's driver runs a list of 64-byte commands (build.py, `test_driver`). Four runs of c1run (bare mode,
HT_PARAMS loaded at 0x2c00 from `fragments.ht_params_blob`):
  A. everything: both DP builds, then per layer l = 0..3: N random 136-bit answers through check + unrank
     (bytes 17..31 random, ignored), N/4 answers in the rejected slab [K*T*N, 2^136), the boundary cases x = 0,
     1, N - 1, N, K*T*N - 1, K*T*N, K*T*N + 1, 2^136 - 1 and answers at the quotient-estimate edges; direct
     unranks of ranks 0, 1, N - 2, N - 1, the first, middle and last rank of selected sA blocks and of each of the
     three cases inside them, and N random ranks; then 200 divisions and N direct half-unranks of each kind per
     shape. Every result is compared with wots_rank.py; the DP and half-prefix regions are dumped and compared
     dword for dword (the computed cells, zero everywhere else in [0x40000, 0x60000)); every routine call is
     measured (`--measure`: cycles, steps, and the registers outside the routine's clobber set that changed).
  B. builds + checks only, logging the bytes written from check_hwots_carry's code: none.
  C. builds only, logging the bytes written from wots_build_dp: inside the two groups' regions and [sp-48, sp).
  D. builds + unranks, halves and divisions, logging the bytes written from divmod128_64 .. wots_unrank: inside
     DIGITS [0x1300, 0x1318) and [sp-96, sp).
  E, F. the direct half-unranks alone, each call against the donor's bound (3 + 17k + 7u; 43 + 23(H-1) + 7(u-b)).
  S. --stress more random full unranks per layer (default 2,000), checked and measured, for the cycle maxima.
Last line: ALL GROUP TESTS PASSED.
"""
from pathlib import Path
import argparse, json, random, statistics, subprocess, time
import fragments as F, wots_rank as R, build as B

HERE = Path(__file__).resolve().parent
IMG = HERE / "images"
WORK_DEFAULT = Path("./work/carry1-asm")
P = F.LEADER
M64 = (1 << 64) - 1
DONOR_BOUNDS = dict(check_ok=62, check_fail=48, build_g0=35255, build_g1=28011, divmod=645,
                    unrank_g0=5200, unrank_g1=4400)
SP0 = 1 << 24          # bare mode with no data: sp = 2^24


def le(v, n=8):
    return (v & ((1 << (8 * n)) - 1)).to_bytes(n, "little")


def cmd(op, *vals):
    b = le(op) + b"".join(le(v) for v in vals)
    assert len(b) <= 64
    return b + bytes(64 - len(b))


def answer_bytes(rng, x):
    return le(x, 17) + bytes(rng.randrange(256) for _ in range(15))


def check_path(l, x):
    """The branch check_hwots_carry takes on x (mirror of the code): acc_direct, acc_sub1, rej_early, rej_late."""
    f = F.rank_fields(l)
    qp = (x >> 72) // f["D"]
    if qp > f["KT"]:
        return "rej_early"
    if qp * f["N"] > x:
        return "acc_sub1"
    return "rej_late" if qp >= f["KT"] else "acc_direct"


def unrank_case(l, r):
    w, b, H, V = R.shape(l)
    v = R.unrank(l, r)
    if v[:H].count(b):
        return "c1"
    return "c0_half1" if v[H:].count(b) else "c0_half0"


def make_commands(n, seed):
    rng = random.Random(seed)
    cmds, exp = [], []           # exp: (kind, details) per command, in order

    def add(c, e):
        cmds.append(c)
        exp.append(e)

    add(cmd(B.OP["build"], 0), ("build", 0))
    add(cmd(B.OP["build"], 1), ("build", 1))
    for l in range(4):
        f = F.rank_fields(l)
        N, KT, D = f["N"], f["KT"], f["D"]
        lim = KT * N
        xs = [rng.randrange(1 << 136) for _ in range(n)]
        xs += [0, 1, N - 1, N, lim - 1, lim, lim + 1, (1 << 136) - 1]
        # quotient-estimate edges: x around q N for q at both ends and around D-multiples of 2^72
        for q in (0, 1, R.htT(l) - 1, R.htT(l), KT - 2, KT - 1, KT):
            for rem in (0, 1, N - 2, N - 1, rng.randrange(N)):
                x = q * N + rem
                if x < (1 << 136):
                    xs.append(x)
        for qp in (KT - 1, KT, KT + 1):
            base = (qp * D) << 72
            for d in (-1, 0, 1, (1 << 72) - 1):
                x = base + d
                if 0 <= x < (1 << 136):
                    xs.append(x)
        for x in xs:
            ans = answer_bytes(rng, x)
            add(cmd(B.OP["decode"], l, *[int.from_bytes(ans[i:i + 8], "little") for i in range(0, 32, 8)]),
                ("decode", l, x, ans))
        for _ in range(max(n // 4, 50)):
            x = rng.randrange(lim, 1 << 136)
            ans = answer_bytes(rng, x)
            add(cmd(B.OP["check"], l, *[int.from_bytes(ans[i:i + 8], "little") for i in range(0, 32, 8)]),
                ("check", l, x, ans))
        # direct unranks
        w, b, H, V = R.shape(l)
        pref = [R.mitmPref(w, b, H, V, k) for k in range(V + 2)]
        ranks = [0, 1, N - 2, N - 1, pref[R.nhalf(V)] - 1, pref[R.nhalf(V)]]
        for sA in sorted({0, 1, 2, b - 1, b, b + 1, V // 2 - 1, V // 2, (V + 1) // 2, V // 2 + 1, V - b, V - 1, V}
                         | {rng.randrange(V + 1) for _ in range(6)}):
            lo, cnt = pref[sA], pref[sA + 1] - pref[sA]
            if not cnt:
                continue
            sB = V - sA
            sumB = R.dpCnt(w, b, H, 0, sB) + R.dp1H(w, b, H, sB)
            cnt0 = R.dpCnt(w, b, H, 0, sA) * sumB
            dB0 = R.dpCnt(w, b, H, 0, sB)
            pts = {lo, lo + cnt - 1, lo + cnt // 2}
            if cnt0:
                pts |= {lo + cnt0 - 1, lo + dB0 - 1 if dB0 else lo, lo + dB0 if dB0 < sumB else lo, lo + sumB - 1}
            if cnt0 < cnt:
                pts |= {lo + cnt0, lo + cnt0 + 1}
            ranks += [p for p in pts if lo <= p < lo + cnt]
        ranks += [rng.randrange(N) for _ in range(n)]
        for r in ranks:
            add(cmd(B.OP["unrank"], l, r & M64, r >> 64), ("unrank", l, r))
    # divisions: hi < d < 2^63
    for i in range(200):
        d = [1, 2, (1 << 63) - 1, rng.randrange(1, 1 << 63), rng.randrange(1, 1 << 40)][i % 5]
        hi = [0, d - 1, rng.randrange(d)][i % 3]
        lo = [0, M64, rng.randrange(1 << 64)][(i // 3) % 3]
        add(cmd(B.OP["div"], hi, lo, d), ("div", hi, lo, d))
    # direct half-unranks
    for g, S in ((0, P.g0), (1, P.g1)):
        w, b, H, V = S.w, S.b, S.H, S.V
        for _ in range(n):
            k = rng.randrange(H + 1)
            s = rng.randrange(min(V, (w - 1) * k) + 1)
            c = R.dpCnt(w, b, k, 0, s)
            if c:
                r = rng.choice([0, c - 1, rng.randrange(c)])
                add(cmd(B.OP["half0"], k, s, r, S.dp_ptr, S.stride, w), ("half0", g, k, s, r))
            s1 = rng.randrange(b, V + 1)
            c1 = R.dp1H(w, b, H, s1)
            if c1:
                r = rng.choice([0, c1 - 1, rng.randrange(c1)])
                add(cmd(B.OP["half1"], H, s1, r, S.dp_ptr, S.stride, w), ("half1", g, H, s1, r))
    add(cmd(B.OP["halt"]), ("halt",))
    assert B.CMD + 64 * len(cmds) <= B.RES
    return b"".join(cmds), exp


def run(work, img, *opts):
    p = subprocess.run([str(work / "c1run"), "bare", str(img) + ".code", str(img) + ".data", "-", *map(str, opts)],
                       capture_output=True, text=True)
    if p.returncode:
        raise SystemExit(f"c1run failed: {p.stderr}")
    r = json.loads(p.stdout.strip().splitlines()[-1])
    assert r["status"] == "halt" and r["exit"] == 0 and r["open_measures"] == 0, r
    return r


def wlog_ranges(path):
    return [tuple(int(t, 16) for t in line.split()) for line in Path(path).read_text().splitlines() if line.strip()]


def inside(rs, allowed):
    return all(any(a <= lo and hi <= b for a, b in allowed) for lo, hi in rs)


def stats(xs):
    return dict(n=len(xs), max=max(xs), mean=round(statistics.mean(xs), 1), min=min(xs)) if xs else dict(n=0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=str(WORK_DEFAULT))
    ap.add_argument("--n", type=int, default=300)
    ap.add_argument("--seed", type=int, default=20261205)
    ap.add_argument("--stress", type=int, default=2000, help="extra random full unranks per layer (run S)")
    ap.add_argument("--img", help="test this group.{code,data} instead of images/ (planted-defect runs; no staleness check)")
    args = ap.parse_args()
    work = Path(args.work)
    t0 = time.time()
    work.mkdir(parents=True, exist_ok=True)
    subprocess.run(["clang", "-O2", "-Wall", "-o", str(work / "c1run"), str(HERE / "c1run.c")], check=True)
    lay = json.loads((IMG / "layout.json").read_text())["group"]
    lab = {k: int(v, 16) for k, v in lay["labels"].items()}
    A, G = B.group_image(P)
    if args.img is None:
        assert [w for w in A.words] == list(int.from_bytes((IMG / "group.code").read_bytes()[i:i + 4], "little")
                                             for i in range(0, 4 * len(A.words), 4)), "images/group.code is stale: run build.py"
    gl = {r: lab[r] for r in F.ROUTINES}
    gend = lab["wots_unrank"] + 4 * F.sizes(G)["wots_unrank"]
    (work / "htp.bin").write_bytes(F.ht_params_blob(P))
    blob, exp = make_commands(args.n, args.seed)
    (work / "cmd.bin").write_bytes(blob)
    img = Path(args.img) / "group" if args.img else IMG / "group"
    meas = []
    for r in F.ROUTINES:
        meas += ["--measure", hex(gl[r]), hex(F.CLOB[r]), work / f"m_{r}.txt"]
    rA = run(work, img, "--load", hex(F.HTP_DEFAULT), work / "htp.bin", "--load", hex(B.CMD), work / "cmd.bin",
             "--dump", hex(B.RES), 64 * len(exp), work / "res.bin", "--dump", "0x40000", "0x20000", work / "tables.bin",
             *meas)
    res = (work / "res.bin").read_bytes()
    M = {r: [tuple(map(int, line.split())) for line in (work / f"m_{r}.txt").read_text().splitlines()] for r in F.ROUTINES}
    for r in F.ROUTINES:
        viol = [m for m in M[r] if m[2]]
        assert not viol, (r, "registers outside the clobber set changed", viol[:4])

    # ---- tables -------------------------------------------------------------------------------------------
    tab = (work / "tables.bin").read_bytes()
    expect = bytearray(0x20000)
    for S in (P.g0, P.g1):
        for k in range(S.H + 1):
            for s in range(S.qmax):
                a = S.dp_ptr + k * S.stride + 8 * s - 0x40000
                expect[a:a + 8] = le(R.dpCnt(S.w, S.b, k, 0, s))
        for k, p in enumerate(R.pref_half(S.w, S.b, S.H, S.V)):
            a = S.pref_base + 16 * k - 0x40000
            expect[a:a + 16] = le(p, 16)
    bad = [a for a in range(0, 0x20000, 8) if tab[a:a + 8] != expect[a:a + 8]]
    assert not bad, ("table dwords differ", [hex(0x40000 + a) for a in bad[:8]])
    table_bytes = {g: sum(b - a for a, b in S.regions()) for g, S in (("g0", P.g0), ("g1", P.g1))}

    # ---- results --------------------------------------------------------------------------------------------
    calls = {"check": [], "unrank": [], "build": []}   # (layer or g, accepted?) in call order
    paths, cases = {}, {}
    n_cmp = dict(decode=0, check=0, unrank=0, div=0, half0=0, half1=0)
    for i, e in enumerate(exp):
        out = [int.from_bytes(res[64 * i + o:64 * i + o + 8], "little") for o in range(0, 64, 8)]
        kind = e[0]
        if kind == "build":
            calls["build"].append(e[1])
        elif kind in ("decode", "check"):
            _, l, x, ans = e
            f = F.rank_fields(l)
            acc = x < f["KT"] * f["N"]
            assert R.hwots_x136(ans) == x
            pth = check_path(l, x)
            paths[pth] = paths.get(pth, 0) + 1
            assert out[0] == int(acc), (kind, l, x, out[0])
            calls["check"].append((l, acc))
            if acc:
                rk, dg = x % f["N"], (x // f["N"]) % f["T"]
                assert (out[1], out[3], out[2]) == (rk & M64, rk >> 64, dg), (kind, l, x, out[:4])
                if kind == "check":
                    assert out[4] == x // f["N"]
                dec = R.decode_pair(l, ans)
                assert dec is not None and dec[1] == dg
                if kind == "decode":
                    calls["unrank"].append(l)
                    digs = res[64 * i + 40:64 * i + 64]
                    L = R.htL(l)
                    assert list(digs[:L]) == dec[0] and digs[L:] == bytes(24 - L), (l, x)
                    assert out[4] == R.step1_idx(l, dec[0])
            else:
                assert R.decode_pair(l, ans) is None
            n_cmp[kind] += 1
        elif kind == "unrank":
            _, l, r = e
            v = R.unrank(l, r)
            L = R.htL(l)
            digs = res[64 * i + 8:64 * i + 32]
            assert list(digs[:L]) == v and digs[L:] == bytes(24 - L), (l, r, list(digs), v)
            assert R.valid(l, list(digs[:L])) and R.rank(l, list(digs[:L])) == r
            assert out[0] == R.step1_idx(l, v), (l, r, out[0])
            c = unrank_case(l, r)
            cases[(l < 2, c)] = cases.get((l < 2, c), 0) + 1
            calls["unrank"].append(l)
            n_cmp["unrank"] += 1
        elif kind == "div":
            _, hi, lo, d = e
            nn = (hi << 64) | lo
            assert (out[0], out[1]) == (nn // d, nn % d), (hi, lo, d, out[:2])
            n_cmp["div"] += 1
        elif kind == "half0":
            _, g, k, s, r = e
            S = P.g0 if g == 0 else P.g1
            v = R.unrankHalf0(S.w, S.b, k, s, r)
            digs = res[64 * i + 8:64 * i + 32]
            assert list(digs[:k]) == v and digs[k:] == bytes(24 - k), (g, k, s, r)
            assert out[4] == P.digits + k                  # a3 = out + k
            n_cmp["half0"] += 1
        elif kind == "half1":
            _, g, H, s, r = e
            S = P.g0 if g == 0 else P.g1
            v = R.unrankHalf1(S.w, S.b, H, s, r)
            digs = res[64 * i + 8:64 * i + 32]
            assert list(digs[:H]) == v and digs[H:] == bytes(24 - H), (g, H, s, r)
            assert out[0] == r // R.dpCnt(S.w, S.b, H - 1, 0, s - S.b) == v.index(S.b)
            n_cmp["half1"] += 1
    assert len(M["check_hwots_carry"]) == len(calls["check"])
    assert len(M["wots_unrank"]) == len(calls["unrank"])
    assert len(M["wots_build_dp"]) == 2
    for p in ("acc_direct", "acc_sub1", "rej_early", "rej_late"):
        assert paths.get(p, 0) > 0, ("check path not covered", p, paths)
    for g in (True, False):
        for c in ("c0_half0", "c0_half1", "c1"):
            assert cases.get((g, c), 0) > 0, ("unrank case not covered", g, c)

    # ---- cycles ---------------------------------------------------------------------------------------------
    chk_ok = [m[0] for m, (l, a) in zip(M["check_hwots_carry"], calls["check"]) if a]
    chk_fail = [m[0] for m, (l, a) in zip(M["check_hwots_carry"], calls["check"]) if not a]
    unr = {0: [m[0] for m, l in zip(M["wots_unrank"], calls["unrank"]) if l < 2],
           1: [m[0] for m, l in zip(M["wots_unrank"], calls["unrank"]) if l >= 2]}
    cyc = dict(check_ok=stats(chk_ok), check_fail=stats(chk_fail),
               build_g0=M["wots_build_dp"][0][0], build_g1=M["wots_build_dp"][1][0],
               unrank_g0=stats(unr[0]), unrank_g1=stats(unr[1]),
               divmod=stats([m[0] for m in M["divmod128_64"]]),
               half0=stats([m[0] for m in M["unrank_half0"]]), half1=stats([m[0] for m in M["unrank_half1"]]))
    assert cyc["check_ok"]["max"] <= DONOR_BOUNDS["check_ok"] and cyc["check_fail"]["max"] <= DONOR_BOUNDS["check_fail"]
    assert cyc["build_g0"] <= DONOR_BOUNDS["build_g0"] and cyc["build_g1"] <= DONOR_BOUNDS["build_g1"]
    assert cyc["unrank_g0"]["max"] <= DONOR_BOUNDS["unrank_g0"] and cyc["unrank_g1"]["max"] <= DONOR_BOUNDS["unrank_g1"]
    assert cyc["divmod"]["max"] <= DONOR_BOUNDS["divmod"]

    # ---- write sets (runs B, C, D) --------------------------------------------------------------------------
    def sub_blob(kinds):
        parts = [blob[64 * i:64 * i + 64] for i, e in enumerate(exp) if e[0] in kinds]
        return b"".join(parts) + cmd(B.OP["halt"])
    regions = P.g0.regions() + P.g1.regions()
    out_w = {}
    for tag, kinds, lo, hi, allowed in (
            ("B", ("build", "check", "decode"), gl["check_hwots_carry"], gl["wots_build_dp"], []),
            ("C", ("build",), gl["wots_build_dp"], gl["divmod128_64"], regions + [(SP0 - 48, SP0)]),
            ("D", ("build", "unrank", "div", "half0", "half1"), gl["divmod128_64"], gend,
             [(P.digits, P.digits + 0x18), (SP0 - 96, SP0)])):
        if tag == "B":   # checks only: drop the decode commands' unranks by turning them into checks
            parts = [blob[64 * i:64 * i + 64] for i, e in enumerate(exp) if e[0] in kinds]
            parts = [p if p[0] != B.OP["decode"] else bytes([B.OP["check"]]) + p[1:] for p in parts]
            sb = b"".join(parts) + cmd(B.OP["halt"])
        else:
            sb = sub_blob(kinds)
        (work / f"cmd_{tag}.bin").write_bytes(sb)
        run(work, img, "--load", hex(F.HTP_DEFAULT), work / "htp.bin", "--load", hex(B.CMD), work / f"cmd_{tag}.bin",
            "--wlog", hex(lo), hex(hi), work / f"w_{tag}.txt")
        ws = wlog_ranges(work / f"w_{tag}.txt")
        assert inside(ws, allowed), (tag, [(hex(a), hex(b)) for a, b in ws][:8])
        out_w[tag] = [f"[{a:#x}, {b:#x})" for a, b in ws]
    assert out_w["B"] == []

    # ---- runs E, F: direct half-unranks against the donor's per-call bounds -------------------------------------
    half_bound = {}
    for tag, kind, fn in (("E", "half0", "unrank_half0"), ("F", "half1", "unrank_half1")):
        sel = [e for e in exp if e[0] == kind]
        (work / f"cmd_{tag}.bin").write_bytes(sub_blob(("build", kind)))
        run(work, img, "--load", hex(F.HTP_DEFAULT), work / "htp.bin", "--load", hex(B.CMD), work / f"cmd_{tag}.bin",
            "--measure", hex(gl[fn]), hex(F.CLOB[fn]), work / f"m_{tag}.txt")
        ms = [tuple(map(int, line.split())) for line in (work / f"m_{tag}.txt").read_text().splitlines()]
        assert len(ms) == len(sel) and not any(m[2] for m in ms)
        worst = 0.0
        for m, e in zip(ms, sel):
            S = P.g0 if e[1] == 0 else P.g1
            if kind == "half0":                       # 3 + 17 k + 7 u   (donor unrankHalf0_spec)
                bound = 3 + 17 * e[2] + 7 * e[3]
            else:                                     # 43 + 23 (H - 1) + 7 (u - b)   (donor unrankHalf1_spec)
                bound = 43 + 23 * (S.H - 1) + 7 * (e[3] - S.b)
            assert m[0] <= bound, (kind, e, m, bound)
            worst = max(worst, m[0] / bound)
        half_bound[kind] = dict(calls=len(ms), max_ratio_to_bound=round(worst, 4))

    # ---- run S: more random full unranks, for the cycle maxima ------------------------------------------------
    rng = random.Random(args.seed + 1)
    sexp = []
    for l in range(4):
        sexp += [(l, rng.randrange(R.N_HTX(l))) for _ in range(args.stress)]
    if sexp:
        sb = cmd(B.OP["build"], 0) + cmd(B.OP["build"], 1) + b"".join(
            cmd(B.OP["unrank"], l, r & M64, r >> 64) for l, r in sexp) + cmd(B.OP["halt"])
        assert B.CMD + len(sb) <= B.RES
        (work / "cmd_S.bin").write_bytes(sb)
        run(work, img, "--load", hex(F.HTP_DEFAULT), work / "htp.bin", "--load", hex(B.CMD), work / "cmd_S.bin",
            "--dump", hex(B.RES + 128), 64 * len(sexp), work / "res_S.bin",
            "--measure", hex(gl["wots_unrank"]), hex(F.CLOB["wots_unrank"]), work / "m_S.txt")
        rs = (work / "res_S.bin").read_bytes()
        ms = [tuple(map(int, line.split())) for line in (work / "m_S.txt").read_text().splitlines()]
        assert len(ms) == len(sexp) and not any(m[2] for m in ms)
        for i, (l, r) in enumerate(sexp):
            v, L = R.unrank(l, r), R.htL(l)
            assert list(rs[64 * i + 8:64 * i + 8 + L]) == v and int.from_bytes(rs[64 * i:64 * i + 8], "little") == R.step1_idx(l, v)
        for g in (0, 1):
            xs = [m[0] for m, (l, r) in zip(ms, sexp) if (l >= 2) == bool(g)]
            cyc[f"unrank_g{g}_stress"] = stats(xs)
            assert max(xs) <= DONOR_BOUNDS[f"unrank_g{g}"]

    rep = dict(compared=n_cmp, check_paths=paths, half_bounds=half_bound, stress_unranks=len(sexp),
               unrank_cases={("g0" if g else "g1") + ":" + c: n for (g, c), n in sorted(cases.items())},
               cycles=cyc, donor_bounds=DONOR_BOUNDS, table_bytes=table_bytes,
               regions={g: [f"[{a:#x}, {b:#x})" for a, b in S.regions()] for g, S in (("g0", P.g0), ("g1", P.g1))},
               writes=out_w, run_A=dict(cycles=rA["cycles"], steps=rA["steps"]), seconds=round(time.time() - t0, 1))
    print(json.dumps(rep, indent=1))
    umax = {g: max(cyc[f"unrank_g{g}"]["max"], cyc.get(f"unrank_g{g}_stress", {}).get("max", 0)) for g in (0, 1)}
    print(f"check: accepted max {cyc['check_ok']['max']} mean {cyc['check_ok']['mean']} (donor <= 62), rejected max "
          f"{cyc['check_fail']['max']} mean {cyc['check_fail']['mean']} (<= 48); DP build g0 {cyc['build_g0']} (<= 35,255), "
          f"g1 {cyc['build_g1']} (<= 28,011); unrank g0 max {umax[0]} mean {cyc['unrank_g0']['mean']} "
          f"(<= 5,200), g1 max {umax[1]} mean {cyc['unrank_g1']['mean']} (<= 4,400) over "
          f"{cyc['unrank_g0']['n'] + cyc['unrank_g1']['n'] + len(sexp)} unranks; divmod max {cyc['divmod']['max']} "
          f"(<= 645); half-unranks within the donor's per-call bounds; tables {table_bytes} bytes; {rep['seconds']} s")
    print("ALL GROUP TESTS PASSED")


if __name__ == "__main__":
    main()
