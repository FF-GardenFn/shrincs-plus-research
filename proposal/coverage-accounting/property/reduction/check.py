"""Recompute the record, compare both pages and optionally match the paper texts."""
import argparse
from collections import Counter
from decimal import Decimal as D, localcontext
from difflib import unified_diff
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled. Run without -O.")
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent


import finite
import intervals
from statements import SOURCES, page_statements

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from page_markup import page_text


N, H, B, GROUP, K, A = 2**40, 45, 9, 20, 10, 13
LEADERS = (N + GROUP - 1) // GROUP
MEAN = LEADERS + (N - LEADERS) * 2**B
ROUND = N * 2**B
PRECISIONS = (220, 280)
CUTOFF, TAIL_EXP = 180, 110
WORKLOADS = (("grouped", N), ("independent", MEAN), ("independent", ROUND))


def curve(t, k, r):
    return (1 - F(t - 1, t)**r)**k


def pgf(z, m, p, s, c):
    """The independent case uses c=1, s=1. Also accepts exact fractions."""
    groups, last = divmod(m, c)
    def block(size):
        return 1 - s + s * (1 + p * (z - 1) / s)**size
    return block(c)**groups * block(last)


def expansion(m, p, s, c, k, miss):
    return sum((-1)**j * comb(k, j) * pgf(miss**j, m, p, s, c)
               for j in range(k + 1))


def trial_checks():
    """All passing subsets on four keys, with zero and full support included."""
    keys, cap = range(4), 3
    runs = len(keys)**cap
    for mask in range(1 << len(keys)):
        good = {u for u in keys if (mask >> u) & 1}
        rho = F(len(good), len(keys))
        cost = fail = 0
        first = Counter()
        for draws in product(keys, repeat=cap):
            for d, u in enumerate(draws, 1):
                cost += 1
                if u in good:
                    first[d, u] += 1
                    break
            else:
                fail += 1
        assert F(fail, runs) == (1 - rho)**cap
        assert F(cost, runs) == sum((1 - rho)**d for d in range(cap))
        for d, u in product(range(1, cap+1), good):
            assert F(first[d, u], runs) == (1-rho)**(d-1) / len(keys)
        if rho:  # Restart on exhaustion to recover the uncapped mean.
            assert F(cost, runs-fail) == 1/rho
    return f"follower: {1 << len(keys)} passing subsets, {runs} tapes each at cap {cap}"


def selector_checks():
    """Compare a slot-indexed random table with one sequential key per trial.

    Each toy digest has two address bits and one leaf bit. The second request
    repeats the first message. The last depends on the returned keys. A second
    schedule starts a new group on that last request.
    """
    def digest(u, x):
        return divmod(u ^ x, 2)

    def message(i, pairs):
        return 0 if i < 2 else (pairs[0][0] ^ pairs[1][0]) & 1

    def table_run(tape, leaders):
        pairs, labels, trials = [], set(), []
        offset = 0
        for i in range(3):
            x = message(i, pairs)
            width = 1 if i in leaders else 2
            for d, u in enumerate(tape[offset:offset + width], 1):
                labels.add((i, d, x))
                trials.append((u, x))
                address, _ = digest(u, x)
                if i in leaders:
                    prefix = address >> 1
                if address >> 1 == prefix:
                    pairs.append((u, x))
                    break
            else:
                assert len(labels) == len(trials)
                return tuple(pairs), len(trials), False
            offset += width  # Unused RF coordinates stay private.
        assert len(labels) == len(trials)
        selected = {digest(*pair) for pair in pairs}
        larger = {digest(*pair) for pair in trials}
        assert selected <= larger
        for u in range(8):
            if digest(u, 2) in selected:
                assert (u, 2) not in trials and digest(u, 2) in larger
        return tuple(pairs), len(trials), True

    def oracle_run(tape, leaders):
        stream, pairs, used = iter(tape), [], 0
        while len(pairs) < 3:
            i = len(pairs)
            x = message(i, pairs)
            lead = max(j for j in leaders if j <= i)
            for _ in range(1 if i == lead else 2):
                u = next(stream)
                used += 1
                if i == lead or digest(u, x)[0] // 2 == digest(*pairs[lead])[0] // 2:
                    pairs.append((u, x))
                    break
            else:
                return tuple(pairs), used, False
        return tuple(pairs), used, True

    lines = []
    for leaders in ((0,), (0, 2)):
        followers = 3-len(leaders)
        q = len(leaders) + 2*followers
        tapes = 8**q
        actual, simulated = Counter(), Counter()
        for tape in product(range(8), repeat=q):
            actual[table_run(tape, leaders)] += 1
            simulated[oracle_run(tape, leaders)] += 1
        assert actual == simulated
        # A total cap can only remove completed histories. Check a fixed
        # covered output event, and allow arbitrary wins after exhaustion.
        for budget in range(1, q+2):
            def win(item):
                pairs, _, done = item
                return done and digest(0, 2) in {digest(*pair) for pair in pairs}

            def observe(law):
                success = stop = 0
                for item, mass in law.items():
                    _, cost, done = item
                    if cost > budget or not done:
                        stop += mass
                    elif win(item):
                        success += mass
                return F(success), F(stop)

            # A small keyed family for the distinguishing identity. No
            # assumption about the quality of this family enters the test.
            real = Counter(table_run(tuple((key+d) % 8 for d in range(q)), leaders)
                           for key in range(8))
            real_win, real_hit = (v/8 for v in observe(real))
            rf_win, rf_hit = (v/tapes for v in observe(actual))
            sel_win = F(sum(n for item, n in simulated.items() if win(item)), tapes)
            assert rf_win <= sel_win
            assert real_win <= abs(real_win-rf_win) + sel_win
            changed = abs((real_win+real_hit) - (rf_win+rf_hit))
            assert real_win + real_hit <= changed + sel_win + rf_hit
        assert max(cost for _, cost, _ in actual) == q
        assert any(done and pairs[0] == pairs[1] for pairs, _, done in actual)
        assert any(done and pairs[0] != pairs[1] for pairs, _, done in actual)
        failed = sum(count for (_, _, done), count in actual.items() if not done)
        fail = F(1, 2)**2
        assert F(failed, tapes) == 1 - (1-fail)**followers <= followers*fail
        expected = sum((1-fail)**sum(j not in leaders for j in range(i))
                       * (1 if i in leaders else F(3, 2)) for i in range(3))
        assert sum(count*cost for (_, cost, _), count in actual.items()) == tapes*expected
        assert len(leaders) + followers*F(3, 2)/(1-fail) == len(leaders)+followers*2
        lines.append(f"leaders {leaders}, cap 2: {tapes} tapes, {failed} failures, "
                     f"mean calls {expected}, maximum {q}")
    return lines


def singleton_checks():
    """Every sequence of three requests on two messages, four possible keys."""
    for xs in product(range(2), repeat=3):
        law = Counter(tuple(table[x] for x in xs) for table in product(range(4), repeat=2))
        cached = Counter()
        for draws in product(range(4), repeat=3):
            stream, cache, replies = iter(draws), {}, []
            for x in xs:
                if x not in cache:
                    cache[x] = next(stream)
                replies.append(cache[x])
            assert set(cache) == set(xs)
            cached[tuple(replies)] += 1
        assert cached == Counter({ys: count*4 for ys, count in law.items()})
    return "singleton: all 8 request strings, 16 random functions and 64 fresh tapes each"


def case_checks():
    """Two instances of two binary trees of height one. Each string is one bit.

    Include every secret array, seed, prior digest, target digest and formatted
    signature. The two messages are distinct. The compressor intentionally
    admits collisions so that all four cases have witnesses.
    """
    bit = (0, 1)
    requests = [(i, (4*i + x, 4*i + 2 + y)) for i, x, y in product(bit, repeat=3)]
    signatures = list(product(bit, repeat=4))
    counts = Counter()
    for seed in bit:
        def leaf(z, x):
            return (x & seed) ^ (z & 1)

        def tree(index, pair):
            return pair[0] ^ pair[1] ^ seed ^ (index & 1)

        def compress(i, roots):
            return (roots[0] & roots[1]) ^ i ^ seed

        for secrets in product(bit, repeat=8):
            leaves = [leaf(z, x) for z, x in enumerate(secrets)]
            inputs = [tuple(leaves[j:j+2]) for j in range(0, len(leaves), 2)]
            roots = [tree(j, pair) for j, pair in enumerate(inputs)]
            vectors = [tuple(roots[2*i:2*i+2]) for i in bit]
            public = [compress(i, v) for i, v in enumerate(vectors)]
            assert (len(leaves), len(inputs), len(vectors)) == (2*2*2, 2*2*(2-1), 2)
            for i, zs in requests:
                honest = (secrets[zs[0]], leaves[zs[0]^1], secrets[zs[1]], leaves[zs[1]^1])
                for sig in signatures:
                    images, pairs, result = [], [], []
                    for j, z in enumerate(zs):
                        images.append(leaf(z, sig[2*j]))
                        pair = (images[j], sig[2*j+1])
                        pairs.append(pair[::-1] if z & 1 else pair)
                        result.append(tree(z//2, pairs[j]))
                    candidate = tuple(result)
                    accepted = compress(i, candidate) == public[i]
                    if sig == honest:
                        assert accepted and candidate == vectors[i]
                    for _, opened in requests:
                        if not accepted:
                            counts["changed key"] += 1
                            continue
                        if set(zs) <= set(opened):
                            counts["covered"] += 1
                            continue
                        j = next(j for j in bit if zs[j] not in opened)
                        z = zs[j]
                        if images[j] == leaves[z]:
                            assert z not in opened and leaf(z, sig[2*j]) == leaves[z]
                            counts["leaf"] += 1
                        elif candidate[j] == vectors[i][j]:
                            pos = z//2
                            assert pairs[j] != inputs[pos]
                            assert tree(pos, pairs[j]) == tree(pos, inputs[pos])
                            counts["tree"] += 1
                        else:
                            assert candidate != vectors[i]
                            assert compress(i, candidate) == compress(i, vectors[i])
                            counts["compression"] += 1
    assert len(counts) == 5 and sum(counts.values()) == 2 * 2**8 * 8**2 * 16
    return "forest: " + ", ".join(f"{key} {counts[key]}" for key in sorted(counts))


def coverage_checks():
    """Enumerate addressed disclosures and targets, then compare both formulas."""
    words = list(product(range(4), range(2), range(2)))
    p, s = F(1, 4), F(1, 2)
    lines = []
    for grouped in (False, True):
        visits, wins = Counter(), Counter()
        for history in product(words, repeat=3):
            if grouped and history[0][0]//2 != history[1][0]//2:
                continue
            for address, x, y in words:
                local = [(u, v) for i, u, v in history if i == address]
                r = len(local)
                visits[r] += 1
                wins[r] += int(any(u == x for u, _ in local) and any(v == y for _, v in local))
        total = sum(visits.values())
        law = [F(visits[r], total) for r in range(4)]
        assert all(F(wins[r], visits[r]) == curve(2, 2, r) for r in range(4))
        # Compare the full missing-tree calculation on nontrivial suffixes.
        mat = intervals.law(2, 1, 2, int(grouped), 2, 3)
        assert F(mat[2][0], intervals.UNIT) == F(sum(wins.values()), total)
        args = (3, p, s, 2) if grouped else (3, p, F(1), 1)
        for z in (F(0), F(1, 2), F(1), F(11)):
            assert sum(prob*z**r for r, prob in enumerate(law)) == pgf(z, *args)
        result = F(sum(wins.values()), total)
        assert result == sum(law[r]*curve(2, 2, r) for r in range(4))
        assert result == expansion(*args, 2, F(1, 2))
        for cutoff in range(4):
            assert sum(law[cutoff:]) <= pgf(F(11), *args) / 11**cutoff
        lines.append(f"coverage grouped={grouped}: {sum(wins.values())}/{total} = {result}")
    return lines


def reference():
    """Integer enclosures determine rounding. Independent decimal sums cross-check."""
    groups, last = divmod(N, GROUP)
    assert LEADERS == groups + (last != 0)
    assert N + (N-LEADERS)*(2**B-1) == MEAN
    assert ROUND == 2**(N.bit_length()-1+B) and MEAN < ROUND
    # A separate rational tail check for the coefficient-sum method.
    p, alpha = F(1, 2**H), F(1, 2**B)
    exponent = 10*ROUND*p
    assert exponent == 160
    base = 1 + 10*p/alpha
    assert alpha*(groups*(base**GROUP-1) + base**last-1) < 1
    assert 3**int(exponent)*10**TAIL_EXP < 11**CUTOFF
    records = [
        f"N={N}, h={H}, b={B}, group={GROUP}, last={last}, k={K}, a={A}",
        f"leaders={LEADERS}, uncapped ideal mean={MEAN}, round budget={ROUND}",
        f"CHECKED  coefficient tail from r={CUTOFF}: < 3^{exponent}/11^{CUTOFF} < 1e-{TAIL_EXP}",
        f"integer grid=2^-{intervals.PLACES}, log fraction bits={intervals.LOG_DIGITS}",
    ]
    results = []
    for label, m in WORKLOADS:
        b, c = (B, GROUP) if label == "grouped" else (0, 1)
        prob, bits = intervals.certify(K, A, H, b, c, m)
        width = prob[1]-prob[0]
        assert 0 <= width < F(1, 10**intervals.WIDTH_EXP)
        assert bits[1]-bits[0] == F(1, 2**intervals.LOG_DIGITS)
        # Both endpoints must give the same rounded values. Use a common
        # exponent throughout the probability interval.
        digits = [intervals.scientific(x, 12) for x in prob]
        places = [intervals.fixed(x, 8) for x in bits]
        assert digits[0] == digits[1] and places[0] == places[1]
        results.append((digits[0], places[0]))
        records.append(f"CHECKED  {label} {m}: {digits[0]}  {places[0]} bits")
        records.append(f"  probability width < 1e-{intervals.WIDTH_EXP}, "
                       f"log width = 2^-{intervals.LOG_DIGITS}")
        for prec in PRECISIONS:
            with localcontext() as ctx:
                ctx.prec = prec
                full = expansion(m, D(2)**-H, D(2)**-b, c, K, 1-D(2)**-A)
                value = -full.ln() / D(2).ln()
                assert prob[0] <= F(full) <= prob[1]
                assert bits[0] <= F(value) <= bits[1]
                assert (f"{full:.12e}", f"{value:.8f}") == results[-1]
                records.append(f"  decimal sum at {prec} digits: {full:.18e}  {value:.14f} bits")
    return records, results


def computed_lines(results):
    """All calculated sentences and rows. The fixed lines are in statements.py."""
    n_exp = N.bit_length()-1
    labels = [
        rf"Selected, $\sigma_g(2^{{{n_exp}}})$",
        rf"Every trial, $\sigma_i({MEAN})$",
        rf"Every trial, $\sigma_i(2^{{{n_exp+B}}})$",
    ]
    rows = [f"| {label} | {prob} | {bits} |"
            for label, (prob, bits) in zip(labels, results)]
    assert len(rows) == len(WORKLOADS)
    settings = (
        r"**CHECKED** The [reference routing](../../README.md#notation-and-the-reference-routing) "
        rf"uses $N=2^{{{n_exp}}}$, $h={H}$ and $b={B}$. The "
        r"[forest](../../../shared-certificate/second-difference/#draft-fors-parameters) "
        rf"has $k={K}$ and $a={A}$. Groups of {GROUP} end with a group of {N % GROUP}. "
        rf"There are {LEADERS} leaders. The uncapped ideal mean is $J+(N-J)2^b={MEAN}$ trials. "
        rf"Charging every slot at the follower mean gives $2^bN=2^{{{n_exp+B}}}$ trials."
    )
    method = (
        rf"**CHECKED** With grid spacing $2^{{-{intervals.PLACES}}}$ the three probability intervals "
        rf"have width below $10^{{-{intervals.WIDTH_EXP}}}$. All {intervals.LOG_DIGITS} binary digit "
        r"decisions agree across the endpoints in each row. Both ends round to the displayed "
        rf"probabilities and logarithms. The finite generating-function sum at {PRECISIONS[0]} "
        rf"and {PRECISIONS[1]} decimal digits gives values inside these bounds."
    )
    tail = (
        rf"**CHECKED** If the coefficient sum is stopped before $r={CUTOFF}$, its omitted mass "
        rf"is at most $G(11)/11^{{{CUTOFF}}}$, since $11^{{R-{CUTOFF}}}$ is at least one "
        rf"when $R\ge{CUTOFF}$ and $0\le C(r)\le1$. For the independent rows $10mp\le{10*ROUND//2**H}$. "
        r"For the grouped row $\sum_\eta\alpha[(1+10p/\alpha)^{c_\eta}-1]<1$ by rational arithmetic. "
        r"Applying $1+y\le\exp(y)$ to each factor gives the common truncation bound "
        rf"$3^{{{10*ROUND//2**H}}}/11^{{{CUTOFF}}}<10^{{-{TAIL_EXP}}}$."
    )
    return page_statements(settings, rows, method, tail)


MARKER = re.compile(r"^=== PDF page (\d+) of (\d+) \(ePrint (\d+-\d+)\) ===$", re.M)
FENCE = "\x60" * 3
BLOCK = re.compile(r"^\*\*CITED\*\* \[([^\n]+), PDF p\. (\d+)\]\(([^)\n]+)\)\n\n"
                   + FENCE + r"text\nePrint (\d+-\d+), PDF page (\d+)\n(.*?)\n^"
                   + FENCE + r"$", re.M | re.S)
PAPERS = ("2022-346", "2024-910")


def normalize(s):
    return " ".join(s.split())


def read_pages(directory, pid):
    raw = (directory / (pid + ".txt")).read_text(encoding="utf-8")
    marks = list(MARKER.finditer(raw))
    if not marks:
        raise ValueError(f"{pid} has no page markers")
    pages = {}
    for i, marker in enumerate(marks):
        if marker.groups() != (str(i+1), str(len(marks)), pid):
            raise ValueError(f"{pid} inconsistent page marker {marker.group()}")
        stop = marks[i+1].start() if i+1 < len(marks) else len(raw)
        pages[i+1] = normalize(raw[marker.end():stop])
    return pages


def quotes(files, directory):
    papers = {} if directory is None else {pid: read_pages(directory, pid) for pid in PAPERS}
    record, seen = [], []
    for name, page in files.items():
        matches = list(BLOCK.finditer(page))
        if page.count(FENCE) != 2 * len(matches):
            raise ValueError(f"{name} has an unrecognized quote or heading")
        for match in matches:
            caption, number, url, pid, n, body = match.groups()
            where = f"{pid}, PDF page {n}"
            seen.append((name, pid, int(n), caption))
            if n != number or url != f"https://eprint.iacr.org/{pid.replace('-', '/')}.pdf#page={n}":
                raise ValueError(f"{name} wrong page link above {where}")
            excerpt = normalize(body)
            if not excerpt or (papers and excerpt not in papers.get(pid, {}).get(int(n), "")):
                raise ValueError(f"{name} quotation does not match {where}\n{excerpt}")
            digest = sha256(excerpt.encode("utf-8")).hexdigest()
            record.append(f"{where} | {caption} | {digest}")
    if seen != SOURCES:
        raise ValueError("Quotation inventory differs\n" + difference(SOURCES, seen))
    return record


def difference(old, new):
    return "\n".join(unified_diff(list(map(str, old)), list(map(str, new)),
                                  fromfile="expected", tofile="found", lineterm=""))


def check_pages(files, results):
    expected = computed_lines(results)
    errors = []
    for name, text in files.items():
        # Captions, page numbers, links and quoted texts have their own check.
        prose = BLOCK.sub("", text)
        seen = [line for line in prose.splitlines() if line.strip()]
        if seen != expected[name]:
            errors.append(f"{name} differs from the statement list\n"
                          + difference(expected[name], seen))

        titles = set(re.findall(r"^## (.*)$", text, re.M))
        anchors = {title.lower().replace(".", "").replace(" ", "-") for title in titles}
        for doc in files.values():
            for tag in re.findall(r"\(" + re.escape(name) + r"#([^)]+)\)", doc):
                if tag not in anchors:
                    errors.append(f"{name} missing anchor: {tag}")
        for tag in re.findall(r"\]\(#([^)]+)\)", text):
            if tag not in anchors:
                errors.append(f"{name} missing anchor: {tag}")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="compare selfcheck.out and both pages")
    parser.add_argument("--papers", type=Path, metavar="DIR", help="check page-marked paper texts too")
    args = parser.parse_args()
    files = {name: page_text((HERE / name).read_text(encoding="utf-8")) for name in ("README.md", "PROOFS.md")}
    catalogue = quotes(files, args.papers)
    small = [
        trial_checks(), *selector_checks(), singleton_checks(), case_checks(),
        *coverage_checks(), finite.examples(), finite.followers(), finite.loops(),
        finite.singleton(), finite.registrations(), finite.depth_two(),
        finite.hybrids(), finite.visits(),
    ]
    numbers, results = reference()
    lines = ["== CHECKED  small exhaustive experiments ==", *small,
             "== Reference routing ==", *numbers,
             "== Source passages, whitespace folded, SHA-256 ==", *catalogue]
    record = "\n".join(lines) + "\n"
    if not args.verify:
        print(record, end="")
        return 0
    errors = check_pages(files, results)
    saved = (HERE / "selfcheck.out").read_text(encoding="utf-8")
    if saved != record:
        errors.append("selfcheck.out differs from run\n" +
                      difference(saved.splitlines(keepends=True), record.splitlines(keepends=True)))
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print("OK. The record and the page match the run.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, AssertionError) as error:
        if isinstance(error, AssertionError):
            import traceback
            traceback.print_exc()
        else:
            print(str(error), file=sys.stderr)
        sys.exit(1)
