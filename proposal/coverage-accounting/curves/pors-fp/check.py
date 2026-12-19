"""Print the comparison record or check it and all page numbers with --verify."""
import sys
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from collections import Counter
from decimal import Decimal as D
from difflib import unified_diff
from fractions import Fraction as F
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import re

from bounds import sets, graph, line
from contributors import LAST, choices, intervals, Contributions
from examples import direct, exercise, small
from pages import claims, endpoints
from pairs import (pair_bounds, SCALE, EXTRA, CASES as PAIR_CASES, extra_rows,
                   joint, histogram, record as pair_record)
from parameters import (EXAMPLE, LATER_ROWS, ORIGINAL, PAGES, PUBLISHED, SOURCE,
                        originals, rate, APPENDIX)
from routing import (LIMIT, PARAMS, PRECISIONS, TAIL, law, differences, entry, metrics,
                     cross_check, record, sci, certify, envelope, partial_metrics, second_box)
from signs import bound_signs, signs, concave_from, raw_signs
from trees import (bound, exact_terms, raw, raw_terms, values, tight_terms,
                   untested, Tree, shape_distribution)

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from page_markup import page_text

def read(name):
    text = (HERE/name).read_text(encoding="utf-8")
    assert text.endswith("\n"), name
    return text.splitlines()


def exact_pairs(lines, facts):
    rows = read("pairs.out")[:4*len(PAIR_CASES)]
    assert len(rows) == len(PAIR_CASES)*4
    result = {}
    for index, (h, k, m) in enumerate(PAIR_CASES):
        t = 1 << h
        block = rows[4*index:4*index+4]
        counts = list(map(int, block[1].split()[1:]))
        assert len(counts) == k+1 and min(counts) >= 0
        assert block == pair_record(h, k, m, counts)
        total = comb(t, k)
        a = int(total*rate(t, k, m))
        assert counts[-1] == a
        freq = histogram(counts)
        assert freq[-1] == a
        if (t, k, m) == PUBLISHED:
            u, disjoint, by_z = facts["untested"], facts["disjoint"], facts["by_intersection"]
        else:
            u, disjoint, by_z = untested(t, k, m, a, with_counts=True)
        # A target supplied twice on all but one leaf equals one of the
        # two histories. Every such ordered pair has exactly two choices.
        assert freq[-2] == 2*by_z[-2]
        for b, count in enumerate(freq):
            assert count <= sum(n*comb(z, b)*comb(2*k-2*z, k-b)
                                for z, n in enumerate(by_z))
        c = F(sum(freq), a*a*total)
        assert F(1, total) <= c <= u
        result[t, k, m] = c, u, disjoint, counts
        lines.append(f"CHECKED  Histories intersecting in {k-1} leaves  {by_z[-2]}  targets {freq[-2]}")
        lines.append(f"CHECKED  exact ({t},{k},{m})  C(2) {c}  U(2) {u}  disjoint {disjoint}")
    rows = read("pairs.out")[4*len(PAIR_CASES):]
    assert len(rows) == len(EXTRA)*5
    for index, case in enumerate(EXTRA):
        h, k, m = case
        t = 1 << h
        block = rows[5*index:5*index+5]
        counts = list(map(int, block[1].split()[1:]))
        assert len(counts) == k+1 and min(counts) >= 0
        assert block[:4] == pair_record(*case, counts)
        u, disjoint = map(F, block[4].split()[1::2])
        assert block[4] == f"untested {u} disjoint {disjoint}"
        if case == min(EXTRA):
            assert block == extra_rows(case)
        total = comb(t, k)
        a = int(total*rate(t, k, m))
        assert counts[-1] == a and 1-F(k*k, t) <= disjoint <= 1
        c = F(sum(histogram(counts)), a*a*total)
        assert 1 <= c*total <= u*total <= comb(2*k, k)
        result[t, k, m] = c, u, disjoint, counts
        lines.append(f"CHECKED  exact ({t},{k},{m})  C(2) {c}")
    return result


def reported(lines, exact, sources):
    rows = read("bounds.out")
    keys = list(dict.fromkeys(sets()))
    assert len(rows) == len(keys)
    bounds = {}
    for key, row in zip(keys, rows):
        a, b, x, y, ratio = map(F, row.split()[3:])
        saved = ((a, b), (x, y), ratio)
        assert line(key, saved) == row
        t, k, m = key
        assert 0 < a <= b <= y <= F(comb(2*k, k), comb(t, k))
        assert 0 < x <= y and a/y <= ratio <= min(1, b/x)
        if key in (EXAMPLE, PUBLISHED, keys[-1]):
            assert graph(*key) == saved
        if key in exact:
            c, u = exact[key][:2]
            assert a <= c <= b and x <= u <= y and c/u <= ratio
            saved = ((c, c), (u, u), c/u)
        bounds[key] = saved
    lines.append("CHECKED  bounds.out  all endpoints parsed as fractions")
    profiles = [(table, name, t, k, m, tau) for table, name, _, t, k, m, _, tau, _ in sources]
    profiles.insert(0, (0, "later", *PUBLISHED, rate(*PUBLISHED)))
    for table, name, a, k, m, signing in APPENDIX:
        t = k << a
        tau = rate(t, k, m)
        assert tau > 0
        profiles.append((table, name, t, k, m, tau))
    lines.append(f"CHECKED  Appendix B  {len(APPENDIX)} rates recomputed for the parameter table.")
    # Preserve the original interval for comparison with the stronger bound.
    key = (2112, 33, 156)
    original = bounds[key]
    improved, proof = graph(*key, refine=True)
    assert original[0][0] == improved[0][0] and improved[0][1] < original[0][1]
    assert original[1][0] <= improved[1][0] <= improved[1][1] <= original[1][1]
    assert improved[2] <= original[2]
    bounds[key] = improved
    lines.append("CHECKED  128f1  moment, quadratic, rejection, maxima, cap  " + " ".join(map(str, proof)))
    lines.append("CHECKED  128f1  " + line(key, improved))
    return profiles, bounds, original, proof


def assemble(lines, facts):
    small()
    lines.append("CHECKED  Direct triples, canonical assignments, cost means, submasks, continuation and routing bounds.")
    lines.append("CHECKED  U(2) at (6,2,2) = 13/45. Positive canonical lower bound at (64,3,12).")
    for name in ("bounds.out", "pairs.out", "contributors.out"):
        lines.append(f"CHECKED  {name}  SHA256 {sha256((HERE/name).read_bytes()).hexdigest()}")
    for key in [(64, 12, 17), (256, 8, 26), (65536, 5, 56)]:
        t, k, m = key
        a = int(comb(t, k)*facts["comparisons"][key][0])
        count = sum(histogram(joint(t.bit_length()-1, k, m)))
        assert F(count, comb(t, k)*a*a) == facts["comparisons"][key][1][2]
        lines.append(f"CHECKED  joint transfer and shape count agree  ({t},{k},{m})  triples {count}")
    exact = exact_pairs(lines, facts)
    t, k, m = PUBLISHED
    c, u, disjoint, counts = exact[PUBLISHED]
    total = comb(t, k)
    a = int(total*facts["tau"])
    previous = facts["box"][2]
    assert previous[0] <= c <= previous[1] and u == facts["untested"]
    assert SCALE == 10**18 and CUT == 6
    excess = F(sum(comb(k, i)**2*(k-i)**2 for i in range(k+1)), t)
    assignments = F(counts[0], a*a)
    assert previous[0]*total+excess <= assignments <= previous[1]*total
    lines.append("CHECKED  Assignment and exact count inside the depth-six enclosures.")
    lines.append(f"CHECKED  C(2) / U(2) {sci(c/u)}  C(2) / raw {sci(c/facts['headlines'][PUBLISHED, 'raw histories'][0][2])}")
    records = read("contributors.out")
    ranges = {}
    assert len(records) == LAST-1
    for g, row in enumerate(records, 2):
        left, right = map(F, row.split()[1:])
        assert row == f"{g} {left} {right}"
        assert 0 <= left <= right <= choices(k, g)
        ranges[g] = left, right
    lines.append("CHECKED  contributors.out  rational bounds compared with depth two")
    # Independently repeat the calculation with a short prefix.
    short = intervals(t.bit_length()-1, k, m, 2, a, LAST)
    for g, (lo, hi) in ranges.items():
        assert max(lo, short[g][0]) <= min(hi, short[g][1])
    model = Contributions(t, k, c, disjoint, ranges, LIMIT)
    shared = [model.local(j) for j in range(LIMIT)]
    assert shared[2] == (c, c)
    pair_only = envelope(t, k, a, (c, c), LIMIT)
    third = list(pair_only)
    third[3] = shared[3]
    assert pair_only[3][0] <= shared[3][0] <= shared[3][1] <= pair_only[3][1]
    logs = [facts["intervals"][2]]
    for label, box, common in (("exact pair", pair_only, None), ("plus third", third, None),
                               ("separate visits", shared, None), ("shared counts", shared, model)):
        vals = partial_metrics(box, common)
        printed = [tuple(map(F, endpoints(v)[1:-1].split(", "))) for v in vals]
        certify(box, printed, common)
        lines.append(f"CHECKED  {label}  log2_ratio  {endpoints(printed[2])}")
        logs.append(printed[2])
    for key, val in zip(("sigma_i", "change", "log2_ratio", "share 0", "share 1", "share 2", "share 3"), printed):
        lines.append(f"CHECKED  refined  {key}  {endpoints(val)}")
    seconds = [model.local(r, True) for r in range(5)]
    positive = model.positive_end(k)
    assert positive >= 4 and model.lower_second(positive+1, k) <= 0
    lines.append(f"CHECKED  first completion  second positive throughout 0..{positive}  "
                 f"through coefficient {k}  next lower bound inconclusive")
    for j, (lo, hi) in enumerate(model.cells[:k], 1):
        lines.append(f"CHECKED  E[{j}]/T  {endpoints((lo,hi))}")
    for j in range(7):
        extra = f"  second {endpoints(seconds[j])}" if j < 5 else ""
        lines.append(f"CHECKED  refined  r {j}  C {endpoints(shared[j])}{extra}")
    profiles, bounds, original, proof = reported(lines, exact, facts["sources"])
    facts.update(baseline=original, proof=proof, exact=exact, profiles=profiles, bounds=bounds, shared=shared,
                 refined=printed, logs=logs, refined_second=seconds, ranges=ranges,
                 positive=positive)


HERE = Path(__file__).resolve().parent
CUT = 6
# Design rows. At the largest leaf count the final group uses the orbit recursion.
CASES = [(4, 2, [1, 2]), (7, 3, [1, 2, 3, 4]), (64, 12, [11, 17, 23]),
         (256, 8, [18, 26, 35]), (1024, 7, [26, 36, 45]),
         (65536, 5, [45, 56, 65]), (65536, 12, [13, 18, 21, 25])]


def published(lines, raw_values, paper, accepted, pair):
    t, k, m = PUBLISHED
    total = comb(t, k)
    shapes = shape_distribution(t.bit_length()-1, k)
    untested_pair, disjoint, by_intersection = untested(t, k, m, accepted, with_counts=True)
    conditional = tuple(x/untested_pair for x in pair)
    selection = untested_pair/raw_values[2]
    assert pair[1] <= untested_pair <= paper[2] and selection > 1
    cost = 3*t-1 + F(total, accepted)
    assert round(cost) == 285619
    assert F(7, 100)*raw_values[2] < pair[0] <= pair[1] < F(8, 100)*raw_values[2]
    assert pair[1] < raw_values[2] < paper[2]
    cutoff = concave_from(t.bit_length()-1, k, m, accepted)
    lines.extend([
        f"CHECKED  ({t},{k},{m})  accepted {accepted}  raw {total}",
        f"CHECKED  acceptance {sci(F(accepted, total))}  signing calls {sci(cost)}  nearest integer {round(cost)}",
        f"CHECKED  accepted law  second positive at 0 and 1, negative for r >= {cutoff}",
        f"CHECKED  target shapes {sum(shapes)}  accepted shapes {sum(shapes[:m+1])}",
        f"CHECKED  C(2) / raw C(2) in {endpoints(tuple(x/raw_values[2] for x in pair))}",
        f"CHECKED  C(2) / paper bound at 2 in {endpoints(tuple(x/paper[2] for x in pair))}",
        f"CHECKED  U(2) without target test  {sci(untested_pair)}  exact {untested_pair}",
        f"CHECKED  U(2) / raw C(2)  {sci(selection)}  C(2) / U(2) in {endpoints(conditional)}",
        f"CHECKED  exact rational endpoints for the C(2) enclosure  {pair[0]}  {pair[1]}",
    ])
    box = envelope(t, k, accepted, pair, LIMIT)
    for j in range(7):
        extra = f"  second {endpoints(second_box(box, j))}" if j < 5 else ""
        lines.append(f"CHECKED  r {j}  C {endpoints(box[j])}{extra}")
    assert all(second_box(box, j)[0] > 0 for j in (0, 1))
    intervals = partial_metrics(box)
    printed = [tuple(map(F, endpoints(v)[1:-1].split(", "))) for v in intervals]
    certify(box, printed)
    for key, val in zip(("sigma_i", "change", "log2_ratio", "share 0", "share 1", "share 2", "share 3"), intervals):
        lines.append(f"CHECKED  accepted law  {key}  {endpoints(val)}")

    return dict(box=box, intervals=printed, conditional=conditional, selection=selection,
                untested=untested_pair, disjoint=disjoint, by_intersection=by_intersection,
                tau=F(accepted, total), cutoff=cutoff,
                shapes=sum(shapes), accepted_shapes=sum(shapes[:m+1]))


def controls(t, k):
    """Raw and capped laws depend on the leaf and subset counts only."""
    unfiltered, paper = raw(t, k, LIMIT), bound(t, k, LIMIT)
    assert all(x <= y for x, y in zip(unfiltered, paper))
    # An independent two-history count by intersection size.
    total = comb(t, k)
    hits = sum(comb(k, j)*comb(t-k, k-j)*comb(2*k-j, k) for j in range(k+1))
    assert unfiltered[2] == F(hits, total**2)
    raw_stats = metrics(unfiltered)
    cross_check(k, [F(comb(t-j, k), total) for j in range(k+1)], unfiltered, raw_stats)
    ranges = raw_signs(t, k)
    if (t, k) in [(a, b) for a, b, _ in CASES]:
        assert ranges == signs(raw_terms(t, k), total, differences(unfiltered))
    return [("raw histories", unfiltered, raw_stats, ranges),
            ("paper bound", paper, metrics(paper), bound_signs(t, k))]


def run():
    toy = exercise()
    # Both four-leaf signs have a rational certificate including omitted tails.
    for curve, sign in ((toy[0], -1), (toy[1], 1)):
        pg = law(*PARAMS, sign < 0)
        pi = law(PARAMS[0], PARAMS[1], 0, 1, sign > 0)
        exact = raw(4, 2, LIMIT) if sign > 0 else [F(1-F(1, 2)**r, 3) for r in range(LIMIT)]
        assert exact[:len(curve)] == curve
        assert sign*sum((g-i)*v for g, i, v in zip(pg, pi, exact)) > F(TAIL)
    lines = ["CHECKED  Octopus costs for every subset with 2 through 10 leaves.",
             "r  exact  raw histories  paper bound"]
    lines.extend(f"{r}  {x}  {y}  {z}" for r, (x, y, z) in enumerate(zip(*toy)))
    lines.append("CHECKED  toy without target test  U[0..6]  " +
                 " ".join(map(str, direct(4, 2, 1, 7, False))))
    lines.append("CHECKED  Four-leaf changes: negative for budget 1, positive for budget 2.")
    lines.append("CHECKED  C and second differences are rational, rounded for display.")
    lines.append("NUMERICAL  draft routing with decimal precisions " + " and ".join(map(str, PRECISIONS)))
    summary, comparisons, source_rows, headlines = [], {}, [], {}
    facts = dict(comparisons=comparisons, sources=source_rows, headlines=headlines)

    def add(key, source, curves):
        t, k, m = key
        name = f"({t},{k},{m})"
        params = {"t": t, "k": k, "m_max": m}
        for kind, curve, stats, ranges in curves:
            item = entry("PORS+FP", params, source, kind, curve, stats)
            summary.append(item)
            lines.append(f"CHECKED  {name} {kind}  second signs  {ranges}")
            # Full point data already appear in summary.json. Retain shares here.
            rows = record(name, item, stats)
            if key == PUBLISHED or key[0] == 4:
                lines.extend(rows)
            else:
                lines.append(rows[-1])
            if kind == "exact" or key in (EXAMPLE, PUBLISHED):
                headlines[key, kind] = curve[:4], stats, ranges

    shared = {}
    for table, name, later, t, k, m, printed in originals():
        tau = rate(t, k, m)
        alternate = None
        if printed:
            unit = F(10)**D(printed).as_tuple().exponent
            assert abs(tau-F(D(printed))) < unit/2
            if table == 8:
                alternate = rate(t//k, k, m)
                assert abs(alternate-F(D(printed))) > unit/2
        source_rows.append((table, name, later, t, k, m, printed, tau, alternate))
        if later:
            shared[later] = (t, k, m, printed)
            lines.append(f"CHECKED  {later}  ({t},{k},{m})  acceptance {sci(tau)}  printed {printed}")
        lines.append(f"CHECKED  original Table {table}  {name}  ({t},{k},{m})  acceptance {sci(tau)}" +
                     (f"  printed {printed}" if printed else "") +
                     (f"  per-tree reading {sci(alternate)}" if alternate else ""))
        add((t, k, m), ORIGINAL+", "+PAGES[table], controls(t, k))
    assert shared == LATER_ROWS
    repeated = len(shared)
    assert repeated == 9
    lines.append(f"CHECKED  {repeated} printed PORS+FP rates agree to the displayed precision.")
    lines.append(f"CHECKED  {len(source_rows)-1} original rates agree to the displayed precision.")

    for t, k, thresholds in CASES:
        total = comb(t, k)
        both = controls(t, k)
        unfiltered, paper = both[0][1], both[1][1]
        large = (t, k) == PUBLISHED[:2]
        tables = (tight_terms(t.bit_length()-1, k, thresholds) if large
                  else exact_terms(t, k, thresholds))
        for m, (a, terms) in zip(thresholds, tables):
            key = t, k, m
            name = f"({t},{k},{m})"
            exact = values(terms, total, a, LIMIT)
            if a == total:
                assert exact == unfiltered
            u = untested(t, k, m, a) if t & (t-1) == 0 else direct(t, k, m, 3, False)[2]
            assert exact[1] == F(1, total) and exact[2] <= u <= paper[2]
            assert all(x <= y for x, y in zip(exact, paper))
            assert all(exact[r] < unfiltered[r] if a < total else exact[r] == unfiltered[r]
                       for r in (2, 3))
            comparisons[key] = F(a, total), exact[:4], unfiltered[:4], paper[:4], u
            lines.append(f"CHECKED  {name}  acceptance {a}/{total}")
            lines.append(f"CHECKED  {name}  U(2) {sci(u)}  U(2) / raw {sci(u/unfiltered[2])}  "
                         f"C(2) / U(2) {sci(exact[2]/u)}")
            accepted_curve = ("exact", exact, metrics(exact), signs(terms, a, differences(exact)))
            add(key, "Design, tables.md §4, selection comparison", [accepted_curve]+both)
        if large:
            m = PUBLISHED[2]
            a = sum(Tree(t, k).distribution()[k][:m+1])
            pair = pair_bounds(t.bit_length()-1, k, m, CUT, a)
            facts.update(published(lines, unfiltered, paper, a, pair))
            add(PUBLISHED, SOURCE, both)
    assert len(comparisons) == sum(len(ms) for _, _, ms in CASES)
    assemble(lines, facts)
    pages = claims(facts, lines)
    return lines, summary, pages, facts



def main():
    options = sys.argv[1:]
    if options not in ([], ["--verify"], ["--json"]):
        raise SystemExit("Use --verify, --json or no option.")
    lines, summary, pages, _ = run()
    record_text = "\n".join(lines)+"\n"
    data = "[\n"+",\n".join("  "+json.dumps(item, ensure_ascii=False, separators=(",", ":")) for item in summary)+"\n]\n"
    if not options:
        print(record_text, end="")
        return 0
    if options == ["--json"]:
        print(data, end="")
        return 0
    errors = []
    for name, expected in (("selfcheck.out", record_text), ("summary.json", data)):
        path = HERE/name
        saved = path.read_text(encoding="utf-8") if path.exists() else ""
        if expected != saved:
            errors.extend(unified_diff(saved.splitlines(keepends=True), expected.splitlines(keepends=True),
                                       fromfile=name, tofile="run", lineterm=""))
    for name, expected in pages.items():
        path = HERE/name
        page = page_text(path.read_text(encoding="utf-8")) if path.exists() else ""
        actual = [row for row in page.splitlines() if re.search(r"\d", row)]
        if name == "tables.md" and actual != expected and Counter(expected) == Counter(actual):
            errors.append(f"{name} has rows out of order.")
        for row in (Counter(expected)-Counter(actual)).elements():
            errors.append(f"{name} is missing: {row}")
        for row in (Counter(actual)-Counter(expected)).elements():
            errors.append(f"{name} has an unexpected line: {row}")
    if errors:
        print("\n".join(errors))
        return 1
    for name, rows in pages.items():
        print(f"{name} matches {len(rows)} numbered lines.")
    print("OK. The record and the page match the run.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
