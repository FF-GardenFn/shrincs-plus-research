"""Recompute the record, numerical tables and both pages' quantitative statements."""
import argparse
from collections import Counter
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext
from fractions import Fraction as F
import hashlib
from itertools import combinations
import json
from math import comb
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

sys.dont_write_bytecode = True
from counts import support_total
from curves import BOUND, EXACT, HERE, RAW, build, evaluate, family, load_large
from enumerate_small import TOY, space, tests
from parameters import Child, PUBLISHED
from tables import detail, factors, label, small, tab
from visits import DEG, DRAFT, PAPER_END, PRECISIONS, dec, fmt, interval, routing, twice

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from page_markup import page_text

getcontext().prec = max(PRECISIONS)


def direction(exponent, printed):
    """Compare upper probabilities at the paper's precision. Exponents reverse order."""
    p = Decimal(printed)
    e = Decimal(exponent).quantize(p)
    return 'above' if e < p else 'below' if e > p else 'match'


def two_signature_change(curve):
    """Enumerate all two-signature address pairs with and without a shared bit."""
    pairs = [(a, b) for a in range(4) for b in range(4)]
    shared = [(a, b) for a, b in pairs if a // 2 == b // 2]
    # By symmetry the target address can be fixed at zero.
    def average(law):
        return sum(curve[pair.count(0)] for pair in law) / len(law)

    change = average(shared) - average(pairs)
    assert change == routing.second(curve, 0) / 16
    return change


def checks(records, rows, comparison):
    for p in (TOY, Child(0, 5, 2, 2, 2)):
        reqs = set()
        for _, target in space(p, 1):
            for j in range(p.k + 1):
                reqs.update(combinations(target, j))
        assert len(reqs) == family(p)

    # Check every column separately before drawing any comparison on the page.
    for name, tau, counted, printed, simple, mixed in comparison:
        assert Decimal(counted).quantize(Decimal(tau)) == Decimal(tau)
        assert Decimal(mixed) >= Decimal(simple)
        order = (direction(simple, printed), direction(mixed, printed))
        if name.endswith('-24'):
            assert order == ('match', 'below' if name == '128-24' else 'match'), (name, order)
        else:
            assert order == ('above', 'match' if name == '256f' else 'below'), (name, order)

    for row, record in zip(rows, records):
        if row['status'] == 'OPEN':
            assert record.name.endswith('-24') and record.kind == EXACT
            assert Decimal(row['second'][0]) > 0
            assert 0 < Decimal(row['change_range'][0]) <= Decimal(row['change_range'][1])
            assert all(F(cap) >= record.caps[r] for r, cap in enumerate(row['C_upper'], 3))
            for field in ('sigma_i', 'change'):
                assert Decimal(row[field+'_remainder']) > abs(Decimal(row[field+'_prefix'])) * Decimal('1e-6')
        elif record.name in {p.name for p in PUBLISHED[:6]} and record.kind == EXACT:
            assert Decimal(row['change']) > 0
            assert all(routing.second(record.C, i) > 0 for i in range(len(record.C)-2))
        if record.p != TOY and record.kind != EXACT:
            assert len(record.C) == (DEG if record.kind == RAW else PAPER_END + 1)
            assert routing.second(record.C, 0) > 0
    for a, ratios in factors(records):
        if a.p == TOY:
            assert all(x == 1 if a.blocks[0][1] == 2 * a.K else x < 1 for x in ratios)
        else:
            assert all(0 < x < 1 for x in ratios)

    tight = records[0].C
    assert all(x == (1 - F(3, 4)**r) / 3 for r, x in enumerate(tight))
    assert all(routing.second(tight, r) == -F(3, 4)**r/48 for r in range(len(tight) - 2))
    assert Decimal(rows[0]['change']) < 0 < Decimal(rows[3]['change'])

    assert two_signature_change(tight) == -F(1, 768)
    assert two_signature_change(records[3].C) == F(19, 2304)

    # Hide all counts after two visits on a fully known positive-change curve.
    # Check that all the enclosures for this shorter input contain the answers.
    toy, complete = records[3], rows[3]
    test = twice(lambda law: law.evaluate(toy.C[:3], toy.caps))

    def contains(bounds, value):
        assert Decimal(bounds[0]) <= value <= Decimal(bounds[1])

    for k in ('change', 'log2_ratio'):
        contains(test[k + '_range'], Decimal(complete[k]))
    for j, bounds in enumerate(test['second_ranges'], 1):
        contains(bounds, dec(routing.second(toy.C, j)))
    for bounds, value in zip(test['share_ranges'], complete['shares']):
        contains(bounds, Decimal(value))
    contains(test['first_four_range'], sum(map(Decimal, complete['shares'])))


def display_range(values, digits=5):
    lo, hi = interval(*map(Decimal, values), digits=digits)
    return f'[{lo}, {hi}]'


def combined_share(row):
    if row['status'] == 'OPEN':
        lo, hi = (100 * Decimal(x) for x in row['first_four_range'])
        low = lo.quantize(Decimal('.01'), rounding=ROUND_FLOOR)
        high = hi.quantize(Decimal('.01'), rounding=ROUND_CEILING)
        return f'[{low}, {high}]'
    value = sum(map(Decimal, row['shares'])) * 100
    return f'{value:.6f}' if value >= 99.99 else f'{value:.2f}'


def math_value(value):
    return '$' + str(value) + '$'


def overview(records, rows):
    """All result-bearing sentences and table rows specific to the front page."""
    headline = []
    exact = {}
    for record, row in zip(records, rows):
        if record.scope == 'block':
            continue
        if record.p == TOY:
            if record.name != 'toy-1-1' or record.kind != EXACT:
                continue
            name = 'Four leaves'
            levels = [record.C[1], record.C[2], routing.second(record.C, 0)]
            convex = 'none'
        else:
            if record.kind == EXACT:
                exact[record.name] = record
            name = record.name + ' (' + record.source.split('PDF p. ')[1] + ')'
            levels = [small(x, 5) for x in (row['C'][1], row['C'][2], row['second'][0])]
            first = row['signs'].split(',')[0]
            assert first.startswith('+ 0..')
            convex = '0' if first == '+ 0..0' else '0–' + first.split('..')[1]
        ratio = (display_range(row['log2_ratio_range'], 4) if row['status'] == 'OPEN'
                 else small(row['log2_ratio'], 5))
        kind = {EXACT: 'Exact', RAW: 'Raw', BOUND: 'Paper bound'}[record.kind]
        headline.append(tab([name, kind, *levels, convex, ratio, combined_share(row)]))

    counts = Counter(len(a.C) - 1 for a in exact.values())
    assert counts == {18: 5, 21: 1, 2: 3} and len(exact['256f'].C) == 22
    n, h, prefix, group = DRAFT
    assert n == 1 << (n.bit_length() - 1)
    x, raw, bound = records[:3]
    tau = F(support_total(TOY, 1, 1), comb(TOY.t, TOY.k))
    ratio = next(v for a, v in factors(records) if a.name == '128f' and a.scope == 'FTS')
    standard = next(k for k in counts if counts[k] == 5)
    return {
        'scope': [f'- **CHECKED** The exact count reaches {standard} earlier signatures for five standard '
                  f'settings, {len(exact["256f"].C)-1} for 256f and {min(counts)} for all three limited-use settings.'],
        'draft': [f'**DESIGN** The [draft routing](../../weights/) assigns $2^{{{n.bit_length()-1}}}$ signatures '
                  f'to uniform {h}-bit addresses. Groups of {group} (last {n % group}) share a fresh '
                  f'{prefix}-bit prefix and draw independent suffixes. Both laws average '
                  f'{math_value(F(n, 2**h))} visits.'],
        'headline': headline,
        'selection_intro': [
            f'**CHECKED** On the [four-leaf tree](DETAILS.md#6-selection-and-depth-on-four-leaves), '
            f'acceptance falls from $1$ to {math_value(tau)} when only siblings pass. '
            f'At two visits exact coverage falls from {math_value(raw.C[2])} to {math_value(x.C[2])}, '
            f'a factor of {math_value(x.C[2]/raw.C[2])}. At three visits the factor is '
            f'{math_value(x.C[3]/raw.C[3])}. The paper’s bound stays at {math_value(bound.C[2])} and '
            f'{math_value(bound.C[3])}, respectively.'],
        'selected': [
            f'For every published setting, exact coverage is below raw coverage at two visits '
            f'and at three wherever computed. For 128f the exact values are '
            f'{100 * dec(ratio[0]):.2f}% and {100 * dec(ratio[1]):.2f}% of the raw values.'],
    }


def page_rows(records, rows, comparison):
    """Each listed table row is recomputed, including the fields beside the result."""
    groups = {}
    groups['address_check'] = [
        f'**CHECKED** As a separate routing check, take two signatures and four addresses. '
        f'Of the 16 ordered address pairs, 8 share the first bit. '
        f'Enumerating both laws gives changes of {math_value(two_signature_change(records[0].C))} '
        f'and {math_value(two_signature_change(records[3].C))} for budgets one and two, respectively. '
        f'These are the initial second differences divided by 16, as in the '
        f'[two-signature identity](../../../shared-certificate/second-difference/).']
    groups['toy'] = [tab([r, *(a.C[r] for a in records[:3])]) for r in range(7)]
    select = []
    for j in range(0, 15, 3):
        x, raw, bound = records[j:j+3]
        s, L = x.blocks[0]
        tau = F(support_total(TOY, s, L), comb(TOY.t, TOY.k)**s)
        for r in (2, 3):
            select.append(tab([s, L, tau, r, x.C[r], raw.C[r], bound.C[r], x.C[r]/raw.C[r]]))
    groups['selection'] = select
    params = []
    for p in PUBLISHED:
        child = p.child
        blocklist = ' '.join(f'({s},{L})' for s, L in p.blocks)
        params.append(tab([p.name, p.logQ, p.h, p.K, child.b, child.t, child.k, child.c, child.E, blocklist]))
    groups['parameters'] = params
    groups['paper'] = [tab(row) for row in comparison]
    groups['routing'] = [tab([r['parameters']['setting'], r['through'], small(r['sigma_i'], 10),
                              small(r['change'], 10), small(r['log2_ratio'], 10),
                              r['remainder_bound']])
                         for r in rows if r['curve'] == EXACT and r['parameters']['scope'] == 'FTS']
    groups['partial'] = [tab([r['parameters']['setting'], small(r['C'][1], 9), small(r['C'][2], 9),
                              small(r['second'][0], 9), small(r['requirement_sets'], 6)])
                         for r in rows if r['status'] == 'OPEN']
    groups['unfinished'] = [tab([r['parameters']['setting'], small(r['sigma_i_prefix'], 8),
                                 r['sigma_i_remainder'], small(r['change_prefix'], 8),
                                 r['change_remainder'], display_range(r['change_range'], 9)]) for r in rows if r['status'] == 'OPEN']
    return groups


def quotations(records, rows, equality, sizes, tail):
    full = records[3].C
    tight = records[0].C
    return [
        f'DEPTH equality only    D2(0)={routing.second(equality, 0)} D2(1)={routing.second(equality, 1)}',
        f'DEPTH forward hashing  D2(0)={routing.second(full, 0)} D2(1)={routing.second(full, 1)}',
        f'TIGHT L=1 D2(0)={routing.second(tight, 0)} draft change={rows[0]["change"]}',
        f'LOOSE L=2 D2(0)={routing.second(full, 0)} draft change={rows[3]["change"]}',
        f'DRAFT signatures=2^{DRAFT[0].bit_length()-1} h={DRAFT[1]} prefix={DRAFT[2]} '
        f'group={DRAFT[3]} last={DRAFT[0] % DRAFT[3]} mean={F(DRAFT[0], 2**DRAFT[1])}',
        f'TAIL first omitted visit={DEG} first omitted weight={DEG-2} common PGF bound about {tail}',
        f'LONG {len(sizes)} blocks, {sum(sizes.values())} terms, largest sum {max(sizes.values())} terms',
    ]


def json_text(data):
    return json.dumps(data, indent=2, ensure_ascii=False) + '\n'


def run():
    enumeration, equality = tests()
    records, sizes, source = build(load_large())
    rows, comparison, tail = evaluate(records, source)
    return report(enumeration, equality, records, sizes, rows, comparison, tail)


def report(enumeration, equality, records, sizes, rows, comparison, tail):
    checks(records, rows, comparison)
    front = overview(records, rows)
    groups = page_rows(records, rows, comparison)
    quoted = quotations(records, rows, equality, sizes, tail)
    log = ['BPORS-C+BFP | exact finite counts and decimal routing', *enumeration, *quoted]
    for name, count in sizes.items():
        log.append(f'BLOCK {name} terms={count} cross-checks agree at r=0,1,2,3')
    digest = hashlib.sha256((HERE / 'blocks.jsonl').read_bytes()).hexdigest()
    log.append(f'LONG blocks.jsonl sha256 {digest}')
    for name, lines in groups.items():
        log.append(f'== {name} ==')
        if name == 'paper':
            log.append('| Setting | Printed acceptance | Counted acceptance | Printed exponent | Bound only | Exact then bound |')
        log.extend(lines)

    # The page prints both recomputations for every row.
    paper = []
    for item in comparison:
        name, printed_tau, counted_tau, exponent, simple, mixed = item
        index = log.index(tab(item)) + 1
        cells = [simple, mixed]
        paper.append(tab([name, printed_tau, counted_tau, exponent, *cells]))
    groups['paper'] = paper
    log.append('== exact / raw histories at two and three visits ==')
    for (record, ratios), row in zip(factors(records), rows[::3]):
        log.append(f'{label(row)} ' + ' '.join(f'r={j} {fmt(dec(x))}' for j, x in enumerate(ratios, 2)))
    quoted.extend(line for line in log if line.startswith(('128f FTS r=2 ', '192s FTS r=2 ')))
    log.append('== overview ==')
    log.extend(front['headline'])
    log.append(f'== draft, decimal precisions {PRECISIONS[0]} and {PRECISIONS[1]} ==')
    for r in rows:
        key = f'{label(r)} | {r["curve"]}'
        log.append(key + ' | C ' + ' '.join(r['C']))
        log.append(key + ' | D2 ' + ' '.join(r['second']) + ' | signs ' + r['signs'])
        if r['status'] == 'OPEN':
            log.append(key + ' | OPEN ' + json.dumps(r, ensure_ascii=False, sort_keys=True))
        else:
            log.append(key + f' | M={r["through"]} sigma_i={r["sigma_i"]} change={r["change"]} '
                       f'log2_ratio={r["log2_ratio"]} error_i<={r["sigma_i_remainder"]} '
                       f'error_change<={r["change_remainder"]} shares=' + ' '.join(r['shares']))
    log.append('OK')
    outputs = {'selfcheck.out': '\n'.join(log) + '\n',
               'summary.json': json_text([r for r in rows if r['status'] != 'OPEN']),
               'partial.json': json_text([r for r in rows if r['status'] == 'OPEN']),
               'tables.md': detail(rows)}
    return outputs, {'README.md': front, 'DETAILS.md': groups}, {'README.md': [], 'DETAILS.md': quoted}


# These lines pin definitions, bibliographic references, quotations from the
# paper, formulas and run settings. overview() and page_rows() provide the
# numerical sentences and tables. A new numbered line must be accounted for.
FIXED_LINES = {
    'README.md': (
        '[Wang et al., §4.4, PDF pp. 21–26](https://eprint.iacr.org/2026/2374.pdf#page=21) give the exact block probability with acceptance on both sides. We implement their formula and check it on small trees by enumeration.',
        '- **CITED** “The histories are conditioned on acceptance. The target is drawn before pruning, and its acceptance remains part of the event in (20).” (§4.4, PDF p. 21.)',
        '- **NUMERICAL** At the draft routing, sharing raises coverage in every published setting and lowers it in the four-leaf example. All three [limited-use change intervals](DETAILS.md#10-limited-use-intervals) are positive.',
        '**CITED** BPORS-C+BFP is a few-time signature with buckets, hash chains and blockwise forced pruning. Each coordinate selects a bucket and opens distinct chains at depths with a fixed sum. The signer retries until each block of coordinates meets its budget for child-tree authentication nodes. It discloses the counter, openings and authentication data. Different signatures can supply different target openings. Forward hashing supplies shallower openings on the same chain. See [§3.2, PDF pp. 10–11](https://eprint.iacr.org/2026/2374.pdf#page=10) and [§4.2, PDF pp. 16–17](https://eprint.iacr.org/2026/2374.pdf#page=16).',
        '**DESIGN** The exact curve uses independent accepted histories and counts an independent raw target only if accepted and covered. **Raw** removes both tests. The **paper bound** counts repeated openings as distinct copies [§4.3, Eq. (19), PDF p. 20](https://eprint.iacr.org/2026/2374.pdf#page=20). It bounds both curves. The paper’s intermediate raw-target probability keeps accepted histories. [Sections 2–5](DETAILS.md#2-the-exact-block-formula) derive the counts.',
        '\\Delta^2 C(r)=C(r+2)-2C(r+1)+C(r).',
        'Let $\\sigma_i$ and $\\sigma_g$ denote mean coverage under independent and grouped routing. The last column combines the [signed shares](tables.md) of $\\sigma_g-\\sigma_i$ at $r=0,1,2,3$ in the [second-difference identity](../../../shared-certificate/second-difference/). Their sum can exceed 100%.',
        '**CHECKED** The first three values come from fractions. Convex ranges include both endpoints and indicate positive second differences. The four-leaf curve is strictly concave throughout. [Settings and printed bounds](DETAILS.md#7-published-parameters-and-printed-bounds) come from [§5.2, Table 1, PDF p. 28](https://eprint.iacr.org/2026/2374.pdf#page=28) and [§5.3, Table 3, PDF p. 30](https://eprint.iacr.org/2026/2374.pdf#page=30).',
        '**NUMERICAL** The last two columns use 220 and 280 decimal digits. Brackets use the paper’s ceiling for missing terms and exclude arithmetic rounding.',
        '| Setting (PDF p.) | Curve | $C(1)$ | $C(2)$ | $\\Delta^2 C(0)$ | Convex $r$ | $\\log_2(\\sigma_g/\\sigma_i)$ | Share (%) |',
        'Run `python3 -B check.py --verify` with Python 3.9 or later and assertions enabled. It compares both pages, [tables](tables.md), [complete](summary.json) and [partial](partial.json) results and [the record](selfcheck.out). Omit `--verify` to print the record. The [separate block runs](DETAILS.md#11-reproducing-the-calculations) took about 76 minutes in total.',
    ),
    'DETAILS.md': (
        'We first compute a coverage probability for each pruning block at one bottom key. We multiply these probabilities at a common visit count, then average over addresses. Sections 1–5 give the counts, §§6–7 compare finite examples and published settings, and §§8–11 explain curvature, routing and reproduction. [The overview](README.md) gives the main comparison.',
        '## 1. The experiment at one key',
        '**CITED** Wang, Liu, Cui, Hu and Yu call their few-time signature (FTS) with buckets, hash chains and blockwise forced pruning BPORS-C+BFP. See [*Shorter Few-Time Signatures from Hash Chains and Blockwise Forced Pruning*, §§2.4 and 3.2, PDF pp. 7 and 10–11](https://eprint.iacr.org/2026/2374.pdf#page=10), Eqs. (1), (3)–(5). Each of $K$ independent raw coordinates chooses uniformly a bucket among $B=2^b$ buckets, a support $S$ of $k$ distinct chains among $t$, and a tuple of opening depths. The bucket height is $b$. In increasing order of chain index, the depths are integers from zero to $c$ with sum $E$. Write $\\mathcal L_{k,c,E}$ for the tuple set, $N=N_{k,c,E}$ for its size and $D$ for the number of choices in a fixed bucket.',
        '\\mathcal L_{k,c,E}=\\{e\\in\\{0,\\ldots,c\\}^k:\\textstyle\\sum_{\\ell=1}^k e_\\ell=E\\},',
        '**CITED** The child Merkle tree in [§2.2, PDF pp. 5–6](https://eprint.iacr.org/2026/2374.pdf#page=5) starts complete at depth $\\lceil\\log_2 t\\rceil-1$. Expand its leftmost leaves into pairs until it has $t$ leaves. The authentication set $\\mathrm{Oct}(S)$ consists of roots of maximal unselected subtrees adjacent to the paths from $S$. Its cost is $m(S):=|\\mathrm{Oct}(S)|$. Partition the coordinates into blocks $\\mathcal B_i$ of sizes $s_i$ with budgets $L_i$. With $S_v$ the support of coordinate $v$ in encoding $y$, the pruning tests are',
        '**CITED** In [§§4.1–4.2, PDF pp. 16–17](https://eprint.iacr.org/2026/2374.pdf#page=16), Eqs. (10)–(12), the paper uses $q$ for visits to the key and $r$ for visits to a child. We write $r$ and $a$, respectively. Conditional on successful signing with fresh independent trials, the history $H$ consists of $r$ independent uniform accepted encodings. The target $Y$ is independent and uniform before pruning. Write $\\mathrm{Cov}(H;y)$ for the event that the openings in $H$ supply every requirement of $y$.',
        'A requirement $(v,\\lambda,u,d)$ names a coordinate, a bucket, a chain and a depth. An opening of depth $d$ is at chain position $c-d$, with the public endpoint at $c+1$. Forward hashing supplies every shallower opening on that chain. Within the given coordinate and bucket, let $D_H(u)$ be the largest depth disclosed on chain $u$, or $-1$ if absent. The requirement is supplied exactly when $d\\le D_H(u)$. Different histories can supply different requirements. The exact curve is',
        '**PROVED** No history supplies anything at $r=0$, and every target needs an opening. Thus $C(0)=0$. With one history, all target buckets must match, and inclusion of two supports of size $k$ forces equality. Each historical depth must be at least the target depth. Since their sums agree, equality holds at every position. Exactly one of the $(BD)^K$ raw targets matches that history, and it passes. Consequently $C(1)=(BD)^{-K}$ at every feasible budget.',
        '## 2. The exact block formula',
        '**CITED** [Section 4.4, PDF p. 21](https://eprint.iacr.org/2026/2374.pdf#page=21) states “The histories are conditioned on acceptance. The target is drawn before pruning, and its acceptance remains part of the event in (20).” For one block of size $s$ and budget $L$, restrict the experiment of §1 to this block and call its probability $\\gamma_{s,L}(r)$. For a fixed target $y$, write $U^*(y)$ for its $sk$ requirements and $F_\\xi$ for the event that every history misses requirement $\\xi$. For $T\\subseteq U^*(y)$ let $p_T$ be the probability that **one** accepted encoding supplies none of $T$. Equations (20)–(23) give',
        '\\gamma_{s,L}(r)&=\\Pr[\\mathrm{Acc}(Y)\\wedge\\mathrm{Cov}(H;Y)] &&(20)\\\\',
        '\\Pr[\\mathrm{Cov}(H;y)]&=1-\\Pr\\left[\\bigcup_{\\xi\\in U^*(y)} F_\\xi\\right] &&(21)\\\\',
        '\\Pr\\left[\\bigcap_{\\xi\\in T} F_\\xi\\right]&=p_T^r &&(22)\\\\',
        '\\Pr[\\mathrm{Cov}(H;y)]&=\\sum_{T\\subseteq U^*(y)}(-1)^{|T|}p_T^r. &&(23)',
        'The power uses independence between histories. The empty product gives $p_T^0=1$ even if $p_T=0$. The empty set has $p_\\varnothing=1$.',
        '**CITED** The raw block space $\\Omega_s$ has size $(BD)^s$. [Equation (24), §4.4, PDF p. 22](https://eprint.iacr.org/2026/2374.pdf#page=22) keeps rejected targets in the denominator. The indicator in the numerator removes them from the successes.',
        '\\gamma_{s,L}(r)=\\frac{1}{|\\Omega_s|}\\sum_{y\\in\\Omega_s}',
        ' \\mathbf{1}[\\mathrm{Acc}(y)]\\sum_{T\\subseteq U^*(y)}(-1)^{|T|}p_T^r.',
        '**CITED** [Theorem 2, §4.4, PDF pp. 22–24 and 26](https://eprint.iacr.org/2026/2374.pdf#page=24) groups equal marked sets across targets. Buckets are independent of pruning, so all target bucket tuples contribute equally. Fix them to zero. Let $\\mathcal M$ be the family of distinct requirement subsets of these raw targets, $B_T^{\\rm acc}$ the number of these targets passing pruning and containing $T$, and $W_{s,L}$ the number of passing support tuples. Write $\\tau_{s,L}$ for the block acceptance probability. Equations (26), (28), (30) and (31) yield',
        '\\gamma_{s,L}(r)=D^{-s}\\sum_{T\\in\\mathcal M}(-1)^{|T|} B_T^{\\rm acc}p_T^r.',
        '**CITED** Each pruning test concerns a separate group of independent coordinates. Conditioning on all tests preserves independence **between** blocks. [Section 4.4, Eq. (32), PDF p. 26](https://eprint.iacr.org/2026/2374.pdf#page=26) and [§3.4, PDF p. 13](https://eprint.iacr.org/2026/2374.pdf#page=13) give the full coverage and acceptance probabilities',
        '## 3. Integer evaluation of the exact sum',
        '**PROVED** [Support counts](counts.py) follow the tree split in §4.4, Eq. (25), PDF pp. 22–23. At a leaf the empty selection and the singleton each cost zero. At an internal node with selected leaves on only one side, the other root adds one authentication node. Selecting on both sides or neither adds none. Each support has a unique pair of restrictions, so convolution by size and cost with this extra charge counts every support once. Requiring a leaf forbids its omission. The same convolution across $s$ coordinates, retaining total cost through $L$, gives $W_{s,L}$.',
        '- For each subset $J$ of the marks, require its leaves and count depth tuples meeting or exceeding the marked depths there. The tuple count depends only on the required depths, since permuting positions preserves the tuple law. Multiply it by the support counts and sum with signs $(-1)^{|J|}$. For a history supplying any marks, this sums to zero over subsets of the supplied marks. Otherwise it contributes one. Add all choices in the other $B-1$ buckets to obtain $h_T$.',
        '- Require every marked leaf at its specified depth in the target. For $j$ marks of total depth $f$, every containing support has $N_{k-j,c,E-f}$ completions. Multiply the resulting vector by $(-1)^j$ to obtain $y_T$. Here and below $N_{k,c,E}$ is zero for impossible sums and the empty tuple has sum zero.',
        'All coordinate lists are identical. A multiset with multiplicities $n_i$ stands for $s!/\\prod_i n_i!$ ordered selections because permuting equal groups does not change either product. This gives Eq. (31), including the empty-history case.',
        'Replace the last factor by cumulative counts. This multiplies the polynomial by $1/(1-w)$ through the cutoff in the cost variable $w$, so one digit now gives the entire budget sum. Higher powers never affect lower digits. Ordering factors by least nonzero target degree permits stopping once even the least possible sum exceeds the budget.',
        '## 4. Raw histories and the paper’s bound',
        'choices of marked positions and complete target tuples. The factors choose the positions, order the marks and fill the remainder. For any $\\ell$ specified leaves, $\\binom{t-\\ell}{k-\\ell}$ supports contain them. The inclusion–exclusion sum of §3 counts the choices in the matching bucket supplying at least one mark. Subtract that count from $BD$, raise the avoidance count to $r$ and multiply by the displayed multiplicity with sign $(-1)^j$. Divide the sum by $N(BD)^r$. Independence gives the $K$th power of this one-coordinate answer.',
        'With free target supports, choose the $j$ marked leaves among all $t$. Each assignment is a different marked set and is counted once if the remaining sum is feasible. Across $s$ coordinates this yields the ungrouped size in Theorem 2,',
        '|\\mathcal M|=\\left(\\sum_{j=0}^k \\binom tj',
        '  \\sum_{\\substack{0\\le f\\le jc \\\\ 0\\le E-f\\le(k-j)c}} N_{j,c,f}\\right)^s.',
        '**CITED** [Theorem 1 and the full FTS bound, §4.3, PDF pp. 18–20](https://eprint.iacr.org/2026/2374.pdf#page=18), Eqs. (16), (18) and (19), count each occurrence of a chain as a distinct virtual copy. Let $x$ count selected copies and $z$ track their total target depth. Use $[x^k z^E]$ to extract the indicated coefficient and put',
        'G_d(z)=\\sum_{\\ell=0}^d z^\\ell,\\qquad',
        'P(x,z)=\\sum_{e\\in\\mathcal L_{k,c,E}}\\prod_{\\ell=1}^k(1+xG_{e_\\ell}(z)).',
        '\\alpha_C(a)=\\min\\left\\{1,\\frac{[x^k z^E]P(x,z)^a}{\\binom tk N^{a+1}}\\right\\},\\quad',
        '\\alpha_C(0)=0,\\qquad',
        '\\beta_C(r)=\\sum_{a=0}^r\\binom ra B^{-a}(1-B^{-1})^{r-a}\\alpha_C(a).',
        '**PROVED** The same bound covers the raw-history curve by taking unrestricted budgets. To build $P$, [comparisons.py](comparisons.py) extends a historical depth prefix by $d$. Either omit that copy or select it with target depth in $0,\\ldots,d$. Tracking both sums and the number selected counts each choice once. Retain historical sum $E$. In $P=N+(P-N)$, every term of $P-N$ contains $x$, so powers of $P-N$ above $k$ cannot contribute to $[x^k]P^a$. The binomial expansion therefore needs only the first $k$ positive powers for this coefficient.',
        '## 5. Separate counts for two and three histories',
        '**PROVED** For one target leaf let $I_1,I_2$ indicate supply by the respective histories. Multiply $I_1+I_2-I_1I_2$ over leaves and expand. In each term the sets of target leaves $A_1,A_2$ required from the histories have union equal to the target support. Each leaf required from both contributes a minus sign, so the sign is $(-1)^{|A_1\\cap A_2|}$. A nonempty required set forces a bucket match. An empty set leaves all buckets available.',
        'Once the two sizes are fixed, the intersection has size $|A_1|+|A_2|-k$. Permuting target positions maps any such pair to any other. The depth law is invariant under this permutation. Thus the count of depth triples supplying both sets is identical for every such pair of these sizes. [pairs.py](pairs.py) takes each multiset of target depths with its permutation multiplicity and sums over the pairs of masks covering all positions. For each mask pair the two history counts multiply. Dividing the total by',
        '\\binom{k}{|A_1|}\\binom{|A_1|}{|A_1\\cap A_2|}',
        'This yields counts indexed by the costs of the target and both histories, after multiplication by depth and bucket counts and summation with signs. Exchanging the two histories transposes their cost indices. The code therefore keeps one ordering of each unequal pair of subtree lists, doubles its count and averages the resulting array with its transpose. The product over coordinates, summed through $L$ in **each** index, enforces all three tests. Divide by $D^s[W_{s,L}(BN)^s]^2$.',
        '**PROVED** [triples.py](triples.py) first sums over marks locally. For target cost $m$ and three history costs $m_1,m_2,m_3$, the local integer count is',
        '\\sum_T y_T(m)h_T(m_1)h_T(m_2)h_T(m_3).',
        'Expand the cube of the history count in Eq. (31) before summing over coordinates. The three factors correspond to ordered histories, which gives the displayed expression. Convolve these arrays across the block and cap each of the four cost totals at $L$. Divide by $D^s[W_{s,L}(BN)^s]^3$. This check shares the one-coordinate vectors with §3 and reverses the subsequent order of summation.',
        '## 6. Selection and depth on four leaves',
        '**DESIGN** Use one block with $B=1,t=4,k=2,c=1,E=1$. A sibling pair costs one node and any other pair costs two. One chain in each pair opens at depth one and the other at depth zero. Start with block size and budget $s=L=1$.',
        '**CHECKED** [Direct enumeration](enumerate_small.py) counts every ordered sequence of accepted histories through $r=6$ at both single-coordinate budgets. For each sequence it tests all accepted targets together using bit masks. It divides the success count by the number of sequences times the full raw target count. Rejected targets contribute zero. The results agree with inclusion and exclusion. The last column counts labelled virtual copies separately and caps at one.',
        '**PROVED** In the tight case two of the six supports are sibling pairs, so a raw target passes with probability $1/3$. For a passing target, the deeper leaf determines the other leaf. Each accepted history chooses its deeper leaf uniformly among the four leaves. With probability $1/4$ it matches the target’s deeper leaf and therefore supplies the sibling too. Hence $C(r)=(1-(3/4)^r)/3$. Its second difference is $-(3/4)^r/48$, strictly negative at every count.',
        '**CHECKED** The next comparison varies the budget and the number of coordinates. With $s=2,L=3$ at least one support must be a sibling pair. For each restrictive budget, exact coverage is lower than raw coverage at both displayed counts. With no restriction they agree.',
        '**CHECKED** The shared-budget tests run through $r=3$. A second tree with $B=2,t=5,k=2,c=2,E=2$ tests unequal leaf depths and bucket selection through the same count. A separate two-block experiment with $B=1,t=3,k=1,c=E=0$ and single-coordinate budgets one and two checks the product in Eq. (32) against direct enumeration. [The record](selfcheck.out) gives the counts for each single-block experiment.',
        '**DESIGN** The second difference $\\Delta^2 C(r)=C(r+2)-2C(r+1)+C(r)$ compares successive increments. A positive value means strict local convexity, a negative value strict local concavity. In the record, `D2` denotes this difference.',
        '**CHECKED** With $s=1,L=2$, first require an exact depth match on each chain. Allowing forward hashing then adds no single-history matches because the depths have fixed sum. It gives two histories more ways to cover a target together. This raises the second difference at zero visits and makes it negative at one visit.',
        '**NUMERICAL** Keeping forward hashing and tightening the budget reverses both the initial curvature and the change under the draft routing of §9. The fractions are exact. The changes use 220 and 280 decimal digits.',
        '## 7. Published parameters and printed bounds',
        '**CITED** The BPORS-C+BFP settings are from [§5.2, Table 1, PDF p. 28](https://eprint.iacr.org/2026/2374.pdf#page=28) and [§5.3, Table 3, PDF p. 30](https://eprint.iacr.org/2026/2374.pdf#page=30). The signing limit $Q$ is from [§5.1, PDF p. 27](https://eprint.iacr.org/2026/2374.pdf#page=27). The bottom address has $h$ bits. Each final entry pairs the block sizes with their budgets in the printed order.',
        '| Setting | $\\log_2 Q$ | $h$ | $K$ | $b$ | $t$ | $k$ | $c$ | $E$ | $(s_i,L_i)$ |',
        '**CITED** [Sections 3.5 and 4.5, PDF pp. 15 and 26](https://eprint.iacr.org/2026/2374.pdf#page=26) consider $Q$ successful signing operations on fresh, distinct inputs to the joint address and encoding oracle. Pruning depends only on the encoding, so the selected addresses remain independent and uniform. Equation (33) averages the product at a common count,',
        '\\gamma(Q,2^h)=\\sum_{r=0}^Q\\binom Qr 2^{-hr}(1-2^{-h})^{Q-r}\\Gamma_r.',
        '**CITED** Section 5.2, PDF p. 28, says “The column Cover exp. gives the negative base-two logarithm of the computed upper bound on (33).” Section 5.1, PDF p. 27, says “We add this tail probability to the upper bound computed from the terms with $q\\le 200$.” Here $q$ is the paper’s visit count. The added tail is $\\Pr[\\operatorname{Bin}(Q,2^{-h})>200]$, where $\\operatorname{Bin}$ denotes a binomial count.',
        '**NUMERICAL** We recompute the two rightmost columns at 220 and 280 decimal digits. “Bound only” applies Eq. (19) throughout. “Exact then bound” uses the exact block values through the available count, then Eq. (19). Both add the paper’s tail. A larger exponent means a smaller probability bound. At the printed precision, the bound alone matches all three limited-use rows. The mixed calculation matches 256f and gives tighter probability bounds for the other five standard rows.',
        'For the six standard rows the bound alone gives a much smaller exponent than the printed one, and the mixed calculation a slightly larger one. Both are consistent with the printed upper bounds: §5.1, PDF p. 27, says “using exact block values where available” without identifying the blocks and counts, so the printed figures lie between the two recomputations.',
        '**PROVED** [visits.py](visits.py) sums positive binomial tail terms until the next term falls below $10^{-150}$ times the accumulated tail. The ratio of the term at $r+1$ to the one at $r$ is $(Q-r)/((r+1)(2^h-1))$. It decreases with $r$ and the code checks it is below one half at the stopping point. The remaining sum is therefore at most twice the next term. This controls truncation independently of decimal rounding.',
        '## 8. Convexity and concavity',
        '**CHECKED** [The tables](tables.md) show $C(0),\\ldots,C(6)$ and second differences through $r=4$ where available. The exact standard scans reach difference index 16, or 19 for 256f. The limited-use exact scans reach only index zero. All these differences are positive for the published blocks and their products. Raw-history scans reach index 57 and paper bound scans reach index 198. The latter include some sign changes.',
        'Take the largest avoidance probability $\\rho$ over these sets and targets. It satisfies $0<\\rho<1$. An intersection of distinct sets cannot have this maximum size, since equality would force the sets to coincide. The inclusion–exclusion sum for failure therefore gives a positive coefficient of $\\rho^r$ even after averaging over targets. All other nonconstant terms have smaller bases. Taking the second difference of a power multiplies it by the square of one minus its base. Subtracting failure from constant acceptance gives an eventually negative second difference.',
        '**PROVED** For the paper bound, the $a$ histories offer $a$ ways to take all $k$ copies from one history. For each of the $N^a$ assignments of historical depths, the chosen tuple itself works. These choices alone contribute $a/D$ before capping. Thus $\\alpha_C(a)$ eventually equals one. For $B>1$, the finite sum of unsaturated terms in $1-\\beta_C(r)$ is $(1-1/B)^r$ times a polynomial in $r$ with positive leading coefficient. In the expansion of $\\beta_C(r)^K$ the slowest decaying nonconstant term is minus $K$ times this expression. The second difference multiplies its leading coefficient by $(1/B)^2$, preserving the negative sign. All higher powers decay faster. This proves eventual strict concavity without locating the transition.',
        '## 9. The draft routing',
        'The draft changes the visit distribution while keeping the mean and the conditional disclosure law fixed. This calculation uses a different address experiment from §7.',
        '**PROVED** The [second-difference note, §§3–4 and 6](../../../shared-certificate/second-difference/) gives the identity below and proves the [policy weights](../../weights/) $w_r$ are nonnegative. The signed share of a term is its summand divided by the change. For any paper bound row, the change and its shares belong to the bound curve itself. Pointwise domination gives no ordering of second differences.',
        '\\delta=\\sigma_g-\\sigma_i=\\sum_{r\\ge0} w_r\\Delta^2 C(r).',
        '**PROVED** All three curves increase weakly. Additional histories preserve coverage, and additional virtual copies followed by additional bucket trials preserve the bound. The second difference is the difference of two nonnegative increments, so $|\\Delta^2 C(r)|\\le C(r+2)\\le U(r+2)$. This uses the level of the upper curve, without differencing it.',
        'Let $M$ be the last visit count used. The independent sum runs through $M$ and the weighted change through $M-2$. For the probability generating functions $\\Phi_i(z)=\\mathbb E_i[z^R]$ and $\\Phi_g(z)=\\mathbb E_g[z^R]$, use $T_*=\\max(\\Phi_i(512),\\Phi_g(512))/512^{60}$. By the note, §4, this bounds each visit tail from 60 and the weight tail from 58. The absolute remainders are at most',
        '\\varepsilon_i=T_*+\\sum_{r=M+1}^{59}P_i(r)U(r),\\qquad',
        '\\varepsilon_\\delta=T_*+\\sum_{r=M-1}^{57}w_r U(r+2).',
        '**NUMERICAL** [visits.py](visits.py) evaluates the draft law at 220 and 280 decimal digits. The record abbreviates probability generating function as `PGF`.',
        'The standard exact FTS rows follow. The last column is the larger of the two absolute remainder bounds. The log ratio uses the base-two logarithm of one plus the retained change divided by the retained independent sum. For every complete row, including the comparison curves, each separate bound is below $10^{-6}$ times the magnitude of its retained sum. The bounds address truncation only.',
        '| Setting | $M$ | $\\sigma_i$ | $\\sigma_g-\\sigma_i$ | $\\log_2(\\sigma_g/\\sigma_i)$ | Remainder at most |',
        '**CHECKED** Every published block and FTS has lower exact coverage than raw-history coverage at $r=2$ and wherever both are available at $r=3$. [The record](selfcheck.out) gives every exact-to-raw ratio. The following examples use whole signatures and round the factors from fractions.',
        '**NUMERICAL** [The tables](tables.md) give the sums and the individual signed shares at $r=0,1,2,3$. The overview combines these shares. [summary.json](summary.json) contains the complete rows with separate remainder estimates.',
        '## 10. Limited-use intervals',
        '| Setting | $C(1)$ | $C(2)$ | $\\Delta^2 C(0)$ | Requirement sets |',
        '**PROVED** For each $r>2$, the unknown $C(r)$ lies in $[C(2),U(r)]$. For the direct difference, use the known terms through two visits, then multiply this interval by $P_g(r)-P_i(r)$ at each count through 59. Reverse the endpoints when the multiplier is negative. Add $[-T_*,T_*]$ for the remaining difference because each nonnegative omitted expectation is at most $T_*$. Intersect with',
        '[w_0\\Delta^2 C(0)-\\varepsilon_\\delta,\\ w_0\\Delta^2 C(0)+\\varepsilon_\\delta].',
        'Call the endpoints $\\delta_-,\\delta_+$. Let $\\widehat{\\sigma}_i$ be the retained independent sum. When $\\delta_->0$, the log ratio increases with the change and decreases with independent coverage. Its interval is therefore',
        '\\left[\\log_2\\left(1+\\frac{\\delta_-}{\\widehat{\\sigma}_i+\\varepsilon_i}\\right),',
        '      \\log_2\\left(1+\\frac{\\delta_+}{\\widehat{\\sigma}_i}\\right)\\right].',
        '**PROVED** At index one, the second difference is at least $C(1)-C(2)$ because the next increment is nonnegative. At later indices it is at least $C(2)-U(r+1)$. In both cases it is at most $U(r+2)-C(2)$. Multiply by $w_r$ and divide by the positive change interval to bound a signed share. The known first summand uses both change endpoints. For a range straddling zero, dividing both extremes by $\\delta_-$ suffices.',
        'The combined share through index three equals one minus the sum of the later shares. By §9, the combined share differs from one by at most',
        '\\frac{T_*+\\sum_{r=4}^{57} w_r U(r+2)}{\\delta_-}.',
        '**NUMERICAL** At 220 and 280 digits the intersection gives the following change intervals. The initial contribution is only the $r=0$ term. Each remainder bound exceeds $10^{-6}$ of its retained magnitude. The displayed endpoints round outward. The calculation does not certify the underlying decimal arithmetic.',
        '[partial.json](partial.json) gives the known fractions and the numerical ranges for missing values, differences, changes, log ratios and shares. Its upper endpoints for missing coverage pair with the common lower value $C(2)$.',
        '**OPEN** Extending the two-history expansion in §5 to three histories would require seven nonempty choices of suppliers per leaf and four budgets. The larger counts and the exact curvature beyond the published scans remain unresolved here. The routing comparison also assumes the disclosure law at fixed count is unchanged. It does not cover primitive security, counter exhaustion or the rest of a signature reduction.',
        '## 11. Reproducing the calculations',
        'The routine check combines exhaustive small experiments, cross-checks of the large counts and two evaluations of the routing laws. On the four-leaf tree with $L=2$ it also hides all exact values beyond two visits and checks that the resulting intervals contain the known results. For the limited-use curves it compares the displayed ceilings with the underlying fractions. The full standard block sums can also be regenerated separately.',
        '**DESIGN** Use Python 3.9 or later with assertions enabled. Run `python3 -B check.py` to print [the record](selfcheck.out). Run `python3 -B check.py --verify` to compare it, both JSON files, [the tables](tables.md) and all numbered lines and record excerpts on [the main page](README.md) and this page. Both decimal precisions must give the same reported results. A successful comparison ends with `OK. The record and the page match the run.`',
        '**CHECKED** [long.py](long.py) computes unnormalised integer success counts with the target buckets fixed. The routine check recounts the terms by minimum cost and recomputes the entire single-coordinate sum. For each standard block it compares the saved counts at $r=0,1,2,3$ with the empty case, the single-match formula, the two-history count and the separate product of cost arrays. Higher counts use [the saved integers](blocks.jsonl).',
        '**DESIGN** Run `python3 -B long.py` to print the full block file in order. To rerun a single block, supply its identifier, for example `python3 -B long.py 192s.2.9`.',
        '**NUMERICAL** The recorded block runs took about 76 minutes summed over individual elapsed times. The longest took about 20 minutes. Several ran concurrently.',
    ),
}


def compare(outputs, groups, quotes):
    errors = []
    for name, expected in outputs.items():
        path = HERE / name
        if not path.is_file():
            errors.append('missing ' + name)
        elif path.read_text(encoding='utf-8') != expected:
            errors.append(name + ' differs from this run')

    printed = set(outputs['selfcheck.out'].splitlines())
    excerpt = re.compile(r'^```text\n(.*?)^```$', flags=re.S | re.M)
    for name, sections in groups.items():
        path = HERE / name
        if not path.is_file():
            errors.append('missing ' + name)
            continue
        page = page_text(path.read_text(encoding='utf-8'))
        quoted = [line for block in excerpt.findall(page) for line in block.splitlines()]
        for line in quoted:
            if line not in printed:
                errors.append(f'{name} has an unmatched excerpt {line!r}')
        if Counter(quoted) != Counter(quotes[name]):
            errors.append(f'{name} has missing or unexpected record excerpts')
        prose = excerpt.sub('', page)
        observed = Counter(line for line in prose.splitlines() if re.search('[0-9]', line))
        expected = Counter(FIXED_LINES[name])
        for items in sections.values():
            expected.update(items)
        for line in (observed - expected).elements():
            errors.append(f'{name} has an unexpected numbered line {line!r}')
        for line in (expected - observed).elements():
            errors.append(f'{name} is missing the numbered line {line!r}')
        if observed == expected and Counter(quoted) == Counter(quotes[name]):
            print(f'{name} matches {len(quoted)} record excerpts and {sum(expected.values())} numbered lines.')
    if errors:
        print('\n'.join(errors))
        return 1
    print('OK. The record and the page match the run.')
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    outputs, groups, quotes = run()
    if args.verify:
        return compare(outputs, groups, quotes)
    sys.stdout.write(outputs['selfcheck.out'])
    return 0


if __name__ == '__main__':
    sys.exit(main())
