"""Construct the reported curves and compare the saved large sums with smaller counts."""
import json
from collections import Counter
from dataclasses import asdict, dataclass
from fractions import Fraction as F
from itertools import combinations_with_replacement, groupby, product
from math import comb, prod
from pathlib import Path

from comparisons import bound_curve, raw_curve
from counts import coordinate_terms, support_total, supports
from enumerate_small import TOY
from exact import block_curve, normalize, signed_parts
from long import jobs
from pairs import coordinate_pairs, pair_block
from parameters import PUBLISHED, depth_count
from triples import tensor, triple_block
from visits import DEG, PAPER_END, dec, fmt, paper, routing, twice, upper

HERE = Path(__file__).resolve().parent
EXACT, RAW, BOUND = 'exact', 'raw histories', 'paper bound'
TOY_SOURCE = 'Design here, using Wang et al., ePrint 2026/2374, §4.4, PDF pp. 21–24'


def multiset_count(p, s, L, parts):
    """Count terms skipped or visited by the long loop without iterating those terms."""
    slack = L - s * supports(p.t, p.k)[0][0]
    return sum(prod(comb(parts[m] + n - 1, n) for m, n in Counter(costs).items())
               for costs in combinations_with_replacement(parts, s) if sum(costs) <= slack)


def family(p):
    """Number of possible one-coordinate T in Eq. (31), without grouping."""
    return sum(comb(p.t, j) * depth_count(j, p.c, f) for j in range(p.k + 1)
               for f in range(max(0, p.E - (p.k - j)*p.c), min(j*p.c, p.E)+1))


def load_large():
    data = [json.loads(line) for line in (HERE / 'blocks.jsonl').read_text().splitlines()]
    assert [r['block'] for r in data] == [name for name, *_ in jobs()]
    return {r['block']: r for r in data}


def counts_for(row, saved):
    p = row.child
    cube = coordinate_pairs(p)
    assert sum(cube.values()) == raw_curve(p, DEG - 1)[2] * p.D**3 * p.B**2
    result, jobsizes = {}, {}
    if row.logQ == 64:
        terms = coordinate_terms(p)
        parts = Counter(m for m, *_ in signed_parts(terms))
        three = tensor(terms)
    for s, L in dict.fromkeys(row.blocks):
        pair = pair_block(p, s, L, cube)
        short = [F(0), F(1, (p.B*p.D)**s), pair]
        if row.logQ == 64:
            label = f'{row.name}.{s}.{L}'
            obj = saved[label]
            values = normalize(p, s, L, obj['successes'])
            assert values[:3] == short
            assert values[3] == triple_block(p, s, L, three)
            assert len(values) == (22 if row.name == '256f' else 19)
            assert obj['terms'] == multiset_count(p, s, L, parts)
            if s == 1:
                assert values == block_curve(p, s, L, len(values)-1)
            jobsizes[label] = obj['terms']
        else:
            values = short
        result[s, L] = values
    return result, jobsizes


def signs(C, forever=False):
    def sign(r):
        x = routing.second(C, r)
        return '+' if x > 0 else '-' if x < 0 else '0'
    groups = [(v, list(g)) for v, g in groupby(range(len(C)-2), key=sign)]
    return ', '.join(f'{v} {a[0]}..' + ('inf' if forever and a[-1] == len(C)-3 else str(a[-1]))
                     for v, a in groups)


def toy_tail(s, L, C):
    """A direct sum over coordinate types proves strict concavity past the scan."""
    parts = coordinate_terms(TOY)
    slack = L - s * supports(TOY.t, TOY.k)[0][0]
    H = support_total(TOY, s, L) * (TOY.N*TOY.B)**s
    spectrum = Counter()
    for terms in product(parts.items(), repeat=s):
        def value(side):
            return sum(prod(terms[i][side][a] for i, a in enumerate(costs))
                       for costs in product(range(2), repeat=s) if sum(costs) <= slack)
        spectrum[value(0)] += value(1)
    for r, v in enumerate(C[:7]):
        assert sum(w * a**r for a, w in spectrum.items()) == v * TOY.D**s * H**r
    top = max(a for a, w in spectrum.items() if a < H and w)
    r = len(C)-3
    assert -spectrum[top] * (H-top)**2 * top**r > sum(
        w * (H-a)**2 * a**r for a, w in spectrum.items() if w > 0)


@dataclass
class Record:
    name: str
    p: object
    blocks: tuple
    source: str
    scope: str
    kind: str
    C: list
    caps: list
    forever: bool = False

    @property
    def K(self):
        return sum(s for s, L in self.blocks)

    def numbers(self, law):
        metrics = law.evaluate(self.C, self.caps)
        param = dict(setting=self.name, scope=self.scope, **asdict(self.p), K=self.K, blocks=self.blocks)
        results = dict(scheme='BPORS-C+BFP', parameters=param, source=self.source, curve=self.kind,
                       C=[fmt(dec(x)) for x in self.C[:7]],
                       second=[fmt(dec(routing.second(self.C, j))) for j in range(min(len(self.C)-2, 5))],
                       signs=signs(self.C, self.forever), routing='draft', **metrics, status='NUMERICAL')
        if len(self.C) == 3:
            results.update(status='OPEN', known_fractions=list(map(str, self.C)),
                           C_upper=[upper(dec(x)) for x in self.caps[3:7]],
                           requirement_sets=str(family(self.p)**self.K))
        return results


def triplet(name, p, blocks, source, scope, C, toy=False):
    K = sum(s for s, L in blocks)
    raw = [x**K for x in raw_curve(p, DEG-1)]
    bound = [x**K for x in bound_curve(p, PAPER_END)]
    if toy:
        s, L = blocks[0]
        toy_tail(s, L, C)
        toy_tail(s, 2*s, raw)
        assert bound[3] == 1
    for kind, curve in ((EXACT, C), (RAW, raw), (BOUND, bound)):
        assert curve[0] == 0 and curve[1] == F(1, (p.B*p.D)**K)
        assert all(0 <= a <= b <= 1 for a, b in zip(curve, curve[1:]))
        assert all(x <= b for x, b in zip(curve, bound))
        yield Record(name, p, blocks, source, scope, kind, curve, bound, toy)


def build(saved):
    records, sizes, paper_rows = [], {}, []
    for s in (1, 2):
        for L in range(s, 2*s+1):
            C = block_curve(TOY, s, L, DEG-1)
            records.extend(triplet(f'toy-{s}-{L}', TOY, ((s, L),), TOY_SOURCE, 'block = FTS', C, True))
    for row in PUBLISHED:
        blocks, counts = counts_for(row, saved)
        sizes.update(counts)
        p = row.child
        tau = prod(F(support_total(p, s, L), comb(p.t, p.k)**s) for s, L in row.blocks)
        if len(row.blocks) > 1:
            for pair, curve in blocks.items():
                records.extend(triplet(row.name, p, (pair,), row.source, 'block', curve))
        end = min(map(len, blocks.values()))
        C = [prod(blocks[z][r] for z in row.blocks) for r in range(end)]
        scope = 'FTS' if len(row.blocks) > 1 else 'block = FTS'
        records.extend(triplet(row.name, p, row.blocks, row.source, scope, C))
        paper_rows.append((row, blocks, tau))
    return records, sizes, paper_rows


def evaluate(records, paper_rows):
    def run(law):
        rows = [record.numbers(law) for record in records]
        comparison = []
        for row, blocks, tau in paper_rows:
            printed = dec(tau)
            simple, mixed = paper(row, blocks, bound_curve(row.child, PAPER_END))
            comparison.append((row.name, row.tau, fmt(printed, 9), row.exponent, simple, mixed))
        return rows, comparison, fmt(law.tail)
    return twice(run)
