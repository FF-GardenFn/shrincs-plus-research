"""Readable tables generated from the very same records as the JSON files."""
from decimal import Decimal as D
from itertools import groupby

from curves import BOUND, EXACT, RAW
from visits import fmt


def label(row):
    p = row['parameters']
    if p['scope'] == 'block':
        s, L = p['blocks'][0]
        return f"{p['setting']} block ({s}, {L})"
    return p['setting'] + ' ' + p['scope']


def small(v, digits=7):
    return fmt(D(v), digits)


def tab(row):
    return '| ' + ' | '.join(map(str, row)) + ' |'


def table(headers, rows):
    return [tab(headers), tab(['---'] * len(headers)), *(tab(row) for row in rows), '']


def fixed(r):
    return [r['curve'], *(small(x) for x in r['C']), *(['open'] * (7-len(r['C'])))]


def differences(r):
    return [r['curve'], *(small(x) for x in r['second']), *(['open'] * (5-len(r['second']))), r['signs']]


def policy(r):
    return [r['curve'], r['through'], small(r['sigma_i'], 10), small(r['change'], 10),
            small(r['log2_ratio'], 10), r['remainder_bound']]


def share(r):
    return [r['curve'], *(small(x, 8) for x in r['shares'])]


def limits(pair):
    return '[' + ', '.join(pair) + ']'


def detail(rows):
    lines = [
        '# Coverage and routing by parameter set', '',
        'Each section compares the exact curve, raw histories and the paper’s bound curve. '
        'A few-time signature (FTS) can have several pruning blocks. A pair $(s,L)$ gives '
        'the number of coordinates and the budget of one distinct block. '
        'See [the experiment](DETAILS.md#1-the-experiment-at-one-key), '
        '[the small examples](DETAILS.md#6-selection-and-depth-on-four-leaves) and '
        '[the settings](DETAILS.md#7-published-parameters-and-printed-bounds).', '',
        '**CHECKED** For each curve the first tables give coverage $C(r)$ at $r$ visits, '
        'then the second differences $\\Delta^2 C(r)$ and their signs. Values are rounded from fractions. '
        'Ranges are inclusive. A plus means strict convexity, a minus strict concavity and zero a locally '
        'affine curve. Only the small examples have signs through infinity (`inf`).', '',
        '**NUMERICAL** The [draft routing](DETAILS.md#9-the-draft-routing) uses 220 and 280 decimal digits. '
        'For each complete row $M$ is the last visit count used. The next columns give independent coverage '
        '$\\sigma_i$, the grouped change $\\sigma_g-\\sigma_i$ through index $M-2$, '
        '$\\log_2(\\sigma_g/\\sigma_i)$ and an absolute truncation bound for either sum. '
        'Each share is a signed fraction of that row’s change. A paper bound row always gives the bound '
        'curve’s own change and shares. [The summary](summary.json) gives more digits.', '',
    ]
    for name, group in groupby(rows, label):
        triplet = list(group)
        assert [v['curve'] for v in triplet] == [EXACT, RAW, BOUND]
        exact, raw, bound = triplet
        lines.extend([f'## {name}', ''])
        lines.extend(table(['Curve'] + [f'$C({j})$' for j in range(7)], map(fixed, triplet)))
        lines.extend(table(['Curve'] + [f'$\\Delta^2C({j})$' for j in range(5)] + ['Signs'], map(differences, triplet)))
        usable = [r for r in triplet if r['status'] != 'OPEN']
        lines.extend(table(['Curve', '$M$', '$\\sigma_i$', 'Change', 'Log ratio', 'Remainder at most'], map(policy, usable)))
        lines.extend(table(['Curve'] + [f'Share at {j}' for j in range(4)], map(share, usable)))
        if exact['status'] == 'OPEN':
            lines.extend([
                '**OPEN** Exact counts stop at two visits. The preceding routing tables cover the two '
                'comparison curves.', '',
                '**NUMERICAL** For the exact curve, the [missing-term bounds](DETAILS.md#10-limited-use-intervals) '
                'give the following ranges. [Partial results](partial.json) include the known fractions.', '',
            ])
            lines.extend(table(['Curve', 'Change interval', 'Log ratio interval'],
                               [['exact', limits(exact['change_range']), limits(exact['log2_ratio_range'])]]))
            lines.extend(table(['Index', 'Signed share interval'],
                               [[j, limits(bounds)] for j, bounds in enumerate(exact['share_ranges'])]))
    return '\n'.join(lines)


def factors(records):
    for a, b, c in zip(records[::3], records[1::3], records[2::3]):
        assert (a.kind, b.kind, c.kind) == (EXACT, RAW, BOUND)
        yield a, [a.C[r] / b.C[r] for r in (2, 3) if r < len(a.C)]

