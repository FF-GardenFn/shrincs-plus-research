"""Decimal evaluation of the two routing laws and the paper's independent law."""
import sys
from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
from math import prod
from pathlib import Path

# Support the standalone delivery as well as the repository layout.
if Path(__file__).resolve().parent.name == 'out':
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'inputs'))
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import routing

DRAFT = (2**40, 45, 9, 20)
PRECISIONS = (220, 280)
DEG = 60
PAPER_END = 200


def dec(x):
    return D(x.numerator) / x.denominator


def fmt(x, digits=15):
    if not x:
        return '0'
    return format(x, f'.{digits-1}e')


def endpoint(x, direction, digits=15):
    """Round the displayed endpoint outwards. The calculation itself is numerical."""
    with localcontext() as ctx:
        ctx.rounding = direction
        return fmt(x, digits)


def upper(x):
    return endpoint(x, ROUND_CEILING)


def interval(lo, hi, digits=15):
    assert lo <= hi
    return [endpoint(lo, ROUND_FLOOR, digits), endpoint(hi, ROUND_CEILING, digits)]


def logs(x):
    return x.ln() / D(2).ln()


class Draft:
    def __init__(self):
        assert routing.DEG == DEG
        self.pi, self.pg, self.w = routing.laws(*DRAFT)
        self.tail = routing.tail(*DRAFT)
        assert min(self.w) > 0
        assert abs(sum(self.w) / routing.pair_mass(*DRAFT) - 1) < D('1e-110')
        assert abs(sum(self.pi) - 1) < D('1e-150')
        assert abs(sum(self.pg) - 1) < D('1e-150')

    def evaluate(self, curve, caps):
        """Report the two specified truncated sums and an absolute error for each."""
        C = [dec(x) for x in curve[:DEG]]
        m = len(C) - 1
        U = [dec(x) for x in caps[:DEG]]
        assert len(U) == DEG and all(0 <= c <= u <= 1 for c, u in zip(C, U))
        si = routing.coverage(self.pi, C)
        sg = routing.coverage(self.pg, C)
        change = routing.change(self.w, C)
        terms = [self.w[j] * routing.second(C, j) for j in range(m - 1)]
        assert abs(sum(terms) - change) <= D('1e-180') * abs(change)
        # C(u) <= U(u). Monotonicity gives |second(C,r)| <= C(r+2).
        ri = self.tail + sum(self.pi[j] * U[j] for j in range(m+1, DEG))
        rg = self.tail + sum(self.pg[j] * U[j] for j in range(m+1, DEG))
        rd = self.tail + sum(self.w[j] * U[j+2] for j in range(m-1, DEG-2))
        assert abs(sg - si - change) <= ri + rg + rd + si * D('1e-180')
        if m == 2:
            # Direct signed difference gives a second enclosure for a short curve.
            low, high = sg - si - self.tail, sg - si + self.tail
            for j in range(m+1, DEG):
                d = self.pg[j] - self.pi[j]
                low += d * (C[m] if d >= 0 else U[j])
                high += d * (U[j] if d >= 0 else C[m])
            low, high = max(low, change-rd), min(high, change+rd)
            assert 0 < low <= high
            differences = []
            shares = [interval(change/high, change/low)]
            for j in range(1, 5):
                # Each difference of successive increments is between
                # minus the first increment and the second increment.
                left = C[1] - C[2] if j == 1 else C[2] - U[j+1]
                right = U[j+2] - C[2]
                differences.append(interval(left, right))
                if j <= 3:
                    shares.append(interval(self.w[j]*left/low, self.w[j]*right/low))
            # The first four shares sum to one minus the *same* remaining sum
            # divided by the full change. This keeps their cancellation.
            after_four = self.tail + sum(self.w[j] * U[j+2] for j in range(4, DEG-2))
            return dict(sigma_i_prefix=fmt(si), sigma_i_remainder=upper(ri),
                        change_prefix=fmt(change), change_remainder=upper(rd),
                        change_range=interval(low, high),
                        log2_ratio_range=interval(logs(1+low/(si+ri)), logs(1+high/si)),
                        first_four_range=interval(1-after_four/low, 1+after_four/low),
                        share_ranges=shares, second_ranges=differences)
        assert ri < si * D('1e-6') and rd < abs(change) * D('1e-6')
        return dict(sigma_i=fmt(si), change=fmt(change), log2_ratio=fmt(logs(1 + change/si)),
                    shares=[fmt(x/change) for x in terms[:4]],
                    remainder_bound=upper(max(ri, rd)), sigma_i_remainder=upper(ri),
                    change_remainder=upper(rd), through=m)


def paper(row, exact, beta):
    """§5.1 upper bounds, with a common bottom-key count for every block."""
    N, p = 2**row.logQ, D(2)**-row.h
    mass = (1 - p)**N
    simple = mixed = D(0)
    for r in range(PAPER_END + 1):
        b = dec(beta[r])
        simple += mass * b**row.K
        mixed += mass * prod(dec(exact[z][r]) if r < len(exact[z]) else b**z[0] for z in row.blocks)
        mass *= (N-r)*p/((r+1)*(1-p))
    # Start the positive tail at 201. Avoid subtracting a CDF near one.
    tail = D(0)
    r = PAPER_END + 1
    while mass and (not tail or mass > tail * D('1e-150')):
        tail += mass
        mass *= (N-r)*p/((r+1)*(1-p))
        r += 1
    assert (N-r)*p/((r+1)*(1-p)) < D('0.1')
    tail += 2 * mass  # upper bound on the tiny unevaluated geometric remainder
    assert 0 < mixed <= simple * (1 + D('1e-150'))
    return tuple(f'{-logs(v+tail):.9f}' for v in (simple, mixed))


def twice(function):
    """Recompute all decimal outputs, including routing.py's internal arithmetic."""
    saved = routing.PREC
    values = []
    try:
        for digits in PRECISIONS:
            with localcontext() as ctx:
                ctx.prec = routing.PREC = digits
                values.append(function(Draft()))
    finally:
        routing.PREC = saved
    assert values[0] == values[1], 'printed decimal results differ between precisions'
    return values[1]
