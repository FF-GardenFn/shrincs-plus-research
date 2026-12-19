"""Bounds and finite generating functions. Integer parameters, exact loss factors."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise SystemExit("Assertions must be enabled")

N, H, BITS, SIZE, HEIGHT, TREES = 2**40, 45, 9, 20, 13, 10
KEYS, Q, ETA = 2**128, 2**64, F(1, 2**54)
SLACK, TAIL_BITS = 2**35, 512
PRECISIONS = (140, 210)
LOSS_BITS, AGREEMENT = 48, 70


def falling(n, j):
    ans = 1
    for i in range(j):
        ans *= n - i
    return ans


def donors(d, q, z):
    return sum(comb(d, j) * falling(q, j) * z**j for j in range(min(d, q) + 1))


def factors(keys, n, q, prefixes, alpha, eta, d):
    s = F(1, prefixes)
    rho = s * alpha
    assert 0 < rho <= 1 and 0 <= eta < 1
    if rho == 1:
        eta = F(0)
    lower = keys * rho * (1 - eta)
    theta = min(F(1), keys * rho * (1 + eta) / max(1, keys - n - q))
    lam = min(F(1), s * (1 + eta) / (1 - eta))
    upper = theta / rho * (lam / s)**d * donors(d, q, theta / lower)
    retain = max(F(0), 1 - F(n + q) / lower)
    floor = ((1 - eta) / (1 + eta) * retain)**d
    return lower, theta, lam, upper, floor


def tail_exponents(keys, rho, eta, steps, successes):
    mu = steps * rho * (1 - eta)
    assert mu >= successes
    return keys * rho * eta**2 // 3, (mu - successes)**2 // (2 * mu)


def row_risk(keys, rho, eta, prefixes, rows, bits):
    """Check the row union bound against 2^(-bits) without huge powers."""
    if rho == 1:
        return True
    return keys * rho * eta**2 // 3 >= bits + (2 * prefixes * rows - 1).bit_length()


def pgf(z, p, s, blocks):
    # (size, multiplicity) describes any partition, including a last partial group.
    value = 1
    for size, count in blocks:
        value *= (1 + s * ((1 + p / s * (z - 1))**size - 1))**count
    return value


def fors(p, s, blocks, miss, k):
    return sum((-1)**j * comb(k, j) * pgf(miss**j, p, s, blocks)
               for j in range(k + 1))


def dec(x):
    return Decimal(x.numerator) / x.denominator


def reference(precision):
    groups, last = divmod(N, SIZE)
    leaders = groups + int(bool(last))
    followers = N - leaders
    prefixes = 2**BITS
    ideal = leaders + prefixes * followers
    cap = ideal + SLACK
    rho = F(1, prefixes)
    row_exp, time_exp = tail_exponents(KEYS, rho, ETA, cap - leaders, followers)
    assert row_risk(KEYS, rho, ETA, prefixes, N + Q + 1, TAIL_BITS)
    assert time_exp >= TAIL_BITS
    _, _, _, upper, floor = factors(KEYS, N, Q, prefixes, 1, ETA, TREES)
    bad = F(1, 2**TAIL_BITS)
    trial_factor = donors(TREES, Q, F(1, KEYS))
    tolerance = F(1, 2**LOSS_BITS)
    assert 1 <= upper < 1 + tolerance
    assert 1 - tolerance < floor * (1 - bad) <= 1
    assert 1 <= trial_factor < 1 + tolerance
    with localcontext() as ctx:
        ctx.prec = precision
        p = Decimal(1) / 2**H
        miss = 1 - Decimal(1) / 2**HEIGHT
        shared = fors(p, dec(rho), [(SIZE, groups), (last, 1)], miss, TREES)

        def ordinary(slots):
            return fors(p, Decimal(1), [(1, slots)], miss, TREES)

        independent = ordinary(N)
        at_mean = ordinary(ideal)
        all_trials = ordinary(cap)
        direct = dec(bad) + (Q + 1) * dec(upper) * shared
        reduction = 2 * dec(bad) + (Q + 1 + cap) * dec(trial_factor) * all_trials
        assert 0 < direct < reduction < 1
        metrics = dict(independent=independent, grouped=shared, mean_trials=at_mean,
                       capped_trials=all_trials, direct=direct, reduction=reduction)
        log2 = Decimal(2).ln()
        bits = {k: -v.ln() / log2 for k, v in metrics.items()}
        extras = dict(mean_gap=bits['grouped'] - bits['mean_trials'],
                      cap_gap=bits['grouped'] - bits['capped_trials'],
                      saving=bits['direct'] - bits['reduction'], ratio=reduction / direct)
    integers = (groups, last, leaders, followers, ideal, cap, row_exp, time_exp)
    return integers, metrics, bits, extras


def compare():
    lo, hi = (reference(prec) for prec in PRECISIONS)
    assert lo[0] == hi[0]
    with localcontext() as ctx:
        ctx.prec = PRECISIONS[-1]
        for first, second in zip(lo[1:], hi[1:]):
            assert first.keys() == second.keys()
            for key, x in first.items():
                assert abs(x - second[key]) < Decimal(10)**(-AGREEMENT) * abs(second[key])
    return hi
