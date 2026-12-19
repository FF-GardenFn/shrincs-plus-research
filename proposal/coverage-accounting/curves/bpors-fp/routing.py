"""Visit laws and weights for prefix sharing in fixed groups. Standard library only, Python 3.9 or later.

N signatures under one key each land on one of 2^h addresses. R is the number of them that land on a fixed
target address.

  independent routing   every signature has its own uniform address: R ~ Bin(N, 2^-h).
  fixed groups          N is cut in advance into groups of c signatures and one last group with the remainder.
                        The members of a group share one uniform b-bit prefix and have independent uniform
                        suffixes. Every address is still uniform and the mean of R is unchanged.

With G_i and G_g the two probability generating functions of R, the weights are the coefficients of

    W(z) = (G_g(z) - G_i(z)) / (1 - z)^2 = sum_r w_r z^r,

and for any curve C the change of sum_r P[R = r] C(r) from independent routing to fixed groups is
sum_r w_r (C(r+2) - 2 C(r+1) + C(r)).

    laws(N, h, b, c)        -> (P_i, P_g, w)   the first DEG coefficients of both laws, the first DEG - 2 weights
    pair_mass(N, h, b, c)   -> W(1) = p^2 (2^b - 1) (number of pairs inside one group)
    second(C, r)            -> C[r+2] - 2 C[r+1] + C[r]
    coverage(P, C)          -> sum_r P[r] C[r]  over the coefficients held
    change(w, C)            -> sum_r w[r] second(C, r)
    tail(N, h, b, c)        -> an upper bound on P_g[R >= DEG] and on P_i[R >= DEG]

All values are Decimals at PREC digits. The series are truncated at DEG terms; at a mean of 1/32 visits the mass
beyond 60 terms is below 1e-150 (tail() gives the bound for the parameters used).
"""
from decimal import Decimal as Dec, localcontext
from math import comb

PREC = 220
DEG = 60


def _series_power(base, n):
    """base(z)^n modulo z^DEG, through the logarithm. base[0] must be positive."""
    u = [x / base[0] for x in base] + [Dec(0)] * DEG
    log = [Dec(0)] * DEG
    for m in range(1, DEG):
        log[m] = (m * u[m] - sum(j * log[j] * u[m - j] for j in range(1, m))) / m
    log = [n * x for x in log]
    exp = [Dec(1)] + [Dec(0)] * (DEG - 1)
    for m in range(1, DEG):
        exp[m] = sum(j * log[j] * exp[m - j] for j in range(1, m + 1)) / m
    scale = base[0] ** n
    return [scale * x for x in exp]


def _times(a, b):
    """a(z) b(z) modulo z^DEG."""
    return [sum(a[r - j] * b[j] for j in range(min(r, len(b) - 1) + 1) if r - j < len(a)) for r in range(DEG)]


def _pow(x, n):
    return Dec(1) if n == 0 else x ** n


def _one_group(c, h, b):
    q = Dec(2) ** -(h - b)
    law = [Dec(2) ** -b * comb(c, j) * _pow(q, j) * _pow(1 - q, c - j) for j in range(c + 1)]
    law[0] += 1 - Dec(2) ** -b
    return law


def _one_plain(c, h):
    p = Dec(2) ** -h
    return [comb(c, j) * _pow(p, j) * _pow(1 - p, c - j) for j in range(c + 1)]


def laws(N, h, b, c):
    """(P_i, P_g, w) for N signatures, 2^h addresses, a shared prefix of b bits, groups of c."""
    assert 1 <= h and 0 <= b <= h and c >= 1 and N >= 2     # h = 0 (one address) is outside the series method
    with localcontext() as ctx:
        ctx.prec = PREC
        groups, rem = divmod(N, c)
        P_g = _series_power(_one_group(c, h, b), groups)
        P_i = _series_power(_one_plain(c, h), groups)
        if rem:
            P_g = _times(P_g, _one_group(rem, h, b))
            P_i = _times(P_i, _one_plain(rem, h))
        d = [g - i for g, i in zip(P_g, P_i)]
        w = [sum((r - s + 1) * d[s] for s in range(r + 1)) for r in range(DEG - 2)]
        return P_i, P_g, w


def pair_mass(N, h, b, c):
    with localcontext() as ctx:
        ctx.prec = PREC
        groups, rem = divmod(N, c)
        return Dec(2) ** (-2 * h) * (2 ** b - 1) * (groups * comb(c, 2) + comb(rem, 2))


def second(C, r):
    return C[r + 2] - 2 * C[r + 1] + C[r]


def coverage(P, C):
    with localcontext() as ctx:
        ctx.prec = PREC
        return sum(x * Dec(y) for x, y in zip(P, C))


def change(w, C):
    with localcontext() as ctx:
        ctx.prec = PREC
        return sum(x * (Dec(C[r + 2]) - 2 * Dec(C[r + 1]) + Dec(C[r])) for r, x in enumerate(w) if r + 2 < len(C))


def tail(N, h, b, c, x=512):
    """P[R >= DEG] <= G(x) / x^DEG for x >= 1, for both laws (the larger of the two bounds)."""
    with localcontext() as ctx:
        ctx.prec = PREC
        groups, rem = divmod(N, c)
        p, s, q = Dec(2) ** -h, Dec(2) ** -b, Dec(2) ** -(h - b)

        def block(size):
            return 1 - s + s * (1 - q + q * x) ** size

        grouped = block(c) ** groups * block(rem)
        plain = (1 - p + p * x) ** N
        return max(grouped, plain) / Dec(x) ** DEG


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    # The draft's routing with the FORS curve of the note: the change must be the note's 1.011755082730e-47.
    N, h, b, c, a, k = 2 ** 40, 45, 9, 20, 13, 10
    P_i, P_g, w = laws(N, h, b, c)
    with localcontext() as ctx:
        ctx.prec = PREC
        C = [(1 - (1 - Dec(2) ** -a) ** r) ** k for r in range(DEG + 2)]
        delta = change(w, C)
        assert abs(delta / Dec("1.011755082730E-47") - 1) < Dec("1e-12"), delta
        assert abs(sum(w) / pair_mass(N, h, b, c) - 1) < Dec("1e-40")
        assert abs(sum(P_i) - 1) < Dec("1e-100") and abs(sum(P_g) - 1) < Dec("1e-100")
        assert abs(coverage(P_g, C) - coverage(P_i, C) - delta) < Dec("1e-150")
        print(f"draft routing, FORS a {a} k {k}: coverage {coverage(P_i, C):.12E}, change {delta:.12E}, "
              f"pair mass {pair_mass(N, h, b, c):.12E}, tail bound {tail(N, h, b, c):.2E}")
        print("OK")
