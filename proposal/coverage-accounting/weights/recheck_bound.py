"""A second check of statement B, written from the page's definitions and sharing no code with check.py.

For every partition of 2 to 10 signatures into groups with at least one pair, address lengths 1 to 8 and prefix
lengths 1 to the address length: at every visit count r with theta_r < 1, |rho_r - 1 - F_r| <= E_r. Exact
rational arithmetic. Prints the number of counts tested and the case where the bound is tightest.

    python3 -B recheck_bound.py
"""
from fractions import Fraction as F
from math import comb

def mul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r

def binom(c, t):
    return [comb(c, j) * t ** j * (1 - t) ** (c - j) for j in range(c + 1)]

def partitions(n, m=None):
    m = m or n
    if n == 0:
        yield []
        return
    for k in range(min(n, m), 0, -1):
        for rest in partitions(n - k, k):
            yield [k] + rest

tested = viol = skipped = 0
tight = (F(0), None)
for h in range(1, 9):
    for b in range(1, h + 1):
        p, B = F(1, 2 ** h), 2 ** b
        s, q = F(1, B), B * F(1, 2 ** h)
        for N in range(2, 11):
            for sizes in partitions(N):
                S2 = sum(comb(c, 2) for c in sizes)
                if S2 == 0:
                    continue
                S3 = sum(comb(c, 3) for c in sizes)
                cs = max(sizes)
                G_g, G_i = [F(1)], [F(1)]
                for c in sizes:
                    a = [s * x for x in binom(c, q)]
                    a[0] += 1 - s
                    G_g, G_i = mul(G_g, a), mul(G_i, binom(c, p))
                d = [x - y for x, y in zip(G_g, G_i)]
                w = [sum((r - k + 1) * d[k] for k in range(r + 1)) for r in range(N + 1)]
                assert w[N] == 0 and w[N - 1] == 0
                M = p * p * (B - 1) * S2
                nu = (B - 1) * S2
                alpha = F((B - 2) * S3, S2)
                t = [comb(c, 2) for c in sizes]
                cross = sum(t[i] * t[j] for i in range(len(t)) for j in range(i + 1, len(t)))
                beta = F((B - 1) * cross, S2)
                gamma = F((B - 1) * (cs - 2), 3)
                lam = N * p
                for r in range(N + 1):
                    pi = comb(N, r) * p ** r * (1 - p) ** (N - r)
                    rho = w[r] / (M * pi)
                    u = r - lam
                    K1 = u / (N * (1 - p))
                    K2 = (u * u - r + 2 * p * r - N * p * p) / (N * (N - 1) * (1 - p) ** 2)
                    Fr = (alpha - 2) * K1 + beta * K2
                    ell = (r + (N - r) * p / (1 - p)) / N
                    theta = gamma * ell + nu * ell * ell / 2
                    if theta >= 1:
                        skipped += 1
                        continue
                    E = (ell + theta) ** 2 / (1 - theta)
                    gap = abs(rho - 1 - Fr)
                    tested += 1
                    if gap > E:
                        viol += 1
                        print("VIOLATION", h, b, sizes, r, float(gap), float(E))
                    elif E > 0 and gap / E > tight[0]:
                        tight = (gap / E, (h, b, tuple(sizes), r))
print("statement B holds at", tested, "visit counts with theta < 1; violations", viol)
assert viol == 0
print("tightest: gap/E =", float(tight[0]), "at (h, b, sizes, r) =", tight[1])
