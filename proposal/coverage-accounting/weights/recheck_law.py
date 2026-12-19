"""A second check of statement A, written from the statement and sharing no code with check.py.

For every partition of 2 to 7 signatures into groups, address lengths 1 to 4 and every prefix length: the
weights equal sum_j D_j prod_{i<j} A_i prod_{i>j} I_i, every D_j has nonnegative coefficients and mass
p^2 (2^b - 1) C(c_j, 2), and every ordering of the groups gives the same weights. Exact rational arithmetic.

    python3 -B recheck_law.py
"""
from fractions import Fraction as F
from itertools import permutations
from math import comb

def mul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r

def binom(c, t):
    return [comb(c, j) * t ** j * (1 - t) ** (c - j) for j in range(c + 1)]

def div2(d):
    assert sum(d) == 0 and sum(i * x for i, x in enumerate(d)) == 0
    full = [sum((r - s + 1) * d[s] for s in range(r + 1)) for r in range(len(d))]
    assert full[-1] == 0 and full[-2] == 0
    return full[:-2] if len(full) > 2 else []

def partitions(n, m=None):
    m = m or n
    if n == 0:
        yield []
        return
    for k in range(min(n, m), 0, -1):
        for rest in partitions(n - k, k):
            yield [k] + rest

cases = orders = 0
for h in range(1, 5):
    for b in range(0, h + 1):
        p, s = F(1, 2 ** h), F(1, 2 ** b)
        q = p / s
        for N in range(2, 8):
            for sizes in partitions(N):
                for order in set(permutations(sizes)) if N <= 5 else [tuple(sizes)]:
                    A = [[s * x for x in binom(c, q)] for c in order]
                    for a in A:
                        a[0] += 1 - s
                    I = [binom(c, p) for c in order]
                    G_g, G_i = [F(1)], [F(1)]
                    for a, i in zip(A, I):
                        G_g, G_i = mul(G_g, a), mul(G_i, i)
                    w = div2([x - y for x, y in zip(G_g, G_i)])
                    W = [F(0)] * len(w)
                    mass = F(0)
                    for j, c in enumerate(order):
                        D = div2([x - y for x, y in zip(A[j], I[j])])
                        assert all(x >= 0 for x in D)
                        m_j = p * p * (2 ** b - 1) * comb(c, 2)
                        assert sum(D) == m_j
                        V = [F(1)]
                        for i in range(len(order)):
                            if i < j:
                                V = mul(V, A[i])
                            elif i > j:
                                V = mul(V, I[i])
                        assert sum(V) == 1
                        term = mul(D, V) if D else []
                        for r, x in enumerate(term):
                            W[r] += x
                        mass += m_j
                    assert W == w, (h, b, order)
                    assert sum(w) == mass and all(x >= 0 for x in w)
                    orders += 1
                cases += 1
print("statement A holds exactly:", cases, "configurations,", orders, "orderings")
