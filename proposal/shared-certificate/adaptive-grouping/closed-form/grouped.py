"""For a reuse count R with probability generating function G(z) = E[z^R],
E[C(R,j) z^R] = z^j / j! * G^(j)(z); a few-time bound g(r) = sum_ij c_ij C(r,j) z_i^r then has
E[g(R)] = sum_ij c_ij z_i^j / j! * G^(j)(z_i). FORS: g(r) = (1 - (1-2^-a)^r)^k = sum_j C(k,j) (-1)^j ((1-2^-a)^j)^r.
Checks: the identity exactly on a small binomial; the binomial G recovers conduition's formula; a grouped G
(groups of m sharing the top `shared` bits of the tree index, non-adaptive) evaluated on the draft. Standard library."""
from decimal import Decimal as D, getcontext
from fractions import Fraction
from math import comb
getcontext().prec = 90
one = D(1)
pw = lambda x, n: (D(n) * x.ln()).exp()

def check_identity(q=40, p=Fraction(1, 7), z=Fraction(3, 5)):
    for j in range(5):
        brute = sum(comb(q, r) * p ** r * (1 - p) ** (q - r) * comb(r, j) * z ** r for r in range(q + 1))
        closed = comb(q, j) * (p * z) ** j * (1 - p + p * z) ** (q - j)
        assert brute == closed

def sigma(G, a, k):
    return sum(comb(k, j) * (-1) ** j * G((one - one / D(2) ** a) ** j) for j in range(k + 1))

def grouped(H, shared, m, Q):
    groups, last = divmod(Q, m)
    lo = one / D(2) ** (H - shared)
    prefixes = 2 ** shared
    def pgf(z):
        t = one - lo + lo * z
        def group(n):
            return one + (pw(t, n) - one) / prefixes
        return pw(group(m), groups) * group(last)
    return pgf

if __name__ == "__main__":
    check_identity()
    print("identity exact on Binomial(40, 1/7), j = 0..4")
    H, a, k, shared, Q = 45, 13, 10, 9, 2 ** 40
    base = sigma(lambda z: pw(one - (one - z) / D(2) ** H, Q), a, k)
    print(f"binomial G (conduition's case), draft: 2^-{float(-(base.ln() / D(2).ln())):.6f}")
    for m in (2, 20, 1000):
        s = sigma(grouped(H, shared, m, Q), a, k)
        print(f"grouped G, groups of {m}, {shared}-bit shared prefix, non-adaptive: ratio {s / base:.15f}, "
              f"{float(-(s / base).ln() / D(2).ln()):+.3e} bits")
