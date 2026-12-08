"""Exact witnesses for SECURITY.md. Run: python3 work/security_bounds.py

Fractions and integers only. pow_upper returns a dyadic *upper bound*, not
an approximation used as an equality. No Lean installation is required.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, factorial
from pathlib import Path
import re


src = Path(__file__).resolve().parents[1] / "live-2825/submission/ShrincsGolfCandidate/M167_2832"


def literal(module, name):
    s = (src / (module + ".lean")).read_text()
    return int(re.search(r"^abbrev " + name + r"\s*: Nat := (\d+)\s*$", s, re.M)[1])


def inv2(n):
    return F(1, 1 << n)


def pow_upper(x, n, bits=512):
    """Repeated squaring, each multiplication rounded UP on grid 2^-bits."""
    assert 0 <= x <= 1 and n >= 0
    unit = 1 << bits
    a = ceil(x * unit)
    b = unit
    while n:
        if n & 1:
            b = (a * b + unit - 1) // unit
        n //= 2
        if n:
            a = (a * a + unit - 1) // unit
    return F(b, unit)


def decimal(x, places=15, up=False):
    assert x >= 0
    q = x * 10**places
    n = ceil(q) if up else q.numerator // q.denominator
    a, b = divmod(n, 10**places)
    return f"{a}.{b:0{places}d}"


def count_ranks(length, radix, target):
    # Coefficients of the valid words, split by zero/one radix-2 digit.
    dp = [[0] * (target + 1) for _ in range(2)]
    dp[0][0] = 1
    for _ in range(length):
        nxt = [[0] * (target + 1) for _ in range(2)]
        for used, row in enumerate(dp):
            for digit in range(radix):
                k = used + (digit == radix - 2)
                if k <= 1:
                    for s in range(digit, target + 1):
                        nxt[k][s] += row[s - digit]
        dp = nxt
    return dp[0][target] + dp[1][target]


R = 32768
K = literal("Params", "K_HIT_144")
M = literal("Params", "HI_A") << 120
atom = 1 / F(M) + inv2(184)
c = 1 / F(M) + inv2(179)
w = K * inv2(144)
assert K == 123361 and M == 136 << 120

# The incoming pair to a synthetic full root of a searched lower tree
# obeys the same selected-pair bound as the tag-4 input.
site_costs = {
    "unopened spine join": atom + R * atom**2,
    "unopened synthetic full root": atom + 256 * atom**2,
    "unsigned tag 4, searched child": w + 256 * atom**2,
    "ordinary Merkle pair": atom + atom**2,
    "chain + chain": 2 * (1 / F(136 << 121) + inv2(185)),
    "seed + first step": inv2(128) + 1 / F(146 << 121) + inv2(185),
}
assert max(site_costs.values()) < c
print("site coefficient c =", c)
for name, cost in site_costs.items():
    print(f"  c - ({name}) = {c - cost}")

nt = (992 * 512 * 416, 512 * 416, 1)
H = 992 * nt[0]
N0 = count_ranks(22, 43, 418)
N2 = count_ranks(21, 53, 471)
assert N0 == 4235435847296044771504420980982282
assert N2 == literal("Params", "N_HTX_2")
Ns = (N0, N0, N2, N0)
caps = (680443, 680443, 733984, 2721772)
bits = (23, 23, 30, 92)
for n, k, b in zip(Ns, caps, bits):
    assert M // n == (35297 if n == N2 else 42681)
    assert K * (M // n) * n < (1 << 144) - 1
    assert k <= 3342171 <= 1 << 24
    assert pow_upper(1 - w * n, k) < inv2(b)

# The live per-layer tail and cap witnesses still suffice at these exponents.
nleaf = (H, nt[0], nt[1], 416)
threshold = (80000, 200, 18, 2)
assert H - sum((H // n) * (k - 1) for n, k in zip(nleaf, threshold)) == 209076912225
assert 3 * H * 16 <= 15 * threshold[0] * 2**23 and 2*15**11 <= 16**11 and threshold[0]//11 >= 164
assert 6 * nt[0] <= threshold[1] * 2**23 and threshold[1] >= 164
for i, e in ((2, 164), (3, 161)):
    n, k, b = nleaf[i], threshold[i], bits[i]
    assert n**k * 2**e <= factorial(k) * 2**(k*b)
assert 3*inv2(164) + inv2(161) <= inv2(160)
weights = tuple(ceil(H * inv2(b)) for b in bits)
assert weights == (24986, 24986, 196, 1)


@lru_cache(None)
def ncap(k, prior):
    if k == 0:
        return 1
    return ((19 + weights[0] + weights[2] + weights[3] + 992 * prior) * ncap(k - 1, prior)
            + weights[1] * ncap(k - 1, prior + 1))


assert ncap(20, 0) * 2**402 <= (H - H//8)**20


def trial_p(d, m):
    return (1 - (d - 1) * (R + 1) * atom) * ((1 << 120)//m) * inv2(120)


p3, p01 = trial_p(2, 161), trial_p(4, 256)
d3, d01 = [pow_upper(1 - p, R - 1) for p in (p3, p01)]
d_all = d3 + sum(nt[:2]) * d01
pad = inv2(157)  # simpler exact rational used in both final inequalities
assert nt == (211288064, 212992, 1)
assert 0 < p01 < F(1, 256) and 0 < p3 < F(1, 161)
assert d3 < inv2(294) and d_all < pad
assert (2**28 + 2**18) * d01 + d3 < pad  # optional, search every physical address
assert 4*inv2(299) + inv2(150) + inv2(146) + pad < inv2(145)  # separate completeness field
print("lower trees at 0, 1; top trees:", nt)
print("pad union (upper witness) =", d_all)
print("pad union in units of 2^-157 <", decimal(d_all / pad, 12, True))

q1 = (1 << 54) // (31 * 31 * 13 * 402 * 171)
q2 = (1 << 64) // 212**5
mult = (q1 * q2 // 128500) * q2
assert q2 == 43076500 and mult == 302906465482720500
acc = H * (2**50 * 402 * 212**10 * 171) * mult * inv2(256)
assert acc == literal("BudgetsInfra", "HMSG_PASS_174") * inv2(174)
assert acc * F(7, 8) >= 7 * inv2(20)
hi = literal("OccSummary160", "MU_HI_160") * inv2(160)
lo2 = literal("MaxFormClosure", "M2_LO_CAP_256") * inv2(256)
m2 = literal("OccSummary160", "M2_B6_256") * inv2(256)
assert (lo2, hi, m2) == (12800000000*inv2(256), 7465746508118*inv2(160),
                         96617731098696604785280187*inv2(256))
B = c + acc**2 * lo2 / (4*c) + acc * hi
Ffix = 2 * inv2(367) + 3 * inv2(160) + inv2(145) + inv2(136) + pad
coef = (
    B + inv2(46) * (2 * inv2(95)) + (2**46 * m2 + Ffix) / 65440,
    B + inv2(78) * (inv2(95) + 2**127 * inv2(190)) + (2**78 * m2 + Ffix) * inv2(95),
)
print("HMSG_MULT =", mult, "aAcc =", acc, "B =", B)
print("fixed error envelope =", Ffix)
for i, v in enumerate(coef, 1):
    n = v * 2**127
    assert n < 1
    print(f"case {i}: 2^127 * coefficient = {n} < {decimal(n, up=True)}")
    print(f"        normalized margin = {1-n} > {decimal(1-n)}")
    print(f"        unscaled margin per Q = {inv2(127)-v}")
