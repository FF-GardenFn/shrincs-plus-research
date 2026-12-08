"""Paper arithmetic. All bounds use integers/rationals; floats are display only.

G is the exact unbounded fresh-input geometric law, not a claim that repeated
Merkle inputs are fresh. For a fresh WOTS scan capped at R, with a=z,
h=(1-p)*a, the tilted masses of success and failure are G(a,p)*(1-h**R)
and h**R, respectively. The sign bound composes upper bounds, not noisy point
estimates. The Holder variant allows deterministic replay on every build.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import exp, factorial, log1p, log2, prod


M, U, K = 167 << 120, 1 << 16, 100462
BS, BK = 3744996, 395263
OLD_C = [835543, 835543, 816602, 3342171]
SMALL = prod(OLD_C) * 132 * 209**3 * 279 * 128 * 241**5 * 167**166
scale = 10**70


def ceil(q):
    return -(-q.numerator // q.denominator)


def up(q):
    return F(ceil(q * scale), scale)


def power_bound(a, n):
    """Outward rounding on a nonnegative base; short even for large exponents."""
    out = F(1)
    while n:
        if n & 1:
            out = up(out*a)
        a, n = up(a*a), n//2
    return out


def z_upper(B):
    # ln 2 = 2 atanh(1/3); bound its positive omitted geometric tail.
    terms = [F(2, (2*k+1)*3**(2*k+1)) for k in range(42)]
    log_hi = sum(terms) + F(9, 8)*F(2, 85*3**85)
    t = log_hi * 16 / B
    # successive terms from order 8 onwards have ratio <= t/9.
    return up(sum(t**k/factorial(k) for k in range(8)) +
              t**8/factorial(8)/(1-t/9))


def ranks(L, W, V):
    # [x^V] (P^L + L x^(W-2) P^(L-1)), P = sum(x^d, d!=W-2).
    poly, prev = [1]+[0]*V, None
    allowed = [i for i in range(W) if i != W-2]
    for _ in range(L):
        prev, poly = poly, [sum(poly[s-j] for j in allowed if j <= s) for s in range(V+1)]
    return poly[V] + L * prev[V-(W-2)]


def G(a, p):
    assert (1-p)*a < 1
    return p*a/(1-(1-p)*a)


def pad_factor(z, c, bits=16, two_sides=True, delta=F(0)):
    u = 1 << bits
    a = z**c
    m = 1 << (bits//2) if two_sides else 1
    factor = F(1)
    if two_sides:
        for i in range(m):
            factor = up(factor * G(a, F(u-i, u)*(1-delta)))
    return up(factor * G(a, F(m,u)*(1-delta)))


def root_upper(a, n):
    if n == 1:
        return a
    assert a >= 1
    denominator = 10**24
    lo, hi = denominator, ceil(a*denominator)
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**n * a.denominator >= a.numerator * denominator**n:
            hi = mid
        else:
            lo = mid
    return F(hi,denominator)


params = [(22,43,418), (22,43,418), (21,54,463), (22,43,418)]
old = [ranks(*v) for v in params]
new = [ranks(L,W,V-1) for L,W,V in params]
p = [F(K*n, 2**144) for n in new]
p_old = [F(K*n, 2**144) for n in old]
assert old[0] == 4235435847296044771504420980982282
assert old[2] == 5652600696607738799076933501211086

# Increase counters just enough to recover the old '23,23,30,92' failure
# witnesses conservatively by the old/new probability ratio.
cap_fix = [ceil(R*x/y) for R,x,y in zip(OLD_C,p_old,p)]
new_small = SMALL // prod(OLD_C) * prod(cap_fix)
tbits = (23,23,30,92)
assert all(power_bound(1-y, R) < F(1,2**b) for R,y,b in zip(cap_fix,p,tbits))

# With a previously built baseline, count any intermediate merging into
# any prior trial as a miss. Unique inserted labels, at most c-1 intermediate
# joins, fixed frames. Upper bound is conditional at a *new* tree, not at
# an arbitrary replay. The baseline trial itself may be ignored for an upper bound.
delta = F(1,2**100)
assert 4*(40960+1)*(F(1,M) + F(1,2**184)) < delta
assert 1 - F(U-255,U)*(1-delta) < F(1,256)
assert F(256,U)*(1-delta) > F(1,257)
assert 256**32768 * 2**184 < 257**32768


def sign_bound(caps, probs=p, search=True, one_sided=False, lowered=(1,1,1,1), replays=1):
    z = z_upper(BS)
    powz = lambda n: power_bound(z,n)
    if search:
        # For literal reruns, condition on the WOTS/H_msg scheduling trajectory
        # AFTER transporting its per-leaf/per-trial outcomes to independent tapes.
        # Its law for fixed low-oracle values is constant (fixed-target fibers).
        # Extend past pad failures by an arbitrary deterministic candidate for an
        # upper bound. At most 41 build occurrences, top included. Holder with
        # exponent 41 (fill with factors of 1) tolerates even identical searches.
        # replays=1 instead models fresh builds or cached winners within a sign.
        zz = powz(replays)
        if one_sided:
            hs = [root_upper(pad_factor(zz,c,8,False,delta),replays) for c in (4,4,2)]
        else:
            hs = [root_upper(pad_factor(zz,c,16,True,delta),replays) for c in (5,5,3)]
    else:
        hs = [1,1,1]
    sib = [941,941,1130,0]
    tr = [933777,933777,577940,517+lowered[3]]
    ph = F(286662935559423219107743574261731624603271484375, 2**174)
    zforest = powz(573470)
    # Affine bound for a fresh subtree layer (htSib + htTree on success)
    # or a previously exposed WOTS digest tape (prefix before first_fresh).
    def attempt(first_fresh):
        A, B = F(1), F(0)
        for l in (3,2,1,0):
            if l >= first_fresh:
                # Exact fresh success coefficient would subtract the positive
                # power_bound term in G*(1-fail); G alone is a safe upper bound.
                ok = G(z,probs[l])
                fail = power_bound(z*(1-probs[l]), caps[l])
            else:
                ok = fail = powz(caps[l])
            ok *= powz(sib[l]+tr[l]) * (hs[l] if l < 2 else 1)
            fail *= powz(sib[l])
            A, B = up(ok*A), up(ok*B+fail)
        return A,B
    a,b = attempt(0)
    a2,b2 = attempt(2)
    pot = F(1)
    for j in reversed(range(20)):
        # Rearranged BudgetsSign.lean:314-318, rounded up. Nonnegative
        # numerator; denominator is the geometric H_msg continuation.
        den = 1-z*(1-ph+ph*F(j,416))
        assert den > 0
        pot = up(z*ph*zforest*((a+b*pot)+F(j,416*512*992)*(a2+b2*pot))/den)
    return up(powz(392639)*hs[2]*pot)


def completeness():
    # Same 20-rejection potential as BudgetsCapCore:850, with outward-rounded
    # fresh weights. Message loss on the good event remains <= 2^-150.
    sites = [992*992*512*416,992*512*416,512*416,416]
    N = sites[0]
    failure = [power_bound(1-y,R) for y,R in zip(p,OLD_C)]
    wt = [ceil(N*f) for f in failure]
    for f,b,n in zip(failure,(22,22,29,90),sites):
        assert f <= F(1,2**b) and (b-7)*(n//32) >= 299
    @lru_cache(None)
    def cap(n,j):
        if not n:
            return 1
        return ((19+wt[0]+wt[2]+wt[3]+992*j)*cap(n-1,j)
                + wt[1]*cap(n-1,j+1))
    bad = F(2**256*cap(20,0),(N-N//8)**20)
    assert bad < F(1,2**146)
    # If the cached baseline candidate is used for free, the right side may
    # start with a known miss: allow all 32,768 *additional* trials. The first
    # left candidate is always kept; subsequent insertions have 32 fresh tries.
    pad_bad = (2**28+2**18+1)*(F(256,256**32)+F(1,2**184))
    assert pad_bad < F(1,2**155)
    total = pad_bad + 4*F(1,2**299)+F(1,2**150)+bad
    assert total < F(1,2**128)
    return wt, -log2(bad), -log2(total)


if __name__ == '__main__':
    print('width:',(SMALL-1).bit_length()+21264-48,'log2 packing:',21264-48+log2(SMALL))
    print('original/lowered ranks:',old,new)
    print('mean trials old/new:',list(map(float,(1/x for x in p_old))),
          list(map(float,(1/x for x in p))))
    print('delta mean, uncapped:',float(sum(1/y-1/x for x,y in zip(p_old,p))))
    def avg_on_hit(y,R):
        # E[G | G<=R] = 1/p - R (1-p)^R / (1-(1-p)^R); display only.
        miss = exp(R*log1p(-float(y)))
        return float(1/y)-R*miss/(1-miss)
    print('delta mean, conditional on capped hits:',
          sum(avg_on_hit(y,R)-avg_on_hit(x,R) for x,y,R in zip(p_old,p,OLD_C)))
    print('caps / extra packing bits:',cap_fix,log2(new_small/SMALL))
    assert (new_small-1).bit_length() == (SMALL-1).bit_length() == 1392
    print('cap failure exponents:',[-R*log2(1-float(y)) for R,y in zip(OLD_C,p)])
    z = z_upper(BS)
    expected = sum(F(U,U-i) for i in range(256)) + 256
    print('candidates:',float(expected),'gross cost:',[float(c*expected) for c in [5,5,3]])
    print('search-only fresh signing moment factors (upper):',
          [float(pad_factor(z,c)) for c in (5,5,3)])
    zk = z_upper(BK)
    kg = power_bound(zk,392639)*pad_factor(zk,3,delta=delta)
    print('keygen padded moment upper:',float(kg),'ceil:',ceil(kg))
    for name, sg in [('old (tighter recurrence)',sign_bound(OLD_C,p_old,False,lowered=(0,0,0,0))),
                     ('new, original caps',sign_bound(OLD_C)),
                     ('new, repaired caps',sign_bound(cap_fix)),
                     ('new, literal reruns (Holder 41)',sign_bound(OLD_C,replays=41)),
                     ('one-sided 8 bits on three trees (Holder 41, conservative all sums lowered)',
                      sign_bound(OLD_C,one_sided=True,replays=41))]:
        print(name,'20-level signing moment upper:',float(sg),'ceil:',ceil(sg))
        assert sg < 65536
    assert kg < 65536
    print('completeness: fresh weights, cap exponent, combined exponent:',completeness())
    print('bytes, compression allowance:',[(s,4121*s//5024) for s in range(2826,2833)])
    # Original ancestry: pay up to 20 baseline candidates out of the baseline
    # accounting. To reach a successful signature one needs at least one full
    # build, a good H_msg trial, and a matching right candidate. Each *new*
    # right half-root has a fresh uniform low field; repeated answers cannot
    # produce the first match. Jensen already excludes direct 16-bit search.
    m_h = F(2**174,286662935559423219107743574261731624603271484375)
    fixed = 392639 + 573470 + 2*934718 + 579070 + 517
    # A completed digest attempt costs one of the up-to-20 baseline builds.
    sg_one16_lo = (fixed + 4*U + m_h)*(1-F(1,2**128)) - 20*4
    kg_one16_lo = (392639 + 2*U)*(1-F(1,2**128)) - 2
    assert sg_one16_lo > BS and kg_one16_lo > BK
    print('direct one-sided 16-bit mean lower limits (lower tree, top):',
          sg_one16_lo.numerator//sg_one16_lo.denominator,
          kg_one16_lo.numerator//kg_one16_lo.denominator)
