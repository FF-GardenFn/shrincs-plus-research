"""Run: python3 -B work/kill_test.py [--exact]

Short-forest kill certificate. The lower-count transfer is adapted from
docs/NOTE-2774.md. No Markdown is executed. All probabilities and decisions
are rational; decimal endpoints below are obtained by integer division.
"""
import sys
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
import re

from coverage_upper import COLS, LOAD, POSITIONS, TERMINAL, dual_weights, mul

GRID = 1 << 224
QMAX, OWNER_MAX, FOREIGN_MAX = 24, 8, 18  # discarded cases contribute zero
FIRST = ((7, 9, 10, 10), 12, 0)
MID = ((7, 8, 8, 4), 10, 0)
LAST = ((13, 18, 26, 26), 36, 2)
FREE = -1              # compulsory same-route donor, unrestricted word
ABSENT = None          # no compulsory donor; 0..3 specify its residue offset


@lru_cache(None)
def words(caps, total):
    if not 0 <= total <= sum(caps):
        return ()
    if not caps:
        return ((),)
    return tuple((d,)+rest for d in range(min(caps[0], total)+1)
                 for rest in words(caps[1:], total-d))


@lru_cache(None)
def count(widths, total):
    """Coefficient of x^total in a product of geometric polynomials."""
    if not all(widths):
        return 0
    bits = prod(widths).bit_length()
    mask = (1 << bits)-1
    packed = prod(((1 << (bits*w))-1)//mask for w in widths)
    return (packed >> (bits*total)) & mask


@lru_cache(None)
def cross(depth, mask, h):
    """Count foreign labels which fail to fill each marked sibling block."""
    a = [1]+[0]*h
    for k in range(depth):
        width = 1 << (depth-1-k)
        b = [width**t for t in range(h+1)]
        if mask >> k & 1:
            for t in range(h+1):
                b[t] -= sum((-1)**j * comb(width, j) * (width-j)**t
                            for j in range(width+1))
        a = [sum(comb(t, i)*a[t-i]*b[i] for i in range(t+1))
             for t in range(h+1)]
    return a[h]


@lru_cache(None)
def local(shape, donor):
    """Direct coverage at a row, by inclusion-exclusion over missing digits.

    v extra equal branches, o other same-owner branches, h other nonmatching
    labels in the recent bank. Foreign matches move the state but supply no
    off-path digit here. The designated donor is additional to v, o and h.
    """
    caps, total, guards = shape
    d = len(caps)-guards
    radix = 1 << d
    ws = words(caps, total)
    n = len(ws)
    marked = donor not in (ABSENT, FREE)
    assert not marked or shape == MID
    nd = n//4 if marked else n
    out = Counter()
    for mask in range(1 << len(caps)):
        hist = Counter()
        for rank, target in enumerate(ws):
            widths = [c+1 for c in caps]
            b = 0
            for i in range(len(caps)):
                if i < d and not (mask >> i & 1):
                    b += (radix >> (i+1)) * count(tuple(widths), total)
                if mask >> i & 1:
                    widths[i] = target[i]
            a = count(tuple(widths), total)
            if marked:
                z = sum(all(not (mask >> i & 1) or w[i] < target[i]
                            for i in range(len(caps)))
                        for w in ws[((rank % 4) ^ donor)::4])
            else:
                z = n if donor is ABSENT else a
            hist[a, b, z] += 1
        sign = (-1)**mask.bit_count()
        foreign = [cross(d, mask, h) for h in range(1 if guards else FOREIGN_MAX+1)]
        for v in range(OWNER_MAX+1):
            for o in range(OWNER_MAX+1-v):
                s = sign*sum(f*a**v*b**o*z for (a,b,z), f in hist.items())
                for h, f in enumerate(foreign):
                    out[v,o,h] += s*f
    for (v,o,h), num in out.items():
        den = nd*n**(1+v+o)*(radix-1)**(o+h)
        assert 0 <= num <= den
        out[v,o,h] = GRID*num//den
    assert out[0,0,0] == (GRID//nd if donor in (FREE, 0) else 0)
    return out


@lru_cache(None)
def branch(radix, q):
    return tuple(comb(q, j)*(radix-1)**(q-j) for j in range(q+1))


@lru_cache(None)
def kernel(shape, donor, y, z):
    # y match the recent label; z of these match the full current owner.
    tab = local(shape, donor)
    out = [0]*(y+1)
    if z <= OWNER_MAX:
        for v, a in enumerate(branch(16, z)):
            for w, b in enumerate(branch(16, y-z)):
                out[v+w] += a*b*tab.get((v,z-v,y-z-w), 0)
    return tuple(t//16**y for t in out)


def forward(a, shape, donor, q):
    out = [[0]*(y+1) for y in range(q+1)]
    for y, row in enumerate(a):
        mid = [0]*(y+1)
        for z, p in enumerate(row):
            if p:
                for j, v in enumerate(kernel(shape, donor, y, z)):
                    mid[j] += p*v
        for j, x in enumerate(mid):
            if x:
                for i, w in enumerate(branch(16, q-y)):
                    out[j+i][j] += x*w//(GRID*16**(q-y))
    return out


def backward(a, shape, donor, q):
    out = []
    for y in range(q+1):
        mid = [sum(w*a[j+i][j] for i,w in enumerate(branch(16, q-y)))//16**(q-y)
               for j in range(y+1)]
        out.append([sum(k*v for k,v in zip(kernel(shape,donor,y,z),mid))//GRID
                    for z in range(y+1)])
    return out


def begin(q, head):
    if head:
        return [[0]*y+[GRID*w//16**q] for y,w in enumerate(branch(16,q))]
    return [[GRID*w*v//16**(q+y) for v in branch(16,y)]
            for y,w in enumerate(branch(16,q))]


def terminal(q, donor):
    tab = local(LAST, donor)
    return [[sum(w*tab.get((v,z-v,0), 0) for v,w in enumerate(branch(4,z)))//4**z
             for z in range(y+1)] for y in range(q+1)]


def dot(a, b):
    return sum(x*y for row, col in zip(a,b) for x,y in zip(row,col))//GRID


def grow(a, steps, direction, q):
    parts = {(): a}
    for _ in range(steps):
        parts = {(s+(i,) if direction is forward else (i,)+s): direction(v,MID,i,q)
                 for s,v in parts.items() for i in range(4)}
    return parts


def anchored(q, head):
    a = begin(q, head)
    if head:
        a = forward(a, FIRST, FREE, q)
        end = [[GRID]*(y+1) for y in range(q+1)]
    else:
        end = terminal(q, FREE)
    x = grow(a, 2, forward, q)
    y = grow(end, 2 if head else 3, backward, q)
    return {s+t: dot(v,w) for s,v in x.items() for t,w in y.items()}


def unanchored(q, head):
    a = begin(q, head)
    rows = (FIRST,)+(MID,)*4 if head else (MID,)*5
    for shape in rows:
        a = forward(a, shape, ABSENT, q)
    return sum(map(sum, a)) if head else dot(a, terminal(q, ABSENT))


def poisson_down(lam):
    # Taylor to odd degree bounds exp(-x) from below for 0 < x < 1.
    x = lam/64
    assert 0 < x < 1
    p = int(GRID*sum((-x)**i/factorial(i) for i in range(16)))
    for _ in range(6):
        p = p*p//GRID
    mass = [p]
    for j in range(1, QMAX+1):
        mass.append(mass[-1]*lam.numerator//(j*lam.denominator))
    return mass


def offsets():
    # First four columns form the identity; choose the five free coordinates.
    for tail in product(range(4), repeat=5):
        head = [0]*4
        for col, x in zip(COLS[4:], tail):
            for i in range(4):
                head[i] ^= mul(col[i], x)
        yield tuple(head)+tail


def lower():
    dual_weights()
    n0, nm, nt = [len(words(s[0], s[1])) for s in (FIRST, MID, LAST)]
    assert (n0, nm, nt) == (402,212,TERMINAL)
    W = POSITIONS * 16 * 16**8 * 4 * n0 * nm**9 * nt
    A = F(W*((1 << 256)//(128500*W)), 1 << 256)
    lam = F(LOAD-(1 << 28), POSITIONS)
    primary = lam/(16**11*4)
    # A window with 5 (resp. 7) interior labels uses <=8 independent
    # coordinates even conditional on all ranks. The max fraction of any
    # window atom removed by deleting the complete route is at most:
    hmass = poisson_down(lam*(1-F(1,4*16**3)))
    tmass = poisson_down(lam*(1-F(1,16**2)))
    htot, ttot, h0, t0 = Counter(), Counter(), 0, 0
    for q in range(QMAX+1):
        for s,v in anchored(q, True).items():
            htot[s] += hmass[q]*v
        for s,v in anchored(q, False).items():
            ttot[s] += tmass[q]*v
        h0 += hmass[q]*unanchored(q, True)
        t0 += tmass[q]*unanchored(q, False)
    ds = list(offsets())
    assert len(set(ds)) == 4**5
    # After fixing the target and primary, both windows are increasing
    # functions of independent Poisson counts of remaining complete bodies.
    # Positive association bounds their intersection by the product BELOW.
    # Multiply before averaging over the SAME full-route residue offset.
    z = (1-primary)*F(h0*t0, GRID**4)
    one = (1-primary)*primary*F(sum(htot[s[:4]]*ttot[s[4:]] for s in ds),
                                 len(ds)*GRID**4)
    # The subevents need not be monotone; their union is inside total
    # (monotone) coverage. Couple its Poisson experiment to LOAD fixed draws.
    assert (1 << 28)**2 > 2*LOAD*1000
    penalty = F(1, 2**1000)   # Poisson upper-tail Chernoff <= exp(-1000)
    scale = A*2**127
    return W, A, scale*z, scale*one, scale*penalty


def decimal_down(x, places=12):
    a = x.numerator*10**places//x.denominator
    i, j = divmod(a, 10**places)
    return f"{i}.{j:0{places}d}"


def wots_ranks(radix, length, total):
    # Same constant-sum rule as SPEC: at most one occurrence of radix-2.
    # Pack polynomial coefficients without carries (each <= radix^length).
    bits = (radix**length).bit_length()
    base = 1 << bits
    d = radix-2
    poly = (base**radix-1)//(base-1) - base**d
    valid = poly**length + length*(base**d)*poly**(length-1)
    return (valid >> (bits*total)) & (base-1)


def main():
    W, A, zero, one, penalty = lower()
    m = zero+one-penalty
    assert F(651682340733,10**12) < m < F(651682340734,10**12)
    root = Path(__file__).resolve().parents[1]
    params = (root/"leader-2825/submission/ShrincsGolfCandidate/M167_2832/Params.lean").read_text()
    def literal(name):
        return int(re.search(rf"^abbrev {name} : Nat := (\d+)$", params, re.M)[1])
    step1, k = literal("HI_1"), literal("K_HIT_144")
    # We even discard the positive bias slack 2^-58 in the normalized mS+m1.
    c0 = F(1,2) + F(64,step1)
    assert c0 == F(137,146)
    # Even replacing the union bound by the actual union at an unopened
    # ordinary first step does not save the argument. sampleRem makes the
    # hidden seed and site raw independent. An independent fresh raw collides
    # with that site reduction with probability sum_y nu(y)^2.
    h, r = divmod(2**64, step1)
    collision = F(r*(h+1)**2+(step1-r)*h**2, 2**(121+128))
    exact_site = 2**127 * (F(1,2**128) + (1-F(1,2**128))*collision)
    assert r == 2 and exact_site > c0

    ranks = [wots_ranks(w,l,v) for w,l,v in
             zip((43,43,53,43), (22,22,21,22), (413,414,466,414))]
    mods = list(range(140,177,2))
    for b in mods:
        assert F(128,b)+F(1,2**52) < c0
        periods = [(b*2**120//n)*n for n in ranks]
        assert all(k*t > 2**144 for t in periods)
        # Largest common multiplicity that fits each low-144-bit decoder.
        kfit = (2**144)//max(periods)
        if "--sites" in sys.argv:
            print("HI_A", b, "K_fit", kfit, "p_hit for layers 0..3:",
                  *(F(kfit*n, 2**144) for n in ranks))
    # For x=2^127 c >= c0 and m<2c0, minimize l^2/(4x)+h subject
    # to l+h >= m. It occurs at (m,0); x+m^2/(4x) increases for x>=c0.
    assert 0 < m < 2*c0
    floor = c0 + m*m/(4*c0)
    first_possible = next(h for h in range(step1,257)
                          if (x := F(1,2)+F(64,h)) + m*m/(4*x) < 1)
    assert first_possible == 169
    Qs = (F(2,2**(46+95)), F(1,2**78)*(F(1,2**95)+F(2**127,2**190)))
    floors = tuple(floor + t*2**127 for t in Qs)
    assert min(floors) >= floor > 1
    print(f"W={W}; A={A}")
    print("normalized raw lower >", decimal_down(m), "(zero", decimal_down(zero),
          "+ one", decimal_down(one), "less fixed-load penalty)")
    print(f"site floor={c0}; fixed-K tag-4 floor={F(k,2**17)}")
    print("normalized B >", decimal_down(floor))
    for i, x in enumerate(floors,1):
        print(f"case {i}: normalized margin < -{decimal_down(x-1)}")
    if "--exact" in sys.argv:
        for name,x in (("zero",zero), ("one",one), ("penalty",penalty), ("exact first step",exact_site),
                       ("raw lower",m), ("B floor",floor),
                       ("C1 margin at most",1-floors[0]), ("C2 margin at most",1-floors[1])):
            print(name, "=", x)
    print(f"KILL: {len(mods)}/{len(mods)} moduli ({mods[0]}..{mods[-1]} step 2)")


if __name__ == "__main__":
    main()
