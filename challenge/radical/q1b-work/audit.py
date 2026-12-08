"""Paper costs. All decisions use integers or rationals with outward rounding.

Floats below format results only. 'Ideal' means fresh independent final queries;
the moment upper bounds additionally allow intermediate collisions and repeated
builds. They are cost envelopes, not a certificate for new machine images.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, log2, prod

D = 10**150
W = [43, 43, 54, 43]
L = [22, 22, 21, 22]
V = [418, 418, 463, 418]
R = [835543, 835543, 816602, 3342171]
SIB = [941, 941, 1130, 0]
BUILD = [934718, 934718, 579070, 517]  # includes sibling on success
I = 992 * 992 * 512 * 416
PM = F(286662935559423219107743574261731624603271484375, 2**174)
MA = F(1, 167 << 120) + F(1, 2**184)
TREES = 992 * 512 * 416 + 512 * 416 + 1


def fixed(x, up):
    n = x.numerator * D
    return -(-n // x.denominator) if up else n // x.denominator


def rounded(x, up=True):
    return F(fixed(x, up), D)


def power(x, n, up=True):
    """One-sided enclosure of a nonnegative rational power; repeated squaring."""
    def mul(a, b):
        return (a*b + (D-1 if up else 0)) // D
    a, r = fixed(x, up), D
    while n:
        if n & 1:
            r = mul(r, a)
        n //= 2
        if n:
            a = mul(a, a)
    return F(r, D)


@lru_cache(None)
def zupper(b):
    unit = 10**28
    lo, hi = unit, unit + unit // 30000
    while hi - lo > 1:
        m = (hi + lo) // 2
        if power(F(m, unit), b, False) >= 2**16:
            hi = m
        else:
            assert power(F(m, unit), b) < 2**16
            lo = m
    assert power(F(hi, unit), b, False) >= 2**16
    return F(hi, unit)


@lru_cache(None)
def ranks(w, length, v):
    # Coefficient of A^L + L*x^(w-2)*A^(L-1), A=sum_{d!=w-2, d<w} x^d.
    no, one = [1] + [0]*v, [0]*(v+1)
    def times_A(a):
        prefix = [0]
        for val in a:
            prefix.append(prefix[-1] + val)
        return [prefix[i+1] - prefix[max(0, i+1-w)] -
                (a[i-w+2] if i >= w-2 else 0) for i in range(v+1)]
    for _ in range(length):
        no, one = times_A(no), [val + (no[i-w+2] if i >= w-2 else 0)
                               for i, val in enumerate(times_A(one))]
    return no[v] + one[v]


def geo(q, u):
    # E[u^G] for G on 1,2,... with success q. Increasing in u, decreasing in q.
    assert (1-q)*u < 1
    return q*u / (1-(1-q)*u)


def stage_probs(bits, keep):
    B = 1 << bits
    return ([F(B-i, B) for i in range(keep)] if keep > 1 else []) + [F(keep, B)]


def search(z, c, bits, keep, cutoff, allow_collisions=True):
    if not bits:
        return F(1)
    # XOR serials give distinct first inputs. A fresh intermediate can repeat
    # any of at most cutoff+1 values at its site; only c-1 such steps precede
    # the final draw. Applies up to the cutoff; continuation is dominated by
    # fictitious independent geometries, and early failure retains work.
    fresh = 1 - (c-1)*(cutoff+1)*MA if allow_collisions else 1
    u, val = power(z, c), F(1)
    for p in stage_probs(bits, keep):
        val = rounded(val * geo(p*fresh, u))
    return val


def capped_iid_search(z, c, bits, keep, left_cap, right_cap):
    """Outward evaluation of the exact finite-search moment in the IID model.

    a[k] counts raw left histories with k distinct residues and no stop. The
    histories first reaching keep on draw n have cardinality hits below. A
    failed left search pays its cap and makes no right-hand queries.
    """
    B, u = 1 << bits, power(z,c)
    a = [1] + [0]*(keep-1)
    successes, weight = F(0), F(1)
    for n in range(1,left_cap+1):
        weight = rounded(weight*u)
        hits = a[-1]*(B-keep+1)
        successes = rounded(successes + F(hits,B**n)*weight)
        a = [k*a[k]+((B-k+1)*a[k-1] if k else 0) for k in range(keep)]
    exhausted = F(sum(a), B**left_cap)
    p = F(keep,B)
    # For r=(1-p)u and d=right_cap: g_cap = g*(1-r^d)+r^d.
    # g>=1; a lower bound on r^d gives an upper bound on g_cap.
    g = geo(p,u)
    return rounded(weight*exhausted + successes*(g-(g-1)*power((1-p)*u,right_cap,False)))


def per_visit(f, n):
    """Smallest 1e-12 upper for f^(1/n); handles revisits without independence."""
    unit = 10**12
    lo, hi = unit-1, unit
    while F(hi, unit)**n < f:
        hi *= 2
    while hi-lo > 1:
        m = (lo+hi)//2
        if F(m, unit)**n >= f:
            hi = m
        else:
            lo = m
    return F(hi, unit)


def layout(cuts):
    P = prod(R) * 132 * 209**3 * 279 * 128 * 241**5 * 167**166
    raw = 21264 - sum(cuts)
    needed = raw + (P-1).bit_length()
    s = (needed+7)//8
    return needed, s, 4121*s//5024, raw+log2(P)


def weights(sums):
    return [F(100462 * ranks(w, l, v), 2**144) for w, l, v in zip(W, L, sums)]


def sign(sums, searches, repeats=1):
    """Reprice BudgetsSign:186,290 with exact fixed costs and upper moments.

    searches[l]=(joins,bits,retained-left-residues,right-cap), l=0,1,3.
    1 = charge a fresh search per build (or memoize its result within a sign).
    20 = allow any one tree to be rebuilt in all 20 attempts, using its SAME
    oracle each time: E[X^k] <= E[X^20]^(k/20). Across physical trees use their
    distinct query frames. This requires a trace of WOTS outcomes/positions
    independent of pad-search costs; freezing tag-0/1 and normalizing the
    fixed-target tag-3/4 draws is the needed transport for the new scheme.
    """
    z = zupper(3744996)
    p = weights(sums)
    sf = [F(1)]*4
    for l in (0, 1):
        if l in searches:
            sf[l] = per_visit(search(power(z, repeats), *searches[l]), repeats)
    upfront = power(z, 392639)
    if 3 in searches:
        upfront = rounded(upfront * search(z, *searches[3]))
    zr = [power(z, r) for r in R]
    qq = [power(1-t, r) for t, r in zip(p, R)]
    def coeff(dirty):
        a, b = F(1), F(0)
        for l in reversed(range(4)):
            if l < dirty:
                succ, fail = zr[l], zr[l]
            else:
                # Successful scans contribute p*z*sum_{k=0}^{R-1} ((1-p)*z)^k;
                # exhausted scans contribute ((1-p)*z)^R and continue retrying.
                succ = geo(p[l], z)*(1-power((1-p[l])*z,R[l],False))
                fail = zr[l]*qq[l]
            build = BUILD[l] + (V[3]-sums[3] if l == 3 else 0)
            v = rounded(succ * power(z, build) * sf[l])
            a, b = rounded(v*a), rounded(v*b + fail*power(z, SIB[l]))
        return a, b
    a0, b0 = coeff(0)
    a2, b2 = coeff(2)
    u = F(1)
    for j in reversed(range(20)):
        k = 1-z*(1-PM+PM*F(j,416))
        assert k > 0
        u = rounded(z*PM*power(z,573470)*(a0+b0*u +
                    F(j,416*512*992)*(a2+b2*u))/k)
    return rounded(upfront*u)


def completeness(sums):
    p = weights(sums)
    qq = [power(1-t, r) for t, r in zip(p,R)]
    w = [ceil(I*fr) for fr in qq]
    @lru_cache(None)
    def pat(n,j):
        if n == 0:
            return 1
        return ((w[0]+w[2]+w[3]+19+992*j)*pat(n-1,j) + w[1]*pat(n-1,j+1))
    tail = F(2**256*pat(20,0), (7*I//8)**20)
    assert tail < F(1,2**145)
    assert all(fr <= F(1,2**b) for fr,b in zip(qq,(22,22,29,90)))
    # 7 is the log2 binomial factor per rejected prefix (BudgetsCapCore:1131).
    assert min((b-7)*(n//32) for b,n in zip((22,22,29,90),(I,992*512*416,512*416,416))) >= 299
    # PRTail:214. Use an exponential Markov bound on each of the two
    # large prefix populations; the old rounded success exponents no longer hold.
    for n,k,t,fr in [(I,80000,2,qq[0]),(992*512*416,200,4,qq[1])]:
        assert power(1+(t-1)*fr,n)*2**164 < t**k
    assert comb(512*416,18)*qq[2]**18 < F(1,2**164)
    assert comb(416,2)*qq[3]**2 < F(1,2**161)
    return w, tail, qq


def right_cap(bits, keep):
    return max(32768, (1 << bits)*128//keep)


def cost_config(bits, two_sided):
    conf = {}
    for l,k in zip((0,1,3),bits):
        if k:
            keep = 1 << (k//2) if two_sided else 1
            c = ([5,5,0,3] if two_sided else [4,4,0,2])[l]
            conf[l] = (c,k,keep,right_cap(k,keep))
    return conf


if __name__ == "__main__":
    sums = [s-1 for s in V]
    cfg = cost_config((16,16,16), True)
    z, zk = zupper(3744996), zupper(395263)
    print("wire bits, bytes, comp ceiling, log2(cardinality):", layout((16,16,16)))
    old, new = weights(V), weights(sums)
    assert ranks(43,22,418)==4235435847296044771504420980982282
    assert ranks(54,21,463)==5652600696607738799076933501211086
    for w,l,v in ((43,22,417),(54,21,462)):
        print("ranks", w,l,v,ranks(w,l,v))
    print("extra mean uncapped WOTS trials on four fresh scans:",float(sum(1/n-1/o for o,n in zip(old,new))))
    ideal_mean = sum(1/q for q in stage_probs(16,256))
    print("two-list mean; joins at 5 and 3:",*(float(v*ideal_mean) for v in (1,5,3)))
    print("ideal uncapped search moment factors (5,3 sign; 3 keygen):",
          *(float(search(s,c,16,256,32768,False)) for s,c in ((z,5),(z,3),(zk,3))))
    print("capped IID search moment factors (same order):",
          *(float(capped_iid_search(s,c,16,256,512,32768)) for s,c in ((z,5),(z,3),(zk,3))))
    kg = rounded(power(zk,392639)*search(zk,*cfg[3]))
    print("keygen upper:",float(kg))
    for n in (1,20):
        sg = sign(sums,cfg,n)
        print("sign envelope; repetitions",n,float(sg))
        assert sg < 65536
    assert kg < 65536
    w, tail, qq = completeness(sums)
    print("range failure bits (display); Ncap weights; all-message cap bits:",[-log2(float(q)) for q in qq],w,-log2(tail))
    eps = 4*(32768+1)*MA
    assert (1-F(65536-255,65536)*(1-eps)) <= F(1,256)
    assert F(1,256)*(1-eps) >= F(1,257)
    pad_fail = TREES*(F(2**512,256**257)+power(F(256,257),32768))
    assert pad_fail < F(1,2**156)
    assert pad_fail+tail+F(4,2**299)+F(1,2**150) < F(1,2**128)
    print("pad search all-address failure < 2^-156; tree count:",TREES)
    for bits,balanced,decs in [
        ((8,0,0),False,(0,0,0,0)), ((8,8,0),False,(0,0,1,0)),
        ((8,8,8),False,(0,0,1,1)), ((11,11,10),False,(1,1,0,1)),
        ((16,16,0),True,(1,1,1,0)), ((16,0,0),True,(0,0,1,0)),
    ]:
        cfg = cost_config(bits,balanced)
        ns = [v-d for v,d in zip(V,decs)]
        # For a long one-sided scan E[z^(20*c*G)] can diverge before capping.
        # Such rows use a per-signature cache of the chosen tweak for each tree.
        mg = sign(ns,cfg,1)
        key = power(zk,392639)*(search(zk,*cfg[3]) if 3 in cfg else 1)
        print("neighbor",bits,"balanced",balanced,"S,comp cap",layout(bits)[1:3],
              "used",2322-sum(decs),"sign/keygen upper",float(mg),float(key))
        assert mg < 65536 and key < 65536
    # Old proof stage sums. The exported theorem is deliberately weaker.
    post_bgs = 69252 + 1 + 337000 + 11
    post_msg = 1+60+1+2+1+362+35+1+92000+post_bgs
    total = 1+49000+1+22+130+post_msg+1
    print("cycles from components: post-BGS, post-message, total, slack",post_bgs,post_msg,total,566400-total)
    # One-sided family only: a successful run costs the old full-tree work;
    # reuse candidate zero at each address. Every fresh test hits with at most
    # 2^-bits; a cached miss cannot improve this. E[trials] >= Pr[hit]*2^bits.
    # A 2827-byte wire needs >=40 omitted bits. 11 at top fails keygen by Jensen;
    # with <=10 there, b0+b1 >= 30 gives 2^b0+2^b1 >= 2*2^15.
    good = 1-F(1,2**128)
    assert good*(392639+2*(2**11-1)) > 395263
    fixed_blocks = 392639+573470+sum(BUILD)
    assert fixed_blocks == 3415132
    assert good*(fixed_blocks+1/PM+4*(2*2**15-2)) > 3744996
