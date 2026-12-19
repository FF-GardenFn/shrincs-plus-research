"""Coverage under fixed prefix sharing. Run with Python 3.9+ (standard library).

The pure routing identity requires a common conditional coverage curve C(r).
The adaptive example shows what changes when the curve depends on the policy.
The models work with finite disclosure sets. They omit cryptographic operations.

References
  Ren and Yu, https://eprint.iacr.org/2026/2502, section 3.5 (plain GS example)
  Ren et al., https://eprint.iacr.org/2026/1328, section 4.2 (BPORS+FP)
  https://github.com/FF-GardenFn/shrincs-plus-research/tree/main/proposal/shared-certificate
"""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def check(ok, msg):
    if not ok:
        raise AssertionError(msg)


def curvature(c, r):
    return c[r+2] - 2*c[r+1] + c[r]


def weights(ind, group, m):
    """Equal means allow computing positive-part differences from left tails."""
    diff_cdf = weight = 0
    for r in range(m):
        diff_cdf += group[r] - ind[r]
        weight += diff_cdf
        yield weight


def two_visits(name, covered, alone, joint_only, both, total):
    """Two raw past routes, four addresses, one shared bit, uniform target."""
    c = [F(0), F(alone), F(covered, total)]
    check(curvature(c, 0) == F(joint_only - both, total), 'event split')
    independent = [F(9,16), F(6,16), F(1,16)]
    grouped = [F(5,8), F(1,4), F(1,8)]
    mix = lambda law: sum(x*y for x,y in zip(c, law))
    p0, p1 = mix(independent), mix(grouped)
    check(p1-p0 == curvature(c, 0)/16, 'pair identity')
    print(name)
    print('  C(0), C(1), C(2) =', *(str(x) for x in c))
    print('  need both, each sufficient, total =', joint_only, both, total)
    print('  independent, grouped, difference =', p0, p1, p1-p0)
    return c


def guarded_sharing():
    # A history discloses one guard per layer. Symmetry fixes the target.
    # These are the route and three indexed conditions in Ren and Yu, section 3.5, before Eq. (7).
    histories = list(product(range(4), range(2), range(2), range(2)))
    def mask(hist):
        o,x,y,z = hist
        return int((o,x)==(2,1)) + 2*int((x,y)==(1,0)) + 4*int((y,z)==(0,1))
    marks = list(map(mask, histories))
    unions = [a | b for a,b in product(marks, repeat=2)]
    joint = sum(a!=7 and b!=7 and (a|b)==7 for a,b in product(marks, repeat=2))
    both = sum(a==b==7 for a,b in product(marks, repeat=2))
    c = two_visits('Guarded sharing, fixed target (2,1,0,1)', unions.count(7),
                   F(marks.count(7),32), joint, both, len(unions))
    check((c[1],c[2])==(F(1,32),F(89,1024)),'GS coverage at one and two histories')
    check((joint,both)==(26,1),'GS pair counts')
    # A one-guard control. In this case the first two hits can only overlap.
    two_visits('Single one-of-two disclosure, fixed target', 3, F(1,2), 0, 1, 4)


def bpors():
    # Ideal BPORS+FP, K=2, B=1, k=2, t=4, m_max=5. The two outer paths cost 2.
    # A pair of siblings needs 1 further node, a split pair needs 2.
    choices = list(product(range(2),combinations(range(4),2)))
    def raw(pair):
        cost, bits = 2, 0
        for coord,(bucket,(a,b)) in enumerate(pair):
            cost += 1 if a//2 == b//2 else 2
            offset = 8*coord + 4*bucket
            bits |= (1<<(offset+a)) | (1<<(offset+b))
        return bits, cost <= 5
    candidates = list(map(raw,product(choices, repeat=2)))
    good = [m for m,ok in candidates if ok]
    check((len(candidates),len(good))==(144,80),'BPORS input counts')
    covered = accepted_covered = need_both = either_alone = 0
    for a,b in product(good,repeat=2):
        for target,accepted in candidates:
            if target & (a|b) != target:
                continue
            covered += 1
            if accepted:
                accepted_covered += 1
                one, two = (target & a)==target,(target & b)==target
                need_both += (not one and not two)
                either_alone += one and two
    total = len(candidates)*len(good)**2
    check((covered,accepted_covered,total)==(43600,31312,921600),'BPORS enumeration')
    c1 = F(sum(ok and (a & t)==t for a in good for t,ok in candidates),
           len(good)*len(candidates))
    c = two_visits('BPORS+FP toy, independent raw target', accepted_covered,c1,
                   need_both,either_alone,total)
    # Second method. For every subset of required secrets, count how often
    # ONE accepted disclosure misses it. Inclusion-exclusion uses its r-th power.
    terms = Counter()
    for target in good:
        subset = target
        while True:
            misses = sum((a & subset)==0 for a in good)
            terms[misses] += (-1)**bin(subset).count('1')
            if subset==0:
                break
            subset = (subset-1)&target
    for r in range(3):
        ie = sum(coef*F(j,len(good))**r for j,coef in terms.items())/len(candidates)
        check(ie==c[r],'BPORS inclusion-exclusion')
    print('  P(cover), P(accept)*P(cover), P(accept and cover) =',
          F(covered,total),F(len(good),len(candidates))*F(covered,total),c[2])
    # Ren, Zhang and Yu, Theorem 1: beta^K, beta = E[C(min(kR,t),k)/C(t,k)], R ~ Bin(q0, 2^-B).
    K, B, k, t, q0 = 2, 1, 2, 4, 2
    beta = sum(comb(q0,r)*F(1,2**B)**r*(1-F(1,2**B))**(q0-r)*F(comb(min(k*r,t),k),comb(t,k))
               for r in range(q0+1))
    check(c[2] <= F(covered,total) <= beta**K == F(1,9),'Theorem 1 at the toy parameters')
    print('  Theorem 1 upper bound =', beta**K)


def exact_group_checks():
    # Exhaust all count laws on this small grid by polynomial convolution.
    def convolve(a,b):
        out = [F(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j] += x*y
        return out
    def binomial(size,p):
        return [comb(size,j)*p**j*(1-p)**(size-j) for j in range(size+1)]
    checked = 0
    for h in range(1,5):
        for b in range(h+1):
            for n in range(2,10):
                for size in range(1,n+1):
                    p, match = F(1,2**h), F(1,2**b)
                    ind = binomial(n,p)
                    group, pairs = [F(1)],0
                    for start in range(0,n,size):
                        s = min(size,n-start)
                        block = [match*x for x in binomial(s,p/match)]
                        block[0] += 1-match
                        group = convolve(group,block)
                        pairs += comb(s,2)
                    w = list(weights(ind,group,n-1))
                    check(min(w)>=0,'negative weight')
                    check(sum(w)==pairs*p*p*(2**b-1),'weight sum')
                    for c in [[F(r%3,3) for r in range(n+1)],
                              [(1-F(3,4)**r)**3 for r in range(n+1)]]:
                        lhs = sum((a-bb)*f for a,bb,f in zip(group,ind,c))
                        rhs = sum(v*curvature(c,r) for r,v in enumerate(w))
                        check(lhs==rhs,'finite difference expansion')
                    checked += 1
    print('Exact small routing-law checks passed =',checked)


def adaptive_control():
    """Independent target bit. Reveal a third bit iff the first two agree, or differ."""
    def run(continue_on_equal):
        visits, hits = Counter(), Counter()
        for a, b, c, target in product(range(2), repeat=4):
            seq = (a,b,c) if (a == b) == continue_on_equal else (a,b)
            visits[len(seq)] += 1
            hits[len(seq)] += int(target in seq)
        law = {r: F(v,16) for r,v in visits.items()}
        curve = {r: F(hits[r],visits[r]) for r in visits}
        return law,curve,F(sum(hits.values()),16)
    law_a,ca,sa = run(True)
    law_b,cb,sb = run(False)
    check(law_a == law_b == {2:F(1,2),3:F(1,2)},'stopping laws')
    check(sa==F(7,8) and sb==F(3,4),'adaptive cover')
    check(sa-sb==sum(law_a[r]*(ca[r]-cb[r]) for r in law_a),'policy effect')
    print('Adaptive example, same count law. Coverage =',sa,'and',sb)


def power_coeffs(g,n,m):
    """Coefficients 0..m-1 of g(z)^n. Use g f' = n g' f."""
    f = [g[0]**n]
    for k in range(1,m):
        v = sum(((n+1)*j-k)*g[j]*f[k-j] for j in range(1,min(k+1,len(g))))
        f.append(v/(k*g[0]))
    return f


def draft(precision,verbose):
    with localcontext() as ctx:
        ctx.prec = precision
        n,h,b,c,k,a = 2**40,45,9,20,10,13
        groups,rem = divmod(n,c)
        p, match, q = D(2)**(-h),D(2)**(-b),D(2)**(b-h)
        miss = 1-D(2)**(-a)
        def block(z,s):
            return 1-match+match*(1-q+q*z)**s
        def full(z):
            return block(z,c)**groups*block(z,rem)
        def ordinary(z):
            return (1-p+p*z)**n
        def fors(g):
            return sum((-1)**j*comb(k,j)*g(miss**j) for j in range(k+1))
        independent,grouped = fors(ordinary),fors(full)
        delta = grouped-independent
        m = 24
        def coeffs(s):
            g = [match*comb(s,j)*q**j*(1-q)**(s-j) for j in range(s+1)]
            g[0] += 1-match
            return g
        left, right = power_coeffs(coeffs(c),groups,m),coeffs(rem)
        g = [sum(left[r-j]*right[j] for j in range(min(r,rem)+1)) for r in range(m)]
        ind = power_coeffs([1-p,p],n,m)
        w = list(weights(ind,g,m))
        curve = [(1-miss**r)**k for r in range(m+2)]
        pieces = [v*curvature(curve,r) for r,v in enumerate(w)]
        # For monotone coverage |Delta^2 C| <= 1. The tail r >= m is bounded by
        # E[choose((R_group-m)_+,2)] <= E[x^R_group] / x^(m+2) for x >= 3.
        x = D(512)
        tail_bound = full(x)/(x**(m+2))
        pair_mass = (groups*comb(c,2)+comb(rem,2))*p**2*(2**b-1)
        check(min(w)>=0,'numerical loss of precision in weights')
        check(abs(sum(pieces)-delta)<tail_bound,'FORS coverage expansion')
        check(abs(sum(w)-pair_mass)<tail_bound,'FORS integrated weights')
        loss = (grouped/independent).ln()/D(2).ln()
        if verbose:
            print('Draft FORS. Fixed groups of 20 and one final group of',rem)
            for key,v in [('independent',independent),('grouped',grouped)]:
                print(f'  {key:12s} probability {v:.16E}  -log2 {-v.ln()/D(2).ln():.15f}')
            print(f'  increase {delta:.12E}  difference in bits {loss:.12E}')
            print(f'  sum of weights {pair_mass:.12E}')
            print('  r       weight          second difference      fraction of increase')
            for r in range(7):
                print(f'  {r}  {w[r]:.8E}     {curvature(curve,r):.8E}          {100*pieces[r]/delta:.8f}%')
            print(f'  r=0,1,2 combined {100*sum(pieces[:3])/delta:.9f}%')
            print(f'  upper bound for omitted r >= {m} (numerical) {tail_bound:.4E}')
        return tuple(format(v,'.22E') for v in [independent,grouped,loss,*pieces[:4]])


def main():
    guarded_sharing()
    bpors()
    adaptive_control()
    exact_group_checks()
    check(draft(128,False)==draft(190,True),'decimal precision disagreement')
    print('All checks passed. Draft results use high precision, not interval arithmetic.')


if __name__ == '__main__':
    main()
