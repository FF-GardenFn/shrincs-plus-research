"""Classical fresh-target FORS coverage only. No signature or attack code.

Exact evaluations use the probability generating function (PGF) of prior
visits to a uniform target address. See RUNS.md for the adaptive bounds.
"""
from decimal import Decimal as Z, localcontext
from math import ceil, comb, floor, log2

Q, T, K = 2**40, 8192, 10
CAPS = (2, 5, 20, 100, 1000)
def partitions(order):
    row = [1]
    for _ in range(order):
        row = [0] + [row[j-1] + j*(row[j] if j < len(row) else 0)
                     for j in range(1,len(row)+1)]
    return row


TEN, TWENTY = partitions(K), partitions(2*K)


def coverage(pgf):
    a = 1 - Z(1)/T
    terms = [(-1)**j * comb(K,j) * pgf(a**j) for j in range(K+1)]
    return sum(terms)


def bits(p):
    return -log2(float(p))


def plain(n, suffix_bins):
    return coverage(lambda z: (1 + (z-1)/suffix_bins)**n)


def fixed(b, g, n, last=0):
    p, s = 1 << b, 1 << (45-b)
    def pgf(z):
        t = 1 + (z-1)/s
        return (1+(t**g-1)/p)**n * (1+(t**last-1)/p)
    return coverage(pgf)


def fair(b, g):
    n, last = divmod(Q, g)
    return fixed(b, g, n, last)


def toll(n, fraction):
    # Binomial tail: count among n iid starts <= mean + sqrt(2*mean*c) + c
    # except with probability <= exp(-c). Either a bad-event cost or a
    # discarded excess costs at most that probability in *absolute* coverage.
    mu = Z(n)*fraction
    return mu + (500*mu).sqrt() + 250


def count_guard(b, g):
    """Any feedback from completed signatures, no free preview, >=1 paid per start."""
    p, s = 1 << b, 1 << (45-b)
    n = Q*p//(p+g-1)
    hits = ceil(toll(n,Z(1)/p))
    # If fewer than n starts: at most g*hits in this prefix. If more:
    # at least n-hits paid slots outside it. Dominates on every history,
    # including choices based on visible suffixes. No conditioning on stops.
    maximum = min(Q, max(g*hits, Q-n+hits))
    return bits(plain(maximum, s) + Z(-250).exp())


def example(b, g, hot, conditional=False):
    """Achievable prefix-dependent size schedule: an upper bound on worst bits."""
    p, s = 1 << b, 1 << (45-b)
    fraction = Z(hot)/p
    lo, hi = 0, Q
    while lo < hi:
        n = (lo+hi+1)//2
        if n + (g-1)*toll(n,fraction) <= Q:
            lo = n
        else:
            hi = n-1
    # lo planned starts, one slot on ordinary prefixes, g on designated
    # prefixes. Stop if Q would be exceeded. Remaining capacity may be
    # spent on singletons; more exposures cannot decrease coverage.
    high = fixed(b,g,lo)
    risk = high if conditional else fraction*high + (1-fraction)*fixed(b,1,lo)
    return bits(risk - Z(-250).exp())


def moment(lam, coefficients=TEN):
    value = Z(0)
    for c in reversed(coefficients):
        value = value*lam+c
    return value


def prefix_bounds(g):
    """All decisions about size use only prefixes. Nine-bit sharing."""
    p, s = 512, 2**36
    eps = Z(g).sqrt()/2000
    mu_min = Z(Q)/(g*p)
    err = 2*p*Q*(-mu_min*eps**2/(2+eps)).exp()
    ratio = g*(1+eps)/(1-eps)
    # Max convex upper polynomial over all admissible load profiles. There
    # is an extremum with each of the 512 prefix counts at one endpoint.
    def maximum(stretch):
        return max(((k*moment(ratio*lam) + (p-k)*moment(lam))/p, k)
                   for k in range(p+1)
                   for lam in [stretch*Q/(s*(p+k*(ratio-1)))])
    max_val, winner = maximum(Z(1))
    lower = bits(max_val/T**K + err)
    attained = example(9, g, winner)

    # Full feedback: bound realized suffix occupancies for EVERY potential
    # stopping load on the same private suffix stream. No assumption that the
    # host's load choices are independent of previously exposed forest marks.
    # At a fixed load n, Y = sum_s(count_s^10)/S majorizes coverage times T^10.
    # Distinct multinomial counts have nonpositive covariance for increasing
    # powers (condition on one count); Var(Y) <= moment_20(n/S)/S.
    spacing = {2:5, 5:10, 6:10, 7:15}.get(g,20)  # parts per thousand
    stretch = 1 + Z(spacing)/1000
    ceiling = min(Q,ceil(g*(1+eps)*Q/p))
    grid, variance_sum = 1, Z(0)
    while True:
        variance_sum += moment(Z(grid)/s,TWENTY)/s
        if grid == ceiling:
            break
        grid = min(ceiling,(1000+spacing)*grid//1000+1)
    # At any random load y>0, round up to a fixed grid point u <= stretch*y.
    # E max_grid (Y-EY)_+ <= sqrt(sum_grid Var(Y)). Monotonicity of actual
    # occupancy and this uniform bound avoid conditioning on a stopping time.
    feedback = bits((maximum(stretch)[0] + variance_sum.sqrt())/T**K + err)
    assert bits(err) > 330 and feedback < lower < attained
    return lower, attained, winner, feedback


def free_previews():
    """Worst fresh-target bits if prefixes are free and sizes see only prefixes."""
    a = 1-Z(1)/T
    # h(n)=E[f(Bin(n,v))] is convex up to Q at 9 and 18 bits.
    # f''(x)=K*c^2*a^x*(1-a^x)^(K-2)*(K*a^x-1), c=-ln(a).
    # On [1,L+2] replace the three variable factors by their lower bounds.
    limit = 17_000
    end = a**(limit+2)
    curvature = K*a.ln()**2 * end * (1-a)**(K-2) * (K*end-1)
    first = (1-a*a)**K - 2*(1-a)**K
    positive = min(first, curvature)
    mu = Z(Q)/(1 << (45-18))  # larger of the two upper bounds on E[R]
    tail = (limit-mu-Z(limit)*(Z(limit)/mu).ln()).exp()  # exponential binomial tail
    assert (1-tail)*positive > 2*tail  # E[second difference f] > 0
    for b in (9,18):
        print(f'CHECKED free prefixes b={b}, prefix-only worst: {b+bits(plain(Q,1<<(45-b))):.8f} bits')
    # At 27 bits one suffix namespace can be saturated. f(r) <= slope*r
    # bounds every prefix load; the optimum integer slope is next to the
    # positive solution of exp(x)=1+K*x, x=-r*ln(a).
    low, high = Z(1), Z(8)
    for _ in range(140):
        x = (low+high)/2
        if x.exp() <= 1 + K*x:
            low = x
        else:
            high = x
    r = floor(-low / a.ln())
    slope = max((1-a**i)**K/i for i in (r,r+1))
    b, s = 27, 1 << 18
    conservative = bits(slope*Q/(1 << 45))
    hot = round(Q/(s*r))
    n, extra = divmod(Q,hot)
    reached = bits(((hot-extra)*plain(n,s) + extra*plain(n+1,s))/(1 << b))
    assert conservative <= reached
    print(f'CHECKED free prefixes b=27, prefix-only worst: [{floor(10000*conservative)/10000:.4f},'
          f'{ceil(10000*reached)/10000:.4f}] bits; equal allocation over {hot} prefixes attains {reached:.8f}')


def main():
    with localcontext() as ctx:
        # Alternating terms are O(1); residuals can be around 2^-130.
        # Recompute the PGF grid at two precisions, and independently check the
        # independent-route calibration by a positive-term binomial mass sum.
        ctx.prec = 100
        first = {g: [fair(b,g) for b in (9,18,27)] for g in CAPS}
        ctx.prec = 145
        raw = plain(Q, 1 << 45)
        p0 = (1-Z(1)/2**45)**Q
        check = Z(0)
        for r in range(1,91):
            p0 *= Z(Q-r+1)/(r*(2**45-1))
            check += p0 * (1-(1-Z(1)/T)**r)**K
        assert p0 < Z('1e-260') and abs(check-raw) < Z('1e-113')
        assert round(bits(raw),8) == 130.23771822
        print(f'CHECKED independent: {bits(raw):.11f} bits')
        for g in CAPS:
            row = [fair(b,g) for b in (9,18,27)]
            assert all(abs(x-y) < Z('1e-78') for x,y in zip(first[g], row))
            if g == 20:
                assert round(bits(row[0]),8) == 130.23771820
            print(f'CHECKED fair g={g}: ' + ' / '.join(f'{bits(x):.11f}' for x in row))
        for g in (*CAPS, 6, 7):
            lower, upper, hot, feedback = prefix_bounds(g)
            # Outward round to hundredths for the report (widening intervals).
            count = count_guard(9,g)
            known = example(9,g,1,conditional=True)
            print(f'CHECKED append g={g}: prefix-only [{floor(100*lower)/100:.2f},{ceil(100*upper)/100:.2f}]'
                  f' (favored={hot}/512); full feedback [{floor(100*max(count,feedback))/100:.2f},{ceil(100*upper)/100:.2f}]'
                  f'; prefix known before requests [{floor(100*count)/100:.2f},{ceil(100*known)/100:.2f}]'
                  f'; single favored prefix <= {example(9,g,1):.5f} bits')
        for b in (9,18,27):
            p = plain(Q, 1 << (45-b))
            near = f'{bits(p):.8f}' if b != 27 else '< 1e-220'
            if b == 27:
                # Union bound on a missing target tree mark; the PGF rounds to 1.
                miss = K * (-Z(Q) / (2**(45-b)*T)).exp()
                assert miss / (1-miss) / Z(2).ln() < Z('1e-220')
            print(f'CHECKED all accepted in one {b}-bit prefix: conditional {near}, uniform target {b+bits(p):.8f};'
                  f' mean visits there={2**(b-5)}')
        free_previews()
        # If broader feedback is allowed for the rejected deeper designs,
        # give conservative intervals, without optimizing their upper endpoints.
        for g,hot9 in zip(CAPS, (149,55,9,1,1)):
            print(f'CHECKED append g={g} any feedback; 18 / 27 bits: ' + ' / '.join(
                f'[{floor(100*count_guard(b,g))/100:.2f},{ceil(100*example(b,g,hot9*(2**b//512)))/100:.2f}]'
                for b in (18,27)))


if __name__ == '__main__':
    main()
