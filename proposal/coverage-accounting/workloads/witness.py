"""Certificates for incomplete curves, using one common curve in both routings."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, prod

from catalogue import PORS, BP, CH, pors, bucket, chains
from visits import S, up

# All endpoints and probabilities are integers in units of 1/S, unless noted.
def floor(x):
    return (x.numerator*S)//x.denominator


def ceil(x):
    return up(x.numerator*S, x.denominator)


def box(x):
    if isinstance(x, tuple):
        return floor(x[0]), ceil(x[1])
    return floor(x), ceil(x)


def mul(l, u, a, z):
    """Product [l,u] [a,z], with a >= 0. No rescaling."""
    assert 0 <= a <= z and l <= u
    return (l*a if l >= 0 else l*z, u*z if u >= 0 else u*a)


def dot(coeff, curve):
    lo = hi = 0
    for (l,u), (a,z) in zip(coeff,curve):
        x,y = mul(l,u,a,z)
        lo += x
        hi += y
    return lo//S, up(hi,S)


def differences(curve):
    return [(x-2*v+z,y-2*u+t) for (x,y),(u,v),(z,t) in zip(curve,curve[1:],curve[2:])]


def change(law):
    return [(a-y,b-x) for (x,y),(a,b) in zip(law.i,law.g)]


def singletons(A, T, length):
    # C_s(r) as a sum of first-match probabilities.
    l = u = 0
    x, y = box(F(1,T))
    out = []
    for _ in range(length):
        out.append((l,u))
        l, u = l+x, u+y
        x, y = x-up(x,A), y-y//A
    return out


def pors_counts(t, k, m):
    """Lift a small tree by doubling leaves. Large odd cores use CDF dominance."""
    tree = pors.trees.Tree(t,k)
    mask = (1 << ((m+1)*tree.bits))-1
    def count(x):
        return (x & mask) % (tree.y-1)

    def lift(row, marked):
        top = min(k,2*len(row)-2)
        def term(i,j):
            n = comb(i,j-i) << (2*i-j)
            if marked and i:
                n, rem = divmod(n*j,2*i)
                assert not rem
            return row[i]*n << (tree.bits*(2*i-j))
        return tuple(sum(term(i,j) for i in range((j+1)//2,min(j+1,len(row)))) & mask
                     for j in range(top+1))

    def dominate(x,y):
        # Entrywise maxima of cumulative counts, then take first differences.
        if x == y:
            return x
        limit = tree.y-1
        a = b = last = z = pos = 0
        while x or y:
            a += x & limit
            b += y & limit
            x >>= tree.bits
            y >>= tree.bits
            cur = max(a,b)
            z += (cur-last) << pos
            last = cur
            pos += tree.bits
        return z

    @lru_cache(None)
    def visit(n):
        if n == 1:
            return tree.unmarked, (0,1)
        if n%2 == 0:
            row, mark = visit(n//2)
            return lift(row,False), lift(mark,True)
        a,b = pors.trees.split(n)
        left,x = visit(a)
        right,y = visit(b)
        def join(v,w):
            return tuple(z & mask for z in tree.join(v,w))
        return join(left,right),tuple(map(dominate,join(x,right),join(left,y)))

    base, leaves = visit(t)
    A = count(base[k])
    assert A
    maximum = count(leaves[k])
    a,b = pors.trees.split(t)
    left,right = visit(a)[0],visit(b)[0]
    swap = 0
    for i in range(1,k):
        if i < len(left) and k-i < len(right):
            n = count(left[i]*right[k-i])
            swap += n*max(0,n-comb(a,i)-comb(b,k-i)+1)
    visit.cache_clear()
    return A,F(maximum,A),F(swap,A*A)


def bp_counts(p):
    """Enumerate leaf orbits in a single coordinate and enforce the global budget."""
    o = bucket.octopus
    total = o.accepted(p)
    rest = [o.sizes(p.t,p.k)[p.k]]*(p.K-1)
    @lru_cache(None)
    def mark(n):
        if n == 1:
            return [((),(1,))]
        a,b = o.split(n)
        def side(l,r):
            return [o.join(x,o.sizes(r,p.k),p.k) for x in mark(l)]
        return side(a,b)+([] if a == b else side(b,a))
    peak = max(o.mass(rest+[row[p.k]],p.budget) for row in mark(p.t))
    mark.cache_clear()
    # Pair complementary ways of choosing whole coordinates.
    swap = sum(comb(p.K,j)*(p.D-1)**j*((1 << (j-1))-1) for j in range(2,p.K+1))
    return total*p.D**p.K, F(peak,p.D*total), F(swap,p.D**p.K)


def assignment_caps(K,D,k,t,child=None):
    """Coefficients on the binomial basis of the uncapped virtual count."""
    if child is None:
        v = [comb(k*n,k) for n in range(k+1)]
        coef = [sum((-1)**(j-a)*comb(j,a)*v[a] for a in range(j+1))
                for j in range(k+1)]
        den = comb(t,k)
    else:
        mod = chains.comparisons
        u = mod.virtual(k,child.c,child.E).copy()
        assert u.pop((0,0)) == child.N
        coef = [0]
        power = {(0,0):1}
        for j in range(1,k+1):
            power = mod.product_poly(power,u,k,child.E)
            coef.append(power[k,child.E]*child.N**(k-j))
        den = child.D*child.N**k
    v = [coef[j]*D**(k-j) for j in range(k+1)]
    values = [sum(comb(n,j)*z for j,z in enumerate(v))**K for n in range(K*k+1)]
    den = (den*D**k)**K
    result = []
    while values:
        result.append(F(values[0],den))
        values = [z-x for x,z in zip(values,values[1:])]
    assert min(result) >= 0
    return result


def assignment_floor(t,k,tau,rate,length,K=1,D=1):
    """Lower expectation by assigning target leaves to providers, DETAILS §4."""
    # For s assigned leaves, bound the conditional mean number of duplicates.
    a = [S]
    for s in range(1,k+1):
        n = k-s
        expected = sum(min(1,F(comb(n,l)**2,comb(t-s,l))/tau) for l in range(1,n+1))
        base = expected//1
        keep = F(1,1 << base)/(1+expected-base)
        a.append(floor(keep*F(comb(k,s),D*comb(t,s))))
    # For an empty part there is no conditioning and the mean is at most k*rate.
    empty = k*rate if K==1 else sum(min(1,F(comb(k,l)**2,comb(t,l))/tau)
                                        for l in range(1,k+1))/F(D)
    b = empty//1
    a[0] = floor(F(1,1 << b)/(1+empty-b))
    # Exponential generating function for labelled target leaves.
    v = [S]+[0]*k
    mult = [[a[j]*comb(i,j) for j in range(i+1)] for i in range(k+1)]
    out = []
    for _ in range(length):
        out.append(v[k]**K*tau.numerator//(tau.denominator*S**(K-1)))
        v = [sum(x*v[i-j] for j,x in enumerate(row))//S for i,row in enumerate(mult)]
    return out


def make_data(s, prefix, upper):
    p = s.obj
    t, k = s.parameters['t'],s.parameters['k']
    length = len(upper)
    extra = [0]*length
    if s.scheme == PORS:
        K = D = 1
        T = comb(t,k)
        A, rate, swap = pors_counts(t,k,s.parameters['m_max'])
        tau = F(A,T)
        if s.obj:
            printed = F(s.obj)
            assert abs(printed-tau)*2 <= F('1e'+s.obj.split('e')[1])/100
        extra = assignment_floor(t,k,tau,rate,length)
    elif s.scheme == BP:
        K,D,T = p.K,p.D,p.omega
        A,rate,swap = bp_counts(p)
        extra = assignment_floor(t,k,F(A,T),rate,length,K,D)
    else:
        assert s.scheme == CH
        K,D = p.K,p.child.B
        T = (p.child.D*D)**K
        A = prod(chains.counts.support_total(p.child,n,m)*(p.child.N*D)**n
                 for n,m in p.blocks)
        rate, swap = F(1,D), F(0)
    assert 1 < A <= T and 0 < rate <= 1
    caps = assignment_caps(K,D,k,t,p.child if s.scheme == CH else None)
    assert caps[1] == F(1,T)
    if not prefix:
        prefix = [F(0), F(1,T)]
    assert prefix[1] == caps[1]
    known = {i:box(v) for i,v in enumerate(prefix) if v is not None}
    through = next((i for i,v in enumerate(prefix) if v is None or isinstance(v,tuple)),len(prefix))-1
    singles = singletons(A,T,length)
    masses = []
    lo = [x for x,y in singles]
    hi = [y for x,y in singles]
    for j in range(2, len(caps)):
        # An identical outsider is excluded separately. All other conflicts
        # require a hit on at least one of the at most j chosen pivots.
        prob = max(F(0), 1-j*rate-F(1,A))
        l = floor(swap/T) if j==2 else 0
        u = ceil(caps[j])
        if j < length:
            u = min(u,upper[j][1])
            l = max(l,extra[j]-hi[j])
        if j in known and j < length:
            l,u = max(l,known[j][0]-hi[j]), min(u,known[j][1]-lo[j])
        assert 0 <= l <= u
        powers = [S]
        z = floor(prob)
        for n in range(j,length):
            w = comb(n,j)
            lo[n] += w*l*powers[-1]//S
            hi[n] += w*u
            powers.append(powers[-1]*z//S)
        masses.append((j,l,u,powers))
    curve = []
    for r in range(length):
        a, b = max(extra[r],lo[r],curve[-1][0] if r else 0), min(upper[r][1],hi[r],ceil(F(A,T)))
        if r in known:
            a,b = max(a,known[r][0]), min(b,known[r][1])
        assert 0 <= a <= b, (s.key,r,a,b)
        curve.append((a,b))
    return curve, singles, masses, through, (A,T,rate)


def pair_certificate(A,T,rate,items,second):
    """Last strict index supplied by the Bernoulli lower bound alone."""
    a2 = second-F(2*A-1,A*T)
    if a2<=F(1,A*T):
        return -1
    alpha = items*rate+F(1,A)
    cutoff = up(1-1/(T*A*a2),3*alpha)-1
    assert (1-3*cutoff*alpha)*a2 > F(1,T*A) >= (1-3*(cutoff+1)*alpha)*a2
    return cutoff


def fractional(base, parts, high, minimum=0):
    """Extreme of an affine ratio with a floor on the true denominator.

    Use capacities in increasing (lower) or decreasing (upper) slope order.
    Also return a lower bound on the numerator for positive slopes.
    """
    d,i = base
    assert i > 0
    cut = None
    for v,u,cap in sorted(parts,key=lambda a:F(a[0],a[1]),reverse=high):
        if i < minimum:
            if i+u*cap <= minimum and (not high or v>=0):
                d += v*cap
                i += u*cap
                continue
            if high and v < 0:
                break
            if cut is None:
                cut = F(d*u+v*(minimum-i),u)
            if (v*i-d*u)*(1 if high else -1) <= 0:
                return cut/minimum,cut
        elif (v*i-d*u)*(1 if high else -1) <= 0:
            break
        d += v*cap
        i += u*cap
    if not high:
        assert i >= minimum
    return F(d,max(i,minimum)),cut


def optimize(law, data, info):
    """Intersect direct boxes with the greedy-provider cone for the same prefix."""
    curve,singles,masses,known,stats = data
    diff = change(law)
    length = len(diff)
    il,iu = dot(law.i,singles)
    dl,du = dot(diff,singles)
    # Products of an enclosed coefficient and an enclosed path mass use S^2.
    lower,upper = [S*dl,S*iu], [S*du,S*il]
    dlow,dhigh = S*dl,S*du
    items, items_hi = [],[]
    costs = []
    nonnegative = True
    for j,l,u,powers in masses:
        if j >= length:
            continue
        a = z = x = y = 0
        for r in range(j,length):
            n = comb(r,j)
            t = powers[r-j]
            i,v = law.i[r]
            h,k = diff[r]
            a += i*n*t
            z += v*n
            x += n*(h*t if h >= 0 else h*S)
            y += n*(k*S if k >= 0 else k*t)
        a, x, y = a//S, x//S, up(y,S)
        assert y >= x and z >= a
        dlow += x*(l if x >= 0 else u)
        dhigh += y*(u if y >= 0 else l)
        lower[0] += x*l
        lower[1] += z*l
        upper[0] += y*l
        upper[1] += a*l
        if u > l:
            if z:
                items.append((x,z,u-l))
            else:
                lower[0] += min(0,x)*(u-l)
            if a:
                items_hi.append((y,a,u-l))
            else:
                upper[0] += max(0,y)*(u-l)
        costs.append(x)
        nonnegative &= x>=0
    # Independent law and difference have separate tail charges.
    lower[0] -= S*law.itail
    lower[1] += S*law.itail
    upper[0] += S*law.gtail
    (sl,su),(cl,cu) = info
    rlo,cut = fractional(lower,items,False,sl*S)
    low = max(cl,dlow//S-law.itail)
    if cut is not None and nonnegative:
        low = max(low,cut//S)
    high = min(cu,up(dhigh,S)+law.gtail)
    if rlo > 0:
        low = max(low,(sl*rlo)//1)
    # A positive affine minimum proves a positive numerator on the feasible set.
    # Otherwise only the separate lower bound is usable.
    assert low > 0
    rhi,_ = fractional(upper,items_hi,True,sl*S)
    assert rhi > 0
    high = min(high,up(su*rhi,1))
    # Intersect with the endpoint constraints on sigma and the change.
    return (sl,su),(low,high),(max(F(low,su),rlo), min(F(high,sl),rhi)),(dl-law.itail,costs)
