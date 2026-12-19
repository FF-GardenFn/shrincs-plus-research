"""Local cost arrays and capped powers on integer and projective grids."""
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement, permutations
from math import comb, factorial, prod, gcd, lcm
try:
    from math import sumprod
except ImportError:  # Python 3.9 through 3.11
    from operator import mul

    def sumprod(a, b):
        return sum(map(mul, a, b))


from octopus import accepted, sizes
from selection import local_terms


@lru_cache(None)
def grid_weights(degree, cap):
    """For deg f <= degree, sum(w*f(x)) = degree! * sum(f[0:cap+1])."""
    points = range(-degree//2, -degree//2 + degree + 1)
    result = []
    for i, x in enumerate(points):
        poly = [1]
        for y in points:
            if y != x:
                poly = [a - b*y for a, b in zip([0] + poly, poly + [0])]
        w = (-1)**(degree - i) * comb(degree, i) * sum(poly[:cap + 1])
        if w:
            result.append((x, w))
    for j in range(degree + 1):
        assert sum(w * x**j for x, w in result) == factorial(degree) * (j <= cap)
    return result


def tensor(p, r, low, width):
    """One coordinate, with r histories. Last axis is the target cost."""
    indices = list(combinations_with_replacement(range(width), r))
    rows = [[0]*width for _ in indices]
    for weight, F, H in local_terms(p.t, p.k, p.D):
        h = H[low:]
        sparse = [(i, x * weight) for i, x in enumerate(F[low:]) if x]
        for row, ix in zip(rows, indices):
            m = prod(h[i] for i in ix)
            for j, x in sparse:
                row[j] += x*m
    dense = [None] * width**r
    for ix, values in zip(indices, rows):
        assert min(values) >= 0
        for perm in set(permutations(ix)):
            index = 0
            for i in perm:
                index = width*index + i
            dense[index] = values
    return [v for row in dense for v in row]


def collapse(flat, width, x):
    """Evaluate one history variable by Horner's rule."""
    step = len(flat) // width
    z = flat[-step:]
    for offset in range(len(flat) - 2*step, -1, -step):
        for i in range(step):
            z[i] = z[i]*x + flat[i + offset]
    return z


def fourth_mass(poly, cap):
    """Truncated coefficient sum of poly**4, pairing two coordinates at a time."""
    pair = [0] * (2*len(poly) - 1)
    for i, a in enumerate(poly):
        pair[2*i] += a*a
        twice = 2*a
        for j in range(i):
            pair[i + j] += twice * poly[j]
    prefix = 0
    answer = 0
    for i, x in enumerate(pair):
        prefix += x
        if 0 <= cap - i < len(pair):
            answer += prefix * pair[cap - i]
    if cap >= len(pair):
        answer += prefix * sum(pair[:cap - len(pair) + 1])
    return answer


def square(v, cap):
    out = [0] * min(2*len(v)-1, cap+1)
    for i, a in enumerate(v):
        if 2*i <= cap:
            out[2*i] += a*a
        twice = 2*a
        for j in range(min(i, cap+1-i)):
            out[i+j] += twice*v[j]
    return out


def multiply(v, w, cap):
    # One dot product for each antidiagonal retained by the cap.
    back = w[::-1]
    n = len(w)
    out = []
    for i in range(min(len(v)+n-1, cap+1)):
        first, stop = max(0, i-n+1), min(i+1, len(v))
        start = first+n-1-i
        out.append(sumprod(v[first:stop], back[start:start+stop-first]))
    return out


def cube_sum(v, cap):
    """Cumulative cube. Sum the largest of three sorted indices by a prefix."""
    if cap < 0:
        return 0
    if cap >= 3*(len(v)-1):
        return sum(v)**3
    partial = [0] + list(accumulate(v))
    partial += [partial[-1]] * max(0, cap+2-len(partial))
    twice = [2*x for x in partial]
    offset = [z+x for z,x in zip(twice,v)]
    answer = 0
    for i in range(cap//3+1):
        a = v[i]
        # i = j <= l has one ordering at l = i and three above it.
        term = a*(3*(partial[cap-2*i+1]-partial[i])-2*a)
        # i < j <= l has three orderings at l = j and six above it.
        tail = cap+1-i
        more = 0
        for j in range(i+1, min(len(v), (cap-i)//2+1)):
            more += v[j]*(twice[tail-j]-offset[j])
        answer += a*(term+3*more)
    return answer


def power_sum(v, k, cap):
    """Sum through cap, pairing two nearly equal powers by cumulative sums."""
    d = (len(v)-1)*k
    if cap < 0:
        return 0
    if cap >= d:
        return sum(v)**k
    if k == 4:
        return fourth_mass(v, cap)
    if cap*2 >= d:
        return sum(v)**k - power_sum(v[::-1], k, d-1-cap)
    if k == 1:
        return sum(v[:cap+1])
    v = v[:cap+1]
    def power(m):
        if m == 1:
            return v
        if m % 2:
            return multiply(v, power(m-1), cap)
        return square(power(m//2), cap)
    if k == 3:
        return cube_sum(v, cap)
    if k == 9:
        return cube_sum(multiply(v, square(v,cap), cap), cap)
    if k == 7:
        twice = square(v, cap)
        left, right = multiply(v, twice, cap), square(twice, cap)
    else:
        left = power(k//2)
        right = left if k % 2 == 0 else multiply(left, v, cap)
    prefix = list(accumulate(left))
    prefix.extend([prefix[-1]] * (cap+1-len(prefix)))
    return sumprod(right, prefix[::-1][:len(right)])


def geometry(p):
    poly = sizes(p.t, p.k)[p.k]
    low = next(i for i, v in enumerate(poly) if v)
    return low, len(poly)-low, p.budget - p.K*low


def integrate(p, r, data):
    low, width, cap = geometry(p)
    assert cap >= 0
    degree = p.K*(width-1)
    grid = grid_weights(degree, cap)
    def rec(flat, left, first, run, mult):
        a = b = 0
        for i in range(first, len(grid)):
            x, w = grid[i]
            m = run+1 if i == first else 1
            assert mult % m == 0
            scale = mult//m
            v = collapse(flat, width, x)
            if left == 1:
                a += w*scale*power_sum(v, p.K, cap)
                b += w*scale*sum(v)**p.K
            else:
                c, d = rec(v, left-1, i, m, scale)
                a += w*c
                b += w*d
        return a, b
    norm = factorial(degree)**r
    den = p.n**p.K * (accepted(p)*p.D**p.K)**r
    a, b = rec(data, r, 0, 0, factorial(r))
    assert a % norm == b % norm == 0
    return Fraction(a//norm, den), Fraction(b//norm, den)


def compute(p, r):
    low, width, _ = geometry(p)
    data = tensor(p, r, low, width)
    return (sum(data), data[0], *integrate(p, r, data))


def four_coordinates(p, r, probe=None):
    """Introductory count, with an optional probe of the uncapped array."""
    assert p.K == 4
    low, width, _ = geometry(p)
    data = tensor(p, r, low, width)
    if probe is not None:
        probe(data, width)
    return integrate(p, r, data)


def nodes():
    """One representative per rational direction, including infinity."""
    yield (1,0)
    h=1
    while True:
        for y in range(1,h+1):
            for x in range(-h,h+1):
                if max(abs(x),y)==h and gcd(x,y)==1:
                    yield x,y
        h+=1


@lru_cache(None)
def grid(degree, cap, width):
    source=nodes()
    points=[next(source) for _ in range(degree+1)]
    weights=[]
    for i,(x,y) in enumerate(points):
        poly=[1]
        den=1
        for j,(u,v) in enumerate(points):
            if i!=j:
                den*=v*x-u*y
                poly=[a*v-b*u for a,b in zip([0]+poly,poly+[0])]
        weights.append(Fraction(sum(poly[:cap+1]),den))
    norm=lcm(*(v.denominator for v in weights))
    items=[(x,y,int(w*norm)) for (x,y),w in zip(points,weights) if w]
    for j in range(degree+1):
        assert sum(w*x**j*y**(degree-j) for x,y,w in items)==norm*(j<=cap)
    return [(tuple(x**j*y**(width-j-1) for j in range(width)),w)
            for x,y,w in reversed(items)],norm


def columns(data,width):
    step=len(data)//width
    return [data[i::step] for i in range(step)]


def evaluate(cols, powers):
    return [sumprod(v, powers) for v in cols]


def contract(p,r,data):
    _,width,cap=geometry(p)
    points,norm=grid(p.K*(width-1),cap,width)
    def rec(flat, left, first, repeat, mult):
        cols=columns(flat,width)
        a=b=0
        for i in range(first,len(points)):
            powers,w=points[i]
            copies=repeat+1 if i==first else 1
            assert mult%copies==0
            scale=mult//copies
            v=evaluate(cols,powers)
            if left==1:
                a+=w*scale*power_sum(v,p.K,cap)
                b+=w*scale*sum(v)**p.K
            else:
                x,y=rec(v,left-1,i,copies,scale)
                a+=w*x
                b+=w*y
        return a,b
    a,b=rec(data,r,0,0,factorial(r))
    power=norm**r
    assert a%power==b%power==0
    den=p.n**p.K*(accepted(p)*p.D**p.K)**r
    return Fraction(a//power,den),Fraction(b//power,den)


def projective_count(p,r):
    low,width,_=geometry(p)
    data=tensor(p,r,low,width)
    return sum(data),data[0],*contract(p,r,data)
