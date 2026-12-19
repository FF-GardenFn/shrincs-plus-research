"""Containment moments for the widest tree and bounds using positional choices."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb, prod
from itertools import accumulate
from octopus import split,sizes,accepted
from orbits import encode, decode, pair
from contraction import geometry, integrate
from curves import capacity_count
from selection import profiles


def marked(t,k,a,depth=0):
    """For all a-sets S: orbit weight, cost of S, histogram of k-sets containing S."""
    def entry(w,c,v,mask):
        return (w,c,v,mask) if depth else (w,c,v)
    if a == 0:
        yield entry(1,0,sizes(t,k)[k],0)
        return
    if a == k:
        for c,x in enumerate(sizes(t,k)[k]):
            if x:
                yield entry(x,c,(0,)*c+(1,),0)
        return
    spare = k-a
    width = (max(comb(t,j) for j in range(spare+1)).bit_length()+7)//8
    bits = 8*width
    @lru_cache(None)
    def branch(n):
        return (1,) + tuple(encode(poly,width) << (bits*(j-1))
                            for j,poly in enumerate(sizes(n,spare)[1:],1)) + (0,)*max(0,spare-n)
    def merge(f,g):
        if spare == 1:
            return (1,f[1]+g[1])
        return (1,) + tuple(f[i]+g[i]+sum(f[j]*g[i-j] for j in range(1,i))
                             for i in range(1,spare+1))
    def combine(n,m,keep):
        if n==1:
            assert not keep
            yield 0,(1,)+(0,)*spare,1,1
            return
        left,right = split(n)
        child = max(0,keep-1)
        symmetric = left == right and not keep
        def mask(l,r):
            return (l | (r << (1 << child))) if keep else 1
        for i in range(max(0,m-right),min(m,left)+1):
            j=m-i
            if symmetric and i>j:
                break
            if not i or not j:
                x,y=(left,right) if i else (right,left)
                ext = branch(y)
                for (c,f,u),w in tree(x,m,child).items():
                    occupied = mask(u,0) if i else mask(0,u)
                    yield c+1,merge(f,ext),w*(2 if symmetric else 1),occupied
            else:
                for (c,f,u),w in tree(left,i,child).items():
                    for (d,g,v),z in tree(right,j,child).items():
                        yield c+d,merge(f,g),w*z*(2 if symmetric and i!=j else 1),mask(u,v)
    @lru_cache(None)
    def tree(n,m,keep):
        rows=Counter()
        for c,f,w,u in combine(n,m,keep):
            rows[c,f,u] += w
        assert sum(rows.values()) == comb(n,m)
        return rows
    groups=Counter()
    for c,f,w,u in combine(t,a,depth):
        groups[c,f[-1],u] += w
    tree.cache_clear()
    assert sum(groups.values())==comb(t,a)
    for (c,integer,u),w in groups.items():
        if c>=spare:
            integer <<= (c-spare)*bits
        else:
            assert integer % (1 << ((spare-c)*bits)) == 0
            integer >>= (spare-c)*bits
        vec = decode(integer,width,len(sizes(t,k)[k]))
        assert sum(vec) == comb(t-a,k-a)
        yield entry(w,c,vec,u)


def matrices(p,depth=0):
    """Cost pair counts weighted by the number of covered target subsets."""
    low,n,_=geometry(p)
    poly=sizes(p.t,p.k)[p.k]
    H=[[0]*n for _ in range(n)]
    sub=[]
    for a in range(p.k+1):
        freq=[Counter() for _ in range(n)]
        split_counts=[Counter() for _ in range(n)]
        factor=(-1)**a*comb(2*p.k-a,p.k-a)
        for item in marked(p.t,p.k,a,depth):
            w,c,v = item[:3]
            sparse=[(i,x) for i,x in enumerate(v[low:]) if x]
            for i,x in sparse:
                freq[i][c]+=w*x
                if depth:
                    split_counts[i][item[3],c] += w*x
                z=w*factor*x
                row=H[i]
                for j,y in sparse:
                    row[j]+=z*y
        assert all(sum(row.values())==x*comb(p.k,a) for row,x in zip(freq,poly[low:]))
        assert all(sum(row[c] for row in freq)==v*comb(p.t-a,p.k-a)
                   for c,v in enumerate(sizes(p.t,p.k)[a]))
        sub.append(split_counts if depth else freq)
    assert all(H[i][j]>=poly[i+low]*poly[j+low] for i in range(n) for j in range(n))
    # Independent hypergeometric overlap distribution with both histories raw.
    assert sum(map(sum,H))==p.n*sum(comb(p.k,l)*comb(p.t-p.k,p.k-l)*comb(2*p.k-l,p.k)
                                    for l in range(p.k+1))
    return H,sub


def overlap_coverage(p, hits=None):
    """Exact H(2) from just the two history axes, at any coordinate count."""
    from contraction import power_sum
    from contraction import collapse, grid_weights
    from math import factorial
    low,n,cap = geometry(p)
    if hits is None:
        hits,_ = matrices(p)
    poly = sizes(p.t,p.k)[p.k][low:]
    local = [hits[i][j] + 2*(p.D-1)*x*y for i,x in enumerate(poly) for j,y in enumerate(poly)]
    degree = p.K*(n-1)
    total = sum(w*power_sum(collapse(local,n,z),p.K,cap) for z,w in grid_weights(degree,cap))
    assert total % factorial(degree) == 0
    return F(total//factorial(degree), p.n**p.K * (accepted(p)*p.D**p.K)**2)


def piece_products(p, sub, depth):
    """Pair the projected costs with the exact savings down to 'depth'."""
    low,n,_ = geometry(p)
    k = p.k
    width = ((p.n**2 * comb(2*k,k)).bit_length()+7)//8
    bits = 8*width
    extra = (2 << depth)-2  # enough to keep all shifts nonnegative
    limit = low+n+k
    masks = range(1,1 << (1 << depth))

    def active_nodes(mask):
        return {(d,i >> (depth-d)) for i in range(1 << depth) if mask >> i & 1
                for d in range(1,depth+1)}

    nodes = {u:active_nodes(u) for u in masks}
    shifts = {u:{v:bits*(extra-len(nodes[u] & nodes[v])) for v in masks} for u in masks}

    def trimmed(v):
        shift = (v & -v).bit_length()-1 if v else 0
        return v >> shift, shift

    def prepare(a, row):
        counts = [0]*limit
        polys = Counter()
        for (mask,c),v in row.items():
            counts[c] += v
            polys[mask] += v << (bits*c)
        # At threshold l the cheap bound permits a piece of cost at most l+k-a.
        cdf = list(accumulate(counts))[low+k-a:low+k-a+n]
        # Combine masks before multiplying. Disjoint masks give exact costs.
        paired = {}
        for u in masks:
            fixed = uncertain = 0
            for v,poly in polys.items():
                if u & v:
                    uncertain += poly << shifts[u][v]
                else:
                    fixed += poly << shifts[u][v]
            paired[u] = trimmed(fixed),trimmed(uncertain)
        return cdf,{u:trimmed(z) for u,z in polys.items()},paired

    data = {a:[prepare(a,row) for row in sub[a]] for a in range(1,k)}
    def multiply(i,j,weight):
        # Taking all positions from one of the two histories is always valid.
        small = [weight*((i<=l)+(j<=l)) for l in range(n)]
        packed = [0]*(k//2+1)
        for a in range(1,k):
            first,_,paired = data[a][i]
            second,right,_ = data[k-a][j]
            for l,(x,y) in enumerate(zip(first,second)):
                small[l] += x*y
            for mask,(poly,s) in right.items():
                (fixed,r),(uncertain,t) = paired[mask]
                packed[0] += (fixed*poly) << (r+s)
                packed[min(a,k-a)] += (uncertain*poly) << (t+s)
        pieces = [[0]*n for _ in packed]
        for row,poly in zip(pieces,packed):
            for c,z in enumerate(decode(poly,width,2*limit+extra)):
                if z:
                    pos = min(n-1,max(0,c-extra-2-low))
                    row[pos] += z
        pieces[0][i] += weight
        pieces[0][j] += weight
        large = list(map(sum,zip(*pieces)))
        assert small[-1] == sum(large) == weight*comb(2*k,k)
        return pieces,[b-a for a,b in zip([0]+small,small)],large
    return multiply


def positional(p, probe=None, depth=2):
    """Bounds using the selected subcosts of each history."""
    def contract(data):
        return pair(p,data) if p.K==2 else integrate(p,2,data)
    low,n,cap=geometry(p)
    poly=sizes(p.t,p.k)[p.k][low:]
    k=p.k
    depth=min(depth, p.t.bit_length()-1)
    H,sub=matrices(p,depth)
    products=piece_products(p,sub,depth)
    # A target positional choice is unique with one match. With two matches,
    # replace a k-subset of the union by a choice of k among the 2k positions.
    # Remove excess positional mass within each fixed pair of costs.
    large=[0]*n**3
    small=[0]*n**3
    levels=cohorts(p)
    for i,x in enumerate(poly):
        for j,y in enumerate(poly[:i+1]):
            offset=(i*n+j)*n
            pieces,initial,expensive=products(i,j,x*y)
            cheap,dear=improve(p,levels,i,j,pieces,initial,expensive,H[i][j],depth)
            # The one-hit cases have a fixed target cost. Keep them exact.
            for pos in (i,j):
                cheap[pos] += (p.D-1)*x*y
                dear[pos] += (p.D-1)*x*y
            for idx in (offset,(j*n+i)*n):
                small[idx:idx+n]=cheap
                large[idx:idx+n]=dear
    if probe is not None:
        probe(small,large)
    h=overlap_coverage(p,H)
    lower,u=contract(large)
    upper,u2=contract(small)
    assert u==u2==h
    from curves import independent_curves
    return lower,upper,h,independent_curves(*p[:4],3)[1][2]


def cohorts(p):
    """Rows by depth, with one cost histogram per internal node at that depth.

    Each histogram counts full openings with one distinguished leaf below
    the node. Stop once every block is a perfect tree.
    """
    low,n,_ = geometry(p)

    @lru_cache(None)
    def marked(t,m,depth):
        if depth == 0:
            return (tuple(m*x for x in sizes(t,p.k)[m]),)
        a,b=split(t)
        rows=[]
        for left,right in ((a,b),(b,a)):
            out=[[0]*len(sizes(t,p.k)[m]) for _ in range(1<<(depth-1))]
            for i in range(max(1,m-right),min(left,m)+1):
                ext=sizes(right,p.k)[m-i]
                for row,poly in zip(out,marked(left,i,depth-1)):
                    for j,x in enumerate(poly):
                        if x:
                            for l,y in enumerate(ext):
                                if y:
                                    row[j+l+(i==m)]+=x*y
            rows.extend(map(tuple,out))
        return tuple(rows)
    depth=0
    layer=[p.t]
    while any(t&(t-1) for t in layer):
        layer=[x for t in layer for x in split(t)]
        depth+=1
    # An uneven tree may need more than four levels to reach perfect blocks.
    # Keep every level through that cut, even for a shallow mask.
    arr=[]
    for d in range(depth+1):
        cells=[row[low:] for row in marked(p.t,p.k,d)]
        assert all(sum(v)==p.k*x for v,x in zip(zip(*cells),sizes(p.t,p.k)[p.k][low:]))
        arr.append(list(zip(*cells)))
    return arr


def improve(p, levels, i, j, pieces, small, large, actual, depth):
    """Enclose the true cost CDF at fixed history costs i,j by integer rows."""
    low,n,_=geometry(p)
    # For levels below the perfect-block cut, the probability that a given
    # pair stays together halves at each successive level.
    pairs = comb(2*p.k-2,p.k-2) if p.k >= 2 else 0
    moment=[sum(a*b for a,b in zip(node[i],node[j]))*pairs
            for node in levels]
    first_perfect=len(moment)-1
    total=sum(small)
    assert total==sum(large) and actual<=total
    high=list(accumulate(small))
    low_cdf=[max(0,v-(total-actual)) for v in accumulate(large)]
    # Skip a few top levels deterministically. Charge the remaining
    # common nodes to the expected number of colliding marked leaf pairs.
    for start in range(depth+1,max(5,first_perfect+1)):
        if start<first_perfect:
            budget=sum(moment[start:first_perfect])+2*moment[-1]
        else:
            den=1<<(start-first_perfect)
            budget=(2*moment[-1]+den-1)//den
        virtual=[0]*n
        for m,hist in enumerate(pieces):
            free=sum(min(m,1<<d) for d in range(depth+1,start))
            for l,v in enumerate(hist):
                virtual[max(0,l-free)]+=v
        assert sum(virtual)==total
        prefix=[0]+list(accumulate(accumulate(virtual)))
        for r in (1,2,4,8,16,32):
            for pos in range(n-r+1):
                high[pos]=min(high[pos],(prefix[pos+r]-prefix[pos]+budget)//r)
    high=[min(v,actual) for v in high]
    assert all(a<=b for a,b in zip(low_cdf,high))
    assert low_cdf[-1]==high[-1]==actual
    def increments(cdf):
        v=[b-a for a,b in zip([0]+cdf,cdf)]
        assert min(v)>=0
        return v
    return increments(high),increments(low_cdf)


def partial_overlap(p, order):
    """K=2. Partial alternating sums for H with both histories accepted."""
    assert p.K == 2 and p.t >= 2*p.k
    polys = profiles(p.t,p.k,order)
    W = p.budget+1
    moments=[]
    for a,group in enumerate(polys):
        row=[[0]*W for _ in range(W)]
        factor=comb(2*p.k-a,p.k-a)+(2*(p.D-1) if a==0 else 0)
        for (contain,_),w in group.items():
            sparse=[(i,x) for i,x in enumerate(contain[p.k][:W]) if x]
            for i,x in sparse:
                z=w*factor*x
                for j,y in sparse:
                    row[i][j]+=z*y
        moments.append(row)
    sums=[0]*(order+1)
    for a,mat in enumerate(moments):
        pref=[[0]*W for _ in range(W)]
        for i,r in enumerate(mat):
            total=0
            for j,x in enumerate(r):
                total+=x
                pref[i][j]=total+(pref[i-1][j] if i else 0)
        for b,other in enumerate(moments[:order+1-a]):
            sums[a+b]+=sum(x*pref[W-1-i][W-1-j] for i,r in enumerate(other) for j,x in enumerate(r) if x)
    den=p.n**2*(accepted(p)*p.D**2)**2
    total=0
    results=[]
    for a,m in enumerate(sums):
        total+=(-1)**a*m
        results.append(F(total,den))
    return results


def restricted(p, local):
    """Mass by active count. local includes the two one-match contributions."""
    assert p.K == 2
    low, n, cap = geometry(p)
    poly = sizes(p.t, p.k)[p.k][low:]
    completions = [sum(poly[:max(0, cap-i+1)]) for i in range(n)]
    one = [x*w for x, w in zip(poly, completions)]
    # Remove the known one-hit terms before counting double matches.
    two = [[0]*n for _ in range(n)]
    for i, x in enumerate(poly):
        for j, y in enumerate(poly):
            start = (i*n + j)*n
            row = local[start:start+n]
            assert min(row) >= 0
            extra = (p.D-1)*x*y
            row[i] -= extra
            row[j] -= extra
            # The projection routine retains the two single hits explicitly.
            assert min(row) >= 0
            for l, count in enumerate(row):
                two[i][l] += count * completions[j]
    disjoint = [sum(w*x for w,x in zip(completions, col)) for col in zip(*two)]
    assert sum(one) == accepted(p)

    def box(left, right):
        # The last axis is always the target. The other axes, if any,
        # belong to histories shared between both coordinates.
        prefix = list(accumulate(right))
        return sum(v * prefix[min(n-1, cap-i)] for i,v in enumerate(left) if i <= cap)

    def combine():
        pref = [[0]*n]
        for row in two:
            pref.append([x+y for x,y in zip(pref[-1], row)])
        both = dropped = 0
        for i, row in enumerate(two):
            if i <= cap:
                other = pref[min(n,cap-i+1)]
                both += box(row,other)
                dropped += sum(row)*sum(other)
        return both, dropped

    def scalar(left, right):
        return box(left,right), sum(left)*sum(right)

    answer = {}
    for r, misses, pair, hits in (
        (3, 3, scalar(one, disjoint), (1,2)),
        (3, 2, combine(), (2,2)),
        (4, 4, scalar(disjoint, disjoint), (2,2)),
    ):
        label = F(6*(p.D-1)**misses, p.D**(2*r))
        c, h = (label*F(v, p.n**2*accepted(p)**r) for v in pair)
        u = label*F(prod(capacity_count(p.t,p.k,m) for m in hits), p.n**2)
        assert 0 <= c <= h <= u
        old = answer.get(r, (0,0,0))
        answer[r] = tuple(x+y for x,y in zip(old, (c,h,u)))
    return answer


def additions(p, cheap, dear):
    """Active masses for the two projected local bounds. H is exact here."""
    low, high = restricted(p, dear), restricted(p, cheap)
    lower, dropped = {}, {}
    for r, (a,h,u) in low.items():
        b,y,v = high[r]
        assert a <= b <= h == y and v == u
        lower[r] = a, b, u
        dropped[r] = h, h, u
    return lower, dropped


def exhaustive(p=None):
    from collections import Counter
    from parameters import TOY
    from enumerate_small import candidates
    from contraction import tensor
    p = TOY if p is None else p
    low, n, _ = geometry(p)
    reference = restricted(p, tensor(p, 2, low, n))
    bounds = []
    positional(p, lambda x,y: bounds.extend(additions(p,x,y)))
    raw = list(candidates(p))
    # Fix both target bucket labels at zero.
    first = (1 << p.t)-1
    second = first << (p.t*p.D)
    targets = [(s,ok) for s,ok in raw if s & first and s & second]
    hist = [s for s,ok in raw if ok]
    # Enumerate ordered histories, merging equal match totals and disclosures.
    states = Counter({(0,0,0): 1})
    for j in range(1,5):
        nxt = Counter()
        for (m,n,v),w in states.items():
            for s in hist:
                a,b = bool(s & first), bool(s & second)
                if (a or b) and m+a <= 2 and n+b <= 2:
                    nxt[m+a,n+b,v | (s & (first | second))] += w
        states = nxt
        if j < 3:
            continue
        both = covered = upper = 0
        for (m,n,v),w in states.items():
            upper += w * capacity_count(p.t,p.k,m)*capacity_count(p.t,p.k,n)
            for s,ok in targets:
                if s & v == s:
                    covered += w
                    both += w*ok
        den = len(hist)**j * len(targets)
        assert reference[j] == tuple(F(x,den) for x in (both,covered,upper))
        assert bounds[0][j][0] <= F(both,den) <= bounds[0][j][1]
        assert bounds[1][j][:2] == (F(covered,den),)*2
