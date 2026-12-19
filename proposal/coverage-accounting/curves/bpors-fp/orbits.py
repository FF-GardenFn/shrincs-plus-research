"""Stream marked-set orbits. Polynomial coefficients occupy fixed byte fields."""
from functools import lru_cache
from math import comb

from octopus import accepted, sizes, split
from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from contraction import geometry


def encode(poly, width):
    return int.from_bytes(b"".join(x.to_bytes(width, "little") for x in poly), "little")


def decode(x, width, n):
    raw = x.to_bytes(n*width, "little")
    return [int.from_bytes(raw[i:i+width], "little") for i in range(0, len(raw), width)]


def orbit_source(t, k):
    """Return a stream per mark count and a field width. Cache only small subtrees."""
    width = (max(comb(t, i) for i in range(k+1)).bit_length()+7)//8
    bits = width*8

    @lru_cache(None)
    def count(n, m):
        if m > n or m < 0:
            return 0
        if n == 1 or not m:
            return 1
        a, b = split(n)
        if a != b:
            return sum(count(a, i)*count(b, m-i) for i in range(m+1))
        pairs = sum(count(a, i)*count(a, m-i) for i in range((m+1)//2))
        return pairs + (0 if m%2 else comb(count(a, m//2)+1, 2))

    @lru_cache(None)
    def offsets(n):
        """Remove the obligatory low-degree zeros from each avoidance polynomial."""
        return tuple(next(j for j,v in enumerate(poly) if v) for poly in sizes(n,k))+(0,)*max(0,k-n)

    @lru_cache(None)
    def unmarked(n):
        return tuple(encode(v, width) for v in sizes(n,k)) + (0,)*max(0,k-n)

    @lru_cache(None)
    def cached(n,m):
        return tuple(stream(n,m))

    def source(n,m):
        if count(n,m) <= 5000:
            return cached(n,m)
        return stream(n,m)

    @lru_cache(None)
    def schedule(n,x,y):
        X,Y=offsets(x),offsets(y)
        Z=offsets(n) if n!=t else (0,)*(k+1)
        return tuple(tuple((d-j,j,bits*(X[d-j]+Y[j]+int(0<d and j in (0,d))-Z[d]))
                           for j in range(max(0,d-x),min(y,d)+1))
                     for d in range(k+1))

    def stream(n,m):
        if not m:
            vec=unmarked(n)
            yield 1,vec,tuple(v >> (bits*d) for v,d in zip(vec,offsets(n)))
            return
        if n==1:
            yield 1,(0,1)+(0,)*(k-1),(1,)+(0,)*k
            return
        a,b=split(n)
        for u in range(max(0,m-b),min(a,m//2 if a==b else m)+1):
            v=m-u
            x,y,i,j=a,b,u,v
            if count(a,u)>count(b,v):
                x,y,i,j=b,a,v,u
            same=a==b and i==j
            small=tuple(source(x,i))
            jobs=schedule(n,x,y)
            for pos,(w,f,g) in enumerate(source(y,j)):
                for idx,(mult,h,z) in enumerate(small):
                    if same and idx>pos:
                        break
                    copies=w*mult*(2 if a==b and (not same or pos!=idx) else 1)
                    if n==t:
                        avoid=sum((z[l]*g[r])<<s for l,r,s in jobs[k])
                        if m==k:
                            contain=1<<(f[j].bit_length()+h[i].bit_length()-2+bits*int(not i or not j))
                        else:
                            contain=((f[k]*h[0]+h[k]*f[0])<<bits)+sum(
                                f[l]*h[k-l] for l in range(max(1,j),min(k,k-i+1)))
                        yield copies,contain,avoid
                        continue
                    avoid=[1]
                    for job in jobs[1:]:
                        total=0
                        for l,r,s in job:
                            total+=(z[l]*g[r])<<s
                        avoid.append(total)
                    contain=[0]*m
                    if m==k:
                        contain.append(1<<(f[j].bit_length()+h[i].bit_length()-2+bits*int(not i or not j)))
                    else:
                        for d in range(m,k+1):
                            contain.append(((f[d]*h[0]+h[d]*f[0])<<bits)+
                                           sum(f[l]*h[d-l] for l in range(max(1,j),min(d,d-i+1))))
                    yield copies,tuple(contain),tuple(avoid)

    def root(m):
        if m == 0:
            yield 1, unmarked(t)[k], unmarked(t)[k]
        else:
            yield from stream(t, m)
    return root, width, count


def blocks(t, k, m, src, width, low, n):
    """Group orbits by common target polynomial, with bounded working space."""
    shift = 8*width*low
    if m == k:
        for mult, f, v in src(m):
            yield [(f.bit_length()-1)//(8*width)-low], None, [(mult, v >> shift)]
        return
    groups = {}
    def flush():
        for key, entries in groups.items():
            poly = decode(key, width, n)
            yield [i for i,x in enumerate(poly) if x], poly, entries
        groups.clear()
    for pos, (mult, f, v) in enumerate(src(m)):
        groups.setdefault(f >> shift, []).append((mult, v >> shift))
        if pos%350000 == 349999:
            yield from flush()
    yield from flush()


def two_tensor(p):
    """Form the two-history tensor with one packed and one explicit history axis."""
    t, k = p.t, p.k
    src, width, count = orbit_source(t, k)
    poly = sizes(t, k)[k]
    low = next(i for i,x in enumerate(poly) if x)
    n = len(poly)-low
    # Only the result is decoded. Each history pair covers at most
    # binom(2*k,k) target sets. Signed sums are unbounded integers.
    field = ((p.n**2 * comb(2*k,k)).bit_length()+7)//8
    acc = [[0]*n for _ in range(n)]
    for m in range(k+1):
        weight = seen = 0
        for cols, poly_f, entries in blocks(t, k, m, src, width, low, n):
            if poly_f is None:
                row = acc[cols[0]]
            else:
                row = [0]*n
            for mult, v in entries:
                seen += 1
                weight += mult
                vals = decode(v, width, n)
                # Omit entries below the diagonal in blocks of eight.
                pack = encode(vals, field)*mult
                if m%2:
                    vals = [-x for x in vals]
                for start in range(0,n,8):
                    for i in range(start, min(n,start+8)):
                        row[i] += pack*vals[i]
                    pack >>= field*64
            if poly_f is not None:
                for j in cols:
                    x = poly_f[j]
                    dest = acc[j]
                    for i, val in enumerate(row):
                        dest[i] += val*x
        assert weight == comb(t,m) and seen == count(t,m)
    # All coefficients are counts after cancellation. Restore the two
    # possibilities in which a single label matches and forces equality.
    data = [0]*(n**3)
    for j, row in enumerate(acc):
        for i, block in enumerate(row):
            start = i//8*8
            for l, x in enumerate(decode(block, field, n-start), start):
                if l >= i:
                    y = x + ((i==j)+(l==j))*(p.D-1)*poly[low+i]*poly[low+l]
                    data[(i*n+l)*n+j] = data[(l*n+i)*n+j] = y
    assert all(data[(i*n+l)*n:(i*n+l+1)*n] == data[(l*n+i)*n:(l*n+i+1)*n]
               for i in range(n) for l in range(i))
    return data


def pair(p, data):
    """Pair complementary cost boxes by cumulative sums, for K=2."""
    assert p.K == 2
    low, width, cap = geometry(p)
    total = p.n**p.K * (accepted(p)*p.D**p.K)**2
    prefix = data.copy()
    for step in (1, width, width**2):
        for i in range(step, len(data)):
            if (i//step)%width:
                prefix[i] += prefix[i-step]
    a = b = 0
    for i, x in enumerate(data):
        u, v = divmod(i, width)
        s, t = divmod(u, width)
        if max(s,t) > cap:
            continue
        base = (min(cap-s, width-1)*width + min(cap-t, width-1))*width
        b += x*prefix[base+width-1]
        if v <= cap:
            a += x*prefix[base+min(width-1, cap-v)]
    return Fraction(a, total), Fraction(b, total)


def three_tensor(p):
    """Compute the symmetric history cube for each target cost."""
    low,n,_ = geometry(p)
    src,width,count = orbit_source(p.t,p.k)
    poly = sizes(p.t,p.k)[p.k][low:]
    other = [(p.D-1)*x for x in poly]
    field = (((p.D*p.n)**3 * comb(3*p.k,p.k)).bit_length()+7)//8
    length = n*(n+1)//2
    acc = [[0]*length for _ in range(n)]
    for m in range(p.k+1):
        seen = weight = 0
        for cols,f,entries in blocks(p.t,p.k,m,src,width,low,n):
            row = acc[cols[0]] if f is None else [0]*length
            for copies,hist in entries:
                seen += 1
                weight += copies
                v = [x+y for x,y in zip(decode(hist,width,n),other)]
                packed = encode(v,field)*copies
                if m % 2:
                    v = [-x for x in v]
                # For i <= j, the vector starts with the third index equal
                # to j. Shift only the nonnegative input, never a partial sum.
                start = 0
                for j in range(n):
                    factor = packed*abs(v[j])
                    for i in range(j+1):
                        row[start+i] += factor*v[i]
                    start += j+1
                    packed >>= 8*field
            if f is not None:
                for z in cols:
                    dest = acc[z]
                    x = f[z]
                    for idx,val in enumerate(row):
                        dest[idx] += x*val
        assert seen == count(p.t,m) and weight == comb(p.t,m)

    data = [0]*n**4
    for j in range(n):
        for i in range(j+1):
            idx = j*(j+1)//2+i
            rows = [decode(row[idx],field,n-j) for row in acc]
            for k,vec in enumerate(zip(*rows),j):
                for a,b,c in set(permutations((i,j,k))):
                    offset = ((a*n+b)*n+c)*n
                    data[offset:offset+n] = vec
    return data


def triple_pair(p, data):
    """Four prefix sums, then use symmetry for the final pairing."""
    assert p.K == 2
    _,n,cap = geometry(p)
    prefix = data.copy()
    for step in (1,n,n*n,n**3):
        for start in range(0,len(data),step*n):
            for i in range(start+step,start+step*n):
                prefix[i] += prefix[i-step]
    joint = dropped = 0
    for i,j,k in combinations_with_replacement(range(min(n,cap+1)),3):
        first = ((i*n+j)*n+k)*n
        a,b,c = (min(n-1,cap-x) for x in (i,j,k))
        second = ((a*n+b)*n+c)*n
        mult = 1 if i == k else (3 if i == j or j == k else 6)
        row = data[first:first+n]
        joint += mult*sum(x*prefix[second+min(n-1,cap-l)] for l,x in enumerate(row) if l<=cap)
        dropped += mult*sum(row)*prefix[second+n-1]
    den = p.n**2*(accepted(p)*p.D**2)**3
    return Fraction(joint,den),Fraction(dropped,den)
