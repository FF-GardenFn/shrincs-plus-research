"""2,942-byte V3 wire, layered first-hit recovery and bounded colex rank. Public inputs only."""
from math import comb, prod

PREFIX = 2912
S = 2942
WINDOW = (8, 8, 4, 4, 4)
BITS = (25, 23, 23, 23, 22)
RAD = (46, 56, 65, 33)
MIX_LIMIT = 3876 * prod(RAD)
LONG_WIDTH = (41, 23, 44, 23, 23, 22, 16, 55, 9)
SHORT_WIDTH = (41, 44, 55, 22, 10, 11, 11, 11, 35)

def split(word, widths):
    xs = []
    for width in widths:
        xs.append(word % (1 << width))
        word >>= width
    if word: raise ValueError("word too wide")
    return tuple(xs)

def join(xs, widths):
    if len(xs) != len(widths): raise ValueError("wrong arity")
    word = 0
    for x, width in reversed(list(zip(xs, widths, strict=True))):
        if not 0 <= x < 1 << width: raise ValueError("field out of range")
        word = (word << width) | x
    return word

def rank(h):
    if len(h) != 4 or min(h) < 0 or sum(h) > 15: raise ValueError("high sum")
    return sum(comb(sum(h[i:]) + 3-i, 4-i) for i in range(4))

def unrank(r):
    if not 0 <= r < 3876: raise ValueError("colex rank")
    bars = []
    upper = 19
    for k in (4, 3, 2, 1):
        v = max(i for i in range(k-1, upper) if comb(i, k) <= r)
        r -= comb(v, k); bars.append(v); upper = v
    assert r == 0
    return tuple(a-b-1 for a,b in zip(bars, bars[1:]+[-1], strict=True))

def full_parts(long):
    if len(long) != 2944: raise ValueError("long size")
    a,c0,b,c1,c2,c3,flo,flags,fhi = split(int.from_bytes(long[PREFIX:], "little"), LONG_WIDTH)
    return long[:PREFIX], (a,b,flags), ((fhi<<16)|flo,c0,c1,c2,c3)

def full(prefix, flags, cs):
    if len(prefix)!=PREFIX: raise ValueError("prefix length")
    a,b,g = flags; f,c0,c1,c2,c3 = cs
    tail = join((a,c0,b,c1,c2,c3,f%65536,g,f>>16), LONG_WIDTH)
    return prefix+tail.to_bytes(32,"little")

def pack(long):
    """None when the four high parts exceed the signer's admissible simplex."""
    p, flags, (f,*cs) = full_parts(long)
    high = [c // (8192*z) for c,z in zip(cs,RAD,strict=True)]
    if sum(high) > 15: return None
    mixed = rank(high)
    for c,z in reversed(list(zip(cs,RAD,strict=True))):
        mixed = mixed*z + (c//8192)%z
    retained = [(c%8192)//w for c,w in zip(cs,WINDOW[1:],strict=True)]
    trailer = join((*flags,f//WINDOW[0],*retained,mixed), SHORT_WIDTH)
    return p+trailer.to_bytes(30,"little")

def bases(short):
    """Decode the first counter in each window, or None for an unused or out-of-range wire."""
    if len(short) != S: return None
    a,b,g,group,*tail = split(int.from_bytes(short[PREFIX:],"little"), SHORT_WIDTH)
    lows, mixed = tail[:-1],tail[-1]
    if mixed >= MIX_LIMIT: return None
    mids = []
    for z in RAD:
        mixed, m = divmod(mixed,z); mids.append(m)
    highs = unrank(mixed)
    cs = (group*8, *(8192*(m+z*h)+lo*w for m,z,h,lo,w in zip(mids,RAD,highs,lows,WINDOW[1:],strict=True)))
    if any(c+w > 1<<bits for c,w,bits in zip(cs,WINDOW,BITS,strict=True)): return None
    return short[:PREFIX], (a,b,g),cs

def recover(short, accepts):
    """accepts(site, earlier full counters, candidate) represents that site's public predicate.
    A full verifier must derive each site's request from the nodes, message and earlier roots.
    """
    parts = bases(short)
    if parts is None: return None
    p, flags, first = parts
    cs = []
    for i,(n,w) in enumerate(zip(first,WINDOW,strict=True)):
        for ctr in range(n,n+w):
            if accepts(i,tuple(cs),ctr):
                cs.append(ctr); break
        else:
            return None
    return full(p,flags,cs)
