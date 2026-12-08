"""Public Enum15 digest decoder; lexicographic order over legal bounded vectors."""
from bisect import bisect_right
from functools import lru_cache
from itertools import accumulate

PROFILES = ((20,65,524),(22,43,402))
NUM = (3322680921384263066808867597085975,3361878186677697584292042842708536)
K, CARRIES = 489, 1 << 15

@lru_cache(None)
def tables(length, radix, wanted):
    """prefix[m][a][s] counts m-digit suffixes of sum <=s and <=a exceptional digits."""
    # Prefixing any legal vector by the digit d gives a disjoint class.
    row = [[1]+[0]*wanted for _ in range(2)]
    prefix = []
    for m in range(length):
        pre = [list(accumulate(r)) for r in row]
        prefix.append(pre)
        nxt = []
        for a in (0,1):
            line = []
            for s in range(wanted+1):
                ways = pre[a][s] - (pre[a][s-radix] if s >= radix else 0)
                if s >= radix-2:
                    ways -= row[a][s-radix+2]
                    if a:
                        ways += row[0][s-radix+2]
                line.append(ways)
            nxt.append(line)
        row = nxt
    return prefix,row[1][wanted]

def exact(pre, s):
    if s < 0:
        return 0
    return pre[s] - (pre[s-1] if s else 0)

def unrank(profile, ordinal):
    length,w,s = profile
    pre, n = tables(*profile)
    if not 0 <= ordinal < n:
        raise ValueError("rank outside alphabet")
    digits, a, r = [], 1, ordinal
    for m in range(length-1,0,-1):
        v = pre[m][a]
        lo = max(0,s-w+3)
        before = v[s] - (v[lo-1] if lo else 0)
        if r < before:
            # Smallest k with v[k] > v[s]-1-r; repeated prefix values denote empty classes.
            k = bisect_right(v, v[s]-1-r, lo, s+1)
            d = s-k
            r -= v[s]-v[k]
        else:
            r -= before
            count = exact(pre[m][0], s-w+2) if a else 0
            if r < count:
                d, a = w-2, 0
            else:
                r -= count
                d = w-1
                assert r < exact(v,s-d)
        s -= d
        digits.append(d)
    assert r == 0 and 0 <= s < w and (a or s != w-2)
    return tuple(digits+[s])

def rank(profile, digits):
    length,w,s = profile
    if len(digits) != length or sum(digits) != s or any(not 0 <= d < w for d in digits) or digits.count(w-2)>1:
        raise ValueError("illegal WOTS vector")
    pre, _ = tables(*profile)
    out, a = 0, 1
    for m,d in zip(reversed(range(length)), digits):
        # Linear enumeration is independent of the binary-search inverse.
        for x in range(d):
            z = a-(x == w-2)
            if z >= 0:
                out += exact(pre[m][z],s-x)
        a -= d == w-2
        s -= d
    return out

def answer(u, carry, high=0):
    assert 0<=u<1<<121 and 0<=carry<CARRIES and 0<=high<1<<120
    return ((high<<136)|(u<<15)|carry).to_bytes(32,"little")

def decode(layer, digest, target=None):
    if type(layer) != int or not 0<=layer<4 or len(digest)!=32:
        return None
    u,c = divmod(int.from_bytes(digest[:17],"little"),CARRIES)
    n = NUM[layer//2]
    if not 0<u<=K*n or (target is not None and c!=target):
        return None
    return c,unrank(PROFILES[layer//2],(u-1)//K)

def data_bytes():
    out = bytearray()
    for p,n in zip(PROFILES,NUM):
        rows, got = tables(*p)
        assert got==n
        for row in rows:
            for pre in row:
                for x in pre:
                    out.extend(x.to_bytes(16,"little"))
    return bytes(out)
