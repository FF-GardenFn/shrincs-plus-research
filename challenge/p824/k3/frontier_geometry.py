"""Integer census and canonical enumerative decoder. Run: python3 -B work/frontier_geometry.py"""
from functools import lru_cache
from math import comb

cached = lru_cache(None)
POSITIONS = 992**2 * 512 * 416
LOAD = 2**40 + 2**32 + 2**21
CARRY = 128500

@cached
def level(h, a, i, s, e):
    """Ordered active sites, splits still required, seeds, excess seeded leaves."""
    if a == 0:
        return int(i == s == e == 0)
    if min(h, a, i, s, e) < 0 or s > a+i or i > a*((1<<h)-1) or (not s and e):
        return 0
    if e > min(a*(1<<h)-a-i,s*((1<<h)-1)):
        return 0
    if h == 0:
        return comb(a,s) if i == e == 0 else 0
    q = (1<<h)-1
    return sum(comb(a,b)*comb(a-b,j)*level(h-1,2*b,i-b,s-j,e-j*q)
               for b in range(min(a,i)+1) for j in range(min(s,a-b,e//q)+1))

@cached
def words(m, w, v):
    if v < 0 or v > m*w: return 0
    if m == 0: return int(v == 0)
    return sum((-1)**j * comb(m,j) * comb(v-j*(w+1)+m-1,m-1)
               for j in range(min(m,v//(w+1))+1))

def gate(g, d, owners):
    choices = POSITIONS*owners*g*d
    copies = (1<<256)//(CARRY*choices)
    return choices*copies, copies

def subset(items, k, rank):
    """Lexicographic k-subset of an ordered tuple."""
    chosen = []
    for i, item in enumerate(items):
        if not k: break
        block = comb(len(items)-i-1,k-1)
        if rank < block:
            chosen.append(item); k -= 1
        else: rank -= block
    assert k == rank == 0
    return tuple(chosen)

def frontier(h, n, s, e, rank):
    """Heap addresses rooted at 1. Leaves are returned in spatial order."""
    assert 0 <= rank < level(h,1,n-1,s,e)
    stack, i, leaves = (1,), n-1, []
    for ht in range(h,-1,-1):
        q = (1<<ht)-1; a = len(stack)
        for b in range((min(a,i) if ht else 0)+1):
            for j in range(min(s,a-b,e//q if q else s)+1):
                rem = level(ht-1,2*b,i-b,s-j,e-j*q)
                count = comb(a,b)*comb(a-b,j)*rem
                if rank >= count:
                    rank -= count; continue
                x, rank = divmod(rank,rem)
                x,y = divmod(x,comb(a-b,j))
                split = set(subset(stack,b,x))
                stop = tuple(v for v in stack if v not in split)
                seeds = set(subset(stop,j,y))
                leaves += [(v<<ht,v,v in seeds) for v in stop]
                stack = tuple(c for v in stack if v in split for c in (2*v,2*v+1))
                i -= b; s -= j; e -= q*j
                break
            else: continue
            break
        else: raise AssertionError('invalid shape rank')
    assert not (rank or i or s or e or stack)
    return [(v,is_seed) for _,v,is_seed in sorted(leaves)]

def digits(m,w,v,rank):
    assert 0 <= rank < words(m,w,v)
    out=[]
    for k in range(m-1,-1,-1):
        for x in range(min(w,v)+1):
            a=words(k,w,v-x)
            if rank<a: break
            rank-=a
        out.append(x);v-=x
    return tuple(out)

def digest(x,h=10,n=45,s=8,area=12,w=3,v=55,b=4):
    """Decode little-endian 256-bit tag-3 output. Returns carry for the wrapper."""
    assert 0 <= x < 1<<256
    g=level(h,1,n-1,s,area-s); d=words(n-s,w,v); o=1<<b
    if not g*d: return None
    _,copies=gate(g,d,o)
    pos=x%POSITIONS; x//=POSITIONS
    owner=x%o; x//=o
    shape=x%g; x//=g
    word=x%d; x//=d
    if x>=copies*CARRY: return None
    ds=iter(digits(n-s,w,v,word))
    return (pos,owner,[(u,None if tag else next(ds)) for u,tag in frontier(h,n,s,area-s,shape)], x%CARRY)

if __name__=='__main__':
    g=level(10,1,44,8,4);d=words(37,3,55)
    assert g==9479500464485683230263808 and d==1100069396653853657564
    num,k=gate(g,d,16)
    assert digest(0) and digest(num*CARRY-1) and digest(num*CARRY) is None
    print('shapes',g,'words',d)
    print('gate numerator',num,'over 2^256; copies per carry',k)
