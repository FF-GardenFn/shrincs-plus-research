"""Geometry-independent digit lower bounds for frontier_family.py --audit."""
from fractions import Fraction as F
from functools import lru_cache
from frontier_geometry import words
from frontier_coverage import any_words

# Ceil in sixteenths of a bit; no floating logarithms or fractional powers.
@lru_cache(None)
def ticks(W,H):
    a,b=W**16,H**16
    q=a.bit_length()-b.bit_length()
    return q+int((b<<q)<a)

@lru_cache(None)
def moment_ticks(m,w,v):
    if w==0 or v==0: return (0,)*(m+1)
    W=words(m,w,v); costs=[]
    for a in range(v+1):
        q,r=divmod(a,w)
        H=(sum(words(m-q-1,w,v-a-z) for z in range(w-r+1))
           if r else words(m-q,w,v-a))
        costs.append(ticks(W,H) if H else 0)
    return tuple((sum(words(k,w,a)*words(m-k,w,v-a)*costs[a]
                     for a in range(max(0,v-(m-k)*w),min(v,k*w)+1))+W-1)//W
                 for k in range(m+1))

@lru_cache(None)
def rootscale(t):
    # floor 2^192 * 2^(-t/16), via integer root
    exp=192*16-t
    if exp<0: return 0
    a=1<<exp; lo=1<<(exp//16); hi=2*lo
    while hi-lo>1:
        q=(hi+lo)//2
        if q**16<=a:lo=q
        else:hi=q
    return lo

@lru_cache(None)
def uniform(m,limit,bare):
    # All caps/sums whose core verification uses at most "limit" blocks.
    opts=[(w,v) for w in range(limit//bare)
          for v in range(min(m*w,limit-(w+1)*bare)+1)]
    t=[max(vals) for vals in zip(*(moment_ticks(m,w,v) for w,v in opts))]
    return opts,t

def bound_from_hist(c,g,m,limit,bare):
    opts,t=uniform(m,limit,bare)
    p=F(sum(a*rootscale(t[i]+t[j]) for (i,j),a in c.items()),(1<<192)*g**3)
    return max(p,any_words(c,g,m)),opts

