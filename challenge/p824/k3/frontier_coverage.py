"""Exact lower certificate: python3 -B work/frontier_coverage.py [--exact]
Example custom row: --row HEIGHT ENTRIES SEEDS SEED_LEAVES STEPS SUM LOG2_OWNERS.
No cryptographic primitives are evaluated.
"""
from collections import Counter
from fractions import Fraction as F
from math import comb, ceil
from functools import lru_cache
import argparse
from frontier_geometry import cached, level, words, gate, POSITIONS, LOAD
from exact import power_interval

# A coefficient counts ordered pairs of geometries. For n<=52 a single tree
# has at most Catalan(n-1)*2^n < 2^(3*n) shapes: pair products cannot carry.
SHIFT=320
UNIT=1<<SHIFT
MASK=UNIT-1

@cached
def G(h,n,s,e):
    if min(h,n-1,s,n-s,e)<0 or n+e>1<<h or (not s and e): return 0
    if s==1 and (e+1)&e: return 0
    if n==1: return int((s,e) in ((0,0),(1,(1<<h)-1)))
    return sum(q for q,_,_ in parts(h,n,s,e))

@cached
def parts(h,n,s,e):
    """Left/right types; sort by full number of ordered completions."""
    a=[]
    for i in range(max(1,n-(1<<(h-1))),min(n-1,1<<(h-1))+1):
        for j in range(max(0,s-n+i),min(i,s)+1):
            cap=1<<(h-1)
            low=max(0,e-min(cap-n+i,(s-j)*(cap-1)))
            high=min(e,cap-i,j*(cap-1))
            for k in range(low,high+1):
                l=(i,j,k);r=(n-i,s-j,e-k)
                x=G(h-1,*l)*G(h-1,*r)
                if x:a.append((x,l,r))
    return tuple(sorted(a,reverse=True))

def histogram(h,n,s,e,breadth=18):
    """Count ordered geometry triples for the assigned halves, by overlaps."""
    assert 2<=n<=52 and breadth>=1
    top=parts(h,n,s,e)
    @cached
    def sub(height,t,d):
        nt,st,et=t; nd,sd,ed=d
        if st+et>sd+ed: return 0
        if nd==1:
            if sd: return G(height,*t)  # the donor seed supplies everything
            return UNIT if nt==1 and not st else 0
        if nt==1: return 0 if st else G(height,*d)  # split => authentic base
        return sum(sub(height-1,lt,ld)*sub(height-1,rt,rd)
                   for _,lt,rt in parts(height,*t)[:breadth]
                   for _,ld,rd in parts(height,*d)[:breadth]
                   if lt[1]+lt[2]<=ld[1]+ld[2] and rt[1]+rt[2]<=rd[1]+rd[2])
    @cached
    def side(t):
        ds=(r for r in top if r[1][1]+r[1][2]>=t[1]+t[2] and r[1][0]>=t[0]-min(8,e))
        from itertools import islice
        # side() can have counts up to G(target fragment)*G(whole donor).
        a=sum(sub(h-1,t,d)*G(h-1,*o) for _,d,o in islice(ds,max(40,4*breadth)))
        return [(i,(a>>(SHIFT*i))&MASK) for i in range(t[0]-t[1]+1) if (a>>(SHIFT*i))&MASK]
    ts=sorted(top,key=lambda x:(sum(abs(a-b) for a,b in zip(x[1],x[2])),-x[0]))
    c=Counter()
    for _,l,r in ts[:max(12,2*breadth)]:
        for i,a in side(l):
            for j,b in side(r):c[min(i,j),max(i,j)]+=a*b
    sub.cache_clear();side.cache_clear()
    return c

@cached
def comparison_rows(m,w,v):
    """For k compared digits, target sum a: all target/donor pairs weighted
    by completions of that donor's other m-k digits. Base-2 packing performs
    only exact polynomial coefficient extraction, not shape counting.
    """
    # coefficient of (sum_{0<=x<=y<=w} X^x Y^y)^k for each target sum x.
    # Base strictly exceeds all coefficients even before multiplying by donor
    # completions: at most ((w+1)(w+2)/2)^m.
    bits=max(1,((w+1)*(w+2)//2)**m).bit_length()
    mask=(1<<bits)-1; limit=(1<<(bits*(v+1)))-1
    options=[sum(1<<(bits*y) for y in range(x,min(w,v)+1)) for x in range(min(w,v)+1)]
    cols=[1];rows=[]
    for k in range(m+1):
        rem=[words(m-k,w,v-y) for y in range(v+1)]
        row=[]
        for a,c in enumerate(cols):
            total=0
            while c:
                low=c&-c; y=(low.bit_length()-1)//bits
                coef=(c>>(bits*y))&mask
                total+=coef*rem[y];c-=coef<<(bits*y)
            row.append(total)
        rows.append(row)
        if k==m:break
        nxt=[0]*(min(v,(k+1)*w)+1)
        for a,p in enumerate(cols):
            for x,b in enumerate(options[:len(nxt)-a]):
                nxt[a+x]+=p*b
        cols=[p&limit for p in nxt]
    return rows

def digit_count(i,j,m,w,v,rows):
    a=rows[i];b=rows[j]
    return sum(x*y*words(m-i-j,w,v-u-z) for u,x in enumerate(a) if x
               for z,y in enumerate(b[:v-u+1]) if y)

@cached
def ranks(m,i,j):
    """Distribution-free lower probability. Use lowest target q-th order
    statistic of the three words, and independently permute each multiset."""
    k=i+j
    if not k:return F(1)
    return max((F(comb(q,k)*comb(m-q+1,i)*comb(m-q+1,j),
                  3*comb(m,k)*comb(m,i)*comb(m,j))
                for q in range(k,m+1) if m-q+1>=max(i,j)),default=F(0))

def any_words(c,g,m):
    return sum(x*ranks(m,i,j) for (i,j),x in c.items())/g**3

def probability(c,g,m,w,v):
    word=words(m,w,v)
    if not word: return F(0)
    rows=comparison_rows(m,w,v)
    return F(sum(x*digit_count(i,j,m,w,v,rows) for (i,j),x in c.items()),(g*word)**3)

@cached
def visit2(b):
    size=POSITIONS<<b
    p=F(size-1,size)
    a,z=power_interval(p,LOAD-2,256)
    return tuple(x*F(comb(LOAD,2),size**2) for x in (a,z))

def truncated(x,places):
    return (x.numerator*10**places)//x.denominator

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--exact',action='store_true')
    ap.add_argument('--row',type=int,nargs=7,default=(10,45,8,12,3,55,4))
    ap.add_argument('--breadth',type=int,default=18)
    args=ap.parse_args();h,n,s,L,w,v,b=args.row;e=L-s;m=n-s
    g=G(h,n,s,e);d=words(m,w,v)
    if not g*d:raise SystemExit('empty family')
    assert g==level(h,1,n-1,s,e)
    enc,k=gate(g,d,1<<b)
    if not k:raise SystemExit('empty message gate')
    A=F(enc,1<<256);c=histogram(h,n,s,e,args.breadth);p=probability(c,g,m,w,v);a,z=visit2(b)
    raw=(1<<127)*A*a*p
    print('geometry',g,'words',d,'gate copies',k)
    print('P2 conditional lower x 2^128, floor',int(p*(1<<128)))
    print('binomial P(exactly 2) x 10^15, floor/ceil',truncated(a,15),-truncated(-z,15))
    print('normalized raw lower, floor',int(raw),'both normalized margins <',1-int(raw))
    q=any_words(c,g,m)
    print('all caps/sums conditional lower x 2^128, floor',int(q*(1<<128)))
    if tuple(args.row)==(10,45,8,12,3,55,4):
        # Enclose the true conditional threshold on a 2^-128 grid, then
        # compare the fractional exponents with ordinary integer powers.
        lo=int(2/(A*z));hi=ceil(2/(A*a))
        assert lo**10000 > 1<<(1280000-1053474)
        assert hi**10000 < 1<<(1280000-1053473)
    if tuple(args.row)==(10,45,8,12,3,55,4) and args.breadth==18:
        assert p.numerator**1000 << 84159 > p.denominator**1000
        assert q.numerator**1000 << 105274 > q.denominator**1000
    if tuple(args.row)==(10,45,8,12,3,55,4) and args.breadth==32:
        assert int(p*(1<<128))==3851797924338859 and int(q*(1<<128))==2612692556
        assert F(3851797924338859,1<<128)<p and F(2612692556,1<<128)<q
        assert (1<<127)*A*a*F(3851797924338859,1<<128)>584156110
        assert p.numerator**1000 << 76226 > p.denominator**1000
    if args.exact:print('conditional lower',p,'\nraw lower',raw,'\nall words lower',q)
if __name__=='__main__':main()
