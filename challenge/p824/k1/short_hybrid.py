"""Directional single-target syndrome correction. See MOMENTS-2.md.

Same target throughout. At fixed relative nibble strings, zero deficient
rank projections cost factor 1; one deficient projection costs 4^d. Two or
more are charged by a union over *pairs* of named donors in the pointwise
quotient envelope. All sums are nonnegative. No Poissonization.
"""
from collections import Counter
from functools import reduce
from itertools import combinations_with_replacement, product
from operator import xor
from short_occ import U, bw, MCAP, ROWS, ceildiv, cache, terminal
from clean_mean import COLS, mul, defective_masks, marked_kernel
from math import comb
from fractions import Fraction as F

@cache
def patterns(k):
    supp=Counter(sum((reduce(xor,(mul(x,y) for x,y in zip(row,col)))!=0)<<j for j,col in enumerate(COLS))
                 for row in product(range(4),repeat=4) if any(row))
    classes=Counter()
    for mask in defective_masks():
        for last in (0,1):
            seq=[]; bits=[mask>>i&1 for i in range(10)]+[last]
            for j in range(10):
                rec=bits[j]; leaf=bits[j+1]; own=rec*(bits[j-1] if j else 1)
                seq.append((own*leaf,own*(1-leaf),(rec-own)*(1-leaf)))
            seq.append((bits[9]*last,0,0)); seq=tuple(seq)
            mult=15**(11-sum(bits))
            if k==1: mult*=sum(f for w,f in supp.items() if mask & (mask>>1) & w == w)
            classes[seq]+=mult
    if k==1: return list(classes.items())
    out=Counter()
    for (s,x),(t,y) in combinations_with_replacement(classes.items(),2):
        seq=tuple(tuple(a+b for a,b in zip(z,w)) for z,w in zip(s,t))
        out[seq]+=x*y*(1 if s==t else 2)
    assert sum(out.values())==sum(classes.values())**2
    return list(out.items())


def marked_sum(q,k):
    # k fixed named donors; n remaining unmarked. First/last halves share the
    # (recent,owner) count at cut 6, so join by a dot product, NOT by a product
    # of two independent mean probabilities.
    n=q-k; kinds='F'+'M'*9 if k==1 else ROWS
    one,_=terminal(); div=ceildiv; cut=6
    @cache
    def fwd(seq):
        if not seq:
            a=[[0]*(min(z,MCAP)+1) for z in range(n+1)]
            for z,w in enumerate(bw(n)): a[z][-1]=div(U*w,16**n)
            return a
        a=fwd(seq[:-1]); kind=kinds[len(seq)-1]; mark=seq[-1]
        b=[[0]*len(row) for row in a]
        for z,row in enumerate(a):
            vals=[0]*(z+1)
            for m,p in enumerate(row):
                if p:
                    for j,w in enumerate(marked_kernel(kind,z,m,*mark,False)): vals[j]+=p*w
            w=bw(n-z); den=U*16**(n-z)
            for j,x in enumerate(vals):
                if x:
                    mc=min(j,MCAP)
                    for i,y in enumerate(w): b[i+j][mc]+=div(x*y,den)
        return b
    @cache
    def back(seq):
        if len(seq)==1:
            own=seq[0][0]
            return [[one[min(m+own,MCAP)] for m in range(min(z,MCAP)+1)] for z in range(n+1)]
        a=back(seq[1:]); kind=kinds[11-len(seq)]; mark=seq[0]; out=[]
        for z in range(n+1):
            w=bw(n-z); den=16**(n-z)
            cont=[div(sum(p*a[j+i][min(j,MCAP)] for i,p in enumerate(w)),den) for j in range(z+1)]
            out.append([min(U,div(sum(x*y for x,y in zip(marked_kernel(kind,z,m,*mark,False),cont)),U))
                        for m in range(min(z,MCAP)+1)])
        return out
    @cache
    def flat_f(seq): return tuple(v for row in fwd(seq) for v in row)
    @cache
    def flat_b(seq): return tuple(v for row in back(seq) for v in row)
    tot=0
    for seq,f in patterns(k):
        a=flat_f(seq[:cut]); b=flat_b(seq[cut:])
        tot+=f*min(U,div(sum(x*y for x,y in zip(a,b)),U))
    for fn in (fwd,back,flat_f,flat_b): fn.cache_clear()
    return F(tot,16**(11*k)*U)


def hybrid(q):
    from short_occ import start,step
    one,_=terminal(); a=[one[:min(z,MCAP)+1] for z in range(q+1)]
    for kind in 'M'*9+'F': a=step(q,a,kind)
    return F(start(q,a,True),U),q*marked_sum(q,1),comb(q,2)*marked_sum(q,2) if q>=2 else F(0)

if __name__=='__main__':
    import sys
    from short_occ import load_pmf,POSITIONS
    q=int(sys.argv[1]); w=POSITIONS*16**9*4*402*212**9*5279
    scale=F(w*(2**256//(128500*w)),2**256)*2**127
    print('iid, one correction, two-or-more correction; load weighted upper witnesses, normalized:')
    print(*(x*load_pmf(q,POSITIONS)*scale for x in hybrid(q)))
