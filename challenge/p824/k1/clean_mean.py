"""Lower control via the part of the iid DP with no rank-dependent donor.

Condition on the target and the XOR of each donor route with its route. In
regular row j the donor's rank is consulted only for a full owner match. If
the complementary GF(4) columns span all four checks, the observed residues
are exactly iid uniform for this donor, whatever its route. On the event all
donors satisfy this test, the direct event has the iid probability. Its lower
bound subtracts a union of exact route patterns in the iid model.
"""
from functools import reduce
from operator import xor
from itertools import product
from math import comb
from fractions import Fraction as F
from short_local import regular, terminal, UNIT as U, cache, ceildiv, MCAP
from short_occ import bw, POSITIONS, LOAD
from coverage_upper import COLS, mul

@cache
def defective_masks():
    supports={sum((reduce(xor,(mul(x,y) for x,y in zip(row,col)))!=0)<<j for j,col in enumerate(COLS))
              for row in product(range(4),repeat=4)}-{0}
    # Ten bits: u_init, L0,...,L8. Adjacent ones = matching owners at 1..9.
    bad=[s for s in range(1024) if any((s & (s>>1) & w)==w for w in supports)]
    assert len(bad)==48
    return bad

@cache
def marked_kernel(kind,z,m,v0,o0,u0,down):
    # Other q-1 donors are exchangeable; the distinguished donor has one
    # fixed class. Conditional on a missed label its value is uniform among 15.
    if m+v0+o0>=MCAP: return tuple(0 if down else w*U//16**z for w in bw(z))
    tab=regular(kind,0); out=[0]*(z+1)
    for v,a in enumerate(bw(m)):
        for w,b in enumerate(bw(z-m)):
            p=tab[v+v0,m-v+o0,z-m-w+u0]
            out[v+w]+=a*b*max(0,p-int(down))
    return tuple((x//16**z if down else ceildiv(x,16**z)) for x in out)


def local_load(q, check_marginal=False):
    one=terminal()[0]
    def runner(n,down):
        div=(lambda x,y:x//y) if down else ceildiv
        @cache
        def rec(t,s):  # s starts with the two bits needed at this owner
            older=s&1; recent=(s>>1)&1; leaf=(s>>2)&1
            own=recent if t==0 else recent*older
            if t==10:
                return [[(0 if down and m+own>=MCAP else max(0,one[min(m+own,MCAP)]-int(down)))
                          for m in range(min(z,MCAP)+1)] for z in range(n+1)]
            mat=rec(t+1,s>>1); res=[]
            for z in range(n+1):
                cont=[div(sum(v*mat[j+i][min(j,MCAP)] for i,v in enumerate(bw(n-z))),16**(n-z)) for j in range(z+1)]
                res.append([div(sum(k*p for k,p in zip(marked_kernel('F' if t==0 else 'M',z,m,
                                          own*leaf,own*(1-leaf),(recent-own)*(1-leaf),down),cont)),U)
                            for m in range(min(z,MCAP)+1)])
            return res
        def projection(s):
            mat=rec(0,2*s); return div(sum(w*mat[z][-1] for z,w in enumerate(bw(n))),16**n)
        return projection,rec.cache_clear
    # All-zero auxiliary mask adds no donor to the unmarked q-body computation.
    proj,clear=runner(q,True); iid=F(proj(0),U); clear()
    proj,clear=runner(q-1,False); joint=F(0)
    for mask in defective_masks():
        # Last fresh regular branch L9 is not part of the defect test.
        x=15*proj(mask)+proj(mask+1024)
        joint+=F(15**(10-mask.bit_count())*x,16**11*U)
    if check_marginal:
        # With q<7 neither calculation saturates. Summing all 2^11 patterns
        # must recover the unmarked law within its directed-rounding error.
        assert q<MCAP
        all_named=F(sum(15**(11-s.bit_count())*proj(s) for s in range(2048)),16**11*U)
        assert iid<=all_named<iid+F(1,2**220)
    clear()
    return iid,joint,max(F(0),iid-q*joint)


def pmf_down(q):
    # Downward dyadic power for the binomial PMF at the *full* survivor row.
    p=POSITIONS; a=((p-1)*U)//p; b=U; k=LOAD-q
    while k:
        if k&1: b=b*a//U
        a=a*a//U; k>>=1
    return F(comb(LOAD,q)*b,p**q*U)

if __name__=='__main__':
    import sys
    a=0; body=16**9*4*402*212**9*5279; w=POSITIONS*body
    scale=F(w*(2**256//(128500*w)),2**256)*2**127
    for q in range(1,1+int(sys.argv[1]) if len(sys.argv)>1 else 19):
        i,j,g=local_load(q); t=pmf_down(q)*g; a+=t
        y=a*scale; z=y.numerator*10**9//y.denominator
        print(f'{q}: normalized direct-mean lower >= {z//10**9}.{z%10**9:09d}',flush=True)
