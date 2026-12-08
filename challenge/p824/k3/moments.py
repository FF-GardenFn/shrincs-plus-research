"""python3 -B work/moments.py: certificate replay and 5% price on the two lower residues.
Both moduli and their scan lengths scale by powers of two (same tail exponent),
with the top, message gate, WOTS, caps and retry rules fixed. --exact prints fractions.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil,prod
from anatomy import J,R,B,A,INV,LIMIT,dec,row,shares
from hunt import power_interval
Z=F(J['z_sign_upper']); atom=F(J['atom']); Gtop=F(J['G_top'])
@lru_cache(None)
def price(n):
    u,v=divmod(ceil(F(16*1024*n,B)),1024);den=10**9; a,b=den-1,2*den
    while b-a>1:
        x=(a+b)//2
        if x**1024>=den**1024<<v:b=x
        else:a=x
    return F((1<<u)*b,den)

def frac_up(x,n):return F(ceil(x*n),n)
def geo(p,v):return p*v/(1-(1-p)*v)
@lru_cache(None)
def low(b):
    r=32768<<b;m=256<<b
    p=(1-3*(r+1)*atom)*F((1<<120)//m,1<<120)
    assert 1-(1-p)*Z**4>0
    return geo(p,Z**4),price(4*(r-1)),power_interval(1-p,r-1,320)[1]

def moment(b0,b1):
    bs=[b0,b1]; affine=[]
    for stale in (False,True):
        reach,fail=F(1),F(0)
        for i,e in enumerate(R['layers']):
            dirty=stale and i<2; pc=price(e['htMaxCtr']); sib=[F(5017,5000)]*3+[F(1)]
            fail+=reach*sib[i]*pc*(1 if dirty else INV(J['htPrBits'][i]))
            reach*= (pc if dirty else F(e['SR_num'],10**7))*price(e['htTreeCost']+e['htSibCost'])
            if i<2: reach*=low(bs[i])[int(stale and i==0)]
        affine.append((ceil(reach),ceil(fail)) if stale else (frac_up(reach,10**6),frac_up(fail,4*10**9)))
    (a,b),(c,d)=affine;u=[0]*20+[1]
    for j in range(19,-1,-1):
        selfw=Z*(1-A+A*F(j,416));rhs=Z*A*price(573214)*(a+b*u[j+1]+F(j,416*512*992)*(c+d*u[j+1]));u[j]=ceil(rhs/(1-selfw))
    if b0==b1==0:assert u==R['Ujt'] and affine==[tuple(map(F,x)) for x in R['affine']]
    eps=F(J['search_fail_per_tree'][0])+sum(prod(row.N[i+1:])*low(bi)[2] for i,bi in enumerate(bs))
    assert eps<INV(157) and max(F(J['atom'])+((32768<<x)*atom**2) for x in bs)<=F(R['cMax'])
    # Separate unconditional pad term, including all distinct lower trees. It is
    # not valid to price the stale layer-0 scan by an independent fresh geometric.
    return F(J['sign_prefix'])*Gtop*u[0]

def main():
    import argparse
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--exact',action='store_true');args=ap.parse_args(); show=str if args.exact else dec
    base=moment(0,0);assert base==F(R['sign_moment']);print('key fixed * stopped factor',show(F(J['key_fixed_upper'])),show(F(J['G_key'])),'; sign prefix * top * U0',show(F(J['sign_prefix'])),show(Gtop),20357)
    for b0,b1 in [(0,0),(0,1),(1,1),(2,2),(2,3),(3,3)]:print('extra low bits',b0,b1,'sign moment',show(moment(b0,b1)))
    # Include the first individually over-budget bit on each axis. With fixed
    # Z^4 the hit lower bound decreases and both fresh and dirty prices increase.
    for label,cap in [('actual',F(LIMIT)),('1.05 times row',base*F(21,20))]:
        stop=next(k for k in range(1,9) if min(moment(k,0),moment(0,k))>cap)
        winner=max((i+j,-moment(i,j),i,j) for i in range(stop) for j in range(stop) if moment(i,j)<=cap)
        print(label,'maximum additional bits',winner[0],'allocation',winner[2:], 'moment',show(-winner[1]))
if __name__=='__main__':main()
