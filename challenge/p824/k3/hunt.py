"""Exact local exchanges, ledger, and obstruction tests. python3 -B work/hunt.py
Use --exact for unrounded rational values. Positive powers in comparisons rounded outwards.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil,comb,prod
from anatomy import row, J,R,D,K,M,A,V,S,B,BK,LIMIT,dec,blocks,minsize,shares,INV

from exact import power_interval, max_extra

@lru_cache(None)
def ranks(l,w):
    a,b=[1],[0]
    def conv(ar):
        v=[];s=0
        for i in range(len(ar)+w-1):
            if i<len(ar):s+=ar[i]
            if i>=w:s-=ar[i-w]
            v.append(s)
        return v
    for _ in range(l):
        aa,bb=conv(a),conv(b)
        for i,x in enumerate(a):aa[i+w-2]-=x;bb[i+w-2]+=x-b[i]
        a,b=aa,bb
    return tuple(x+y for x,y in zip(a,b))

def pareto(i):
    e=R['layers'][i]; n=e['N_HTX']; l=row.L[i]-1; pts=[]
    for w in range(2,100):
        cc=ranks(l,w);v=next((v for v,x in enumerate(cc) if x>=n),None)
        if v is not None:pts.append((w,v,(l+1)//2+l*(w-1)+6,cc[v]))
    return pts

def main():
    import argparse
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--exact',action='store_true');exact=ap.parse_args().exact
    show=lambda x:str(x) if exact else dec(x)
    for i in (0,2):
        l,w,v=row.L[i],row.W[i],row.MAIN.v[i];e=R['layers'][i];n=e['N_HTX'];assert ranks(l,w)[v]==n
        p=pareto(i); opt=[p[0],next(x for x in p if x[1]<=v)]; leaf=e['htSibCost'];print('chain cut layer',i,'(w,V,leaf,available ranks):',opt)
        for ww,vv,ll,nn in opt:
            h=F(K*nn,1<<144);print('  delta V/leaf, same-heap max live (and top if A), full-build delta; draws if using all ranks:',vv-v,ll-leaf,row.N[i]*(leaf-7)//(ll-7),416*(leaf-7)//(ll-7) if i==0 else '-',(ll-leaf)*row.N[i],show(1/h))
        nn=ranks(l-1,w)[v]; h=F(K*nn,1<<144);print('  hold radix AND V: ranks',nn,'grind factor',show(F(n,nn)),'draws',show(1/h),'unbounded geometric MGF diverges?', power_interval(1-h,B)[0]*LIMIT>=1)
    for i,(ni,hi) in enumerate(zip(row.N,row.H)):
        n=(1<<(hi-1)); d=D//ni*n; k=941 if i!=2 else 1109; old_pad=(1<<hi)-ni
        tr=(ni-n)*k+old_pad*7+((1<<hi)-(1<<(hi-1))); print('drop HT height',i,'D',d,'load',show(F(2**40,d)),'ordinary build blocks saved',tr)
    print('100 verifier blocks free: budget-only floor',minsize(V-100),'bytes recovered',S-minsize(V-100),'one/two chain caps',blocks(S-16),blocks(S-32))
    s=F(R['sign_moment']); print('deterministic blocks for factor 1.05 (or reserve 5% of cap):',max_extra(F(21,20),B),max_extra(F(20,19),B),'actual',max_extra(F(LIMIT,s),B))
    print('security 1 bit: if all value alphabets halved, inverse site mass doubles; new exact mixed packing saved bits',176,'(counter/carry recomputation separate); actual site-only ratios',show((1/F(M//2))*(1<<127)),show(F(2,136<<121)*2*(1<<127)))
    print('wire product fractional redundancy: full SMALL < one bit?',prod(row.MAIN.rad)>2**1335)
if __name__=='__main__':main()
