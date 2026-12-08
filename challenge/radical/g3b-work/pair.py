"""Retain twelve physical rounds and vary just the r1/r2 pair. K copies of
a sum-11 row, one of sum 10 or 12, and joint sum 22. Physical histories
contain the digits only; copies set their law and require no signature bits."""
from pool_bound import *
from packing import point
def pair(k):
    m,cap=marginal(2,22,10,12,k);r=row(GL)
    spectrum=[row(R0),m,m,r,r,row(G)]
    lower=[r]*5+[row(F)]
    p=[halves(q,spectrum,lower) for q in range(C+1)]
    parts=sums(p);g,j=propose_gate(32*16**11*8*375*cap*240**7*1218*510)
    prob=g*Fraction(sum(parts),U)
    print('K',k,'pair states',cap,'copies',j,'gate',float(g),'raw',bits(prob),'margin',bits(ALLOW/prob),'passes',prob<=ALLOW,flush=True)
    # Free the large row kernels in a scan.
    m.kernel.cache_clear()
    return prob<=ALLOW
if __name__=='__main__':
    for k in (8,16,32,64,128):
        if pair(k):break
    point()
