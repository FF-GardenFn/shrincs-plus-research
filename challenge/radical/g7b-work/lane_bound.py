"""A different affine neighbourhood, including per-edge permutations that
are not the shift or the incidence graph. R(a,b,e)=(a+e,b+D(e)), D any
GF(2)-linear nibble map. The invariant b+D(a) specifies one of 16 lanes.
"""
from line_model import *

@cache
def suffix(k,ss):
    shape=ss[0]; caps,s,g=shape; d=1<<(len(caps)-g)
    t=local_table(shape); out=[]
    nxt=suffix(k,ss[1:]) if len(ss)>1 else None
    for m in range(k+1):
        total=0
        for v in range(m+1):
            a=comb(m,v)*(d-1)**(m-v)
            if nxt is None:
                assert g
                total+=a*max(0,t.get((v,m-v,0),0)-1)
            else:
                assert d==16
                o=m-v
                for w in range(k-m+1):
                    u=k-m-w
                    law=max(0,t.get((v,o,0 if g else u),0)-1)
                    total+=a*comb(k-m,w)*15**u*law*nxt[v+w]
        out.append(total//(d**m if nxt is None else 16**k*U))
    return tuple(out)

def at(k,ss):
    t=suffix(k,ss)
    # At the first owner in the target lane there are two choices of a.
    return sum(comb(k,m)*v for m,v in enumerate(t))//2**k

def lane_lower(ss):
    # Poisson(2^40) tape: total visits in target pos AND lane = Pois(1/2).
    # Retain just 2..12 visits. Ceil-minus-one local tables round down.
    return (Q(sum(pois_floor(Q(1,2),k)*at(k,ss) for k in range(2,13)),U**2)
            - Q(1,1<<1000))

if __name__=='__main__':
    for s in (CAND,OLD):
        p=lane_lower(s)
        print('lane lower at',ledger(s)[1],bits(p),'margin ceiling',bits(ALLOW/(gate(s)[2]*p)))
