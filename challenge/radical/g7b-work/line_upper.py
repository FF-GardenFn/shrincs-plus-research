"""Two-step incidence upper bound for the actual line map. No independence
of different donors' intersections with a shared target edge is assumed.
See step() for the maximization over the second target edge.
"""
from line_model import *
from occupancy import initial

def step(q,shape,old):
    caps,s,g=shape
    assert len(caps)-g==4
    law=prefix_laws(shape)
    new=[]
    for z in range(q+1):
        # m donors at the owner out of z on lines through its target child.
        # q-z others: a single possible hit on this line, and a single
        # possible hit on the NEXT eligibility line. These two Bernoulli
        # events can be different. Both total counts are dominated by
        # B=Bin(q-z,1/16). For increasing functions, pairing equal quantiles
        # maximizes E[f(B1)g(B2)] (layer-cake / rearrangement).
        pb=binrow(16,q-z)
        groups=[[(b,p) for b,p in enumerate(pb) if (0 if g else min(4,b.bit_length()))==h]
                for h in range(1 if g else 5)]
        tables=[]
        for grp in groups:
            if not grp: tables.append(None);continue
            cols=[]
            for j in range(z+1):
                ts=[sum(p*old[j+b+x][j] for b,p in grp) for x in range(z-j+1)]
                # For non-backtracking target choices the promoted number
                # is x_i successes' complementary misses at pre-owner i.
                # sum_i x_i=z-m-w. Bound sum_i (t[x_i]-t[0]) by that
                # total times the largest chord slope up to that total.
                slopes=[0]
                for x in range(1,len(ts)):
                    slopes.append(max(slopes[-1],ceil(ts[x]-ts[0],x)))
                cols.append((ts,slopes))
            tables.append(cols)
        cur=[]
        for m in range(z+1):
            ans=0
            for v,pv in enumerate(binrow(16,m)):
                if g and v==0:continue
                a=0
                for h,cols in enumerate(tables):
                    if cols is None:continue
                    lv=law.get((m,v,len(caps) if g else 4-h),U)
                    if not lv:continue
                    term=0
                    for w,pw in enumerate(binrow(16,z-m)):
                        j=v+w; ts,sl=cols[j]; missed=z-m-w
                        # Child t_{r+2} is uniform on 16 possible lines
                        # through t_{r+1}. If it equals t_r (one choice),
                        # every one of the m-v misses there is eligible.
                        # Otherwise, only misses at the selected line are.
                        avg=ts[m-v]+15*ts[0]+missed*sl[missed]
                        term+=pw*avg
                    a+=term*lv
                ans+=pv*a
            # Units: old, pb, lv, pw, pv. 16 choices of t_{r+2}.
            val=min(U,ceil(ans,16*U**4))
            cur.append(max(val,new[z-1][m]) if m<z else val)
        new.append(cur)
    return new

def pred(q,shapes):
    term=shapes[-1]
    assert term[2]
    d=len(term[0])-1; law=prefix_laws(term)
    t=[min(U,rnd(sum(p*law.get((m,v,d+1),U) for v,p in enumerate(binrow(1<<d,m)) if v)))
       for m in range(q+1)]
    old=[t[:z+1] for z in range(q+1)]
    for sh in shapes[-2::-1]:
        old=step(q,sh,old)
    # Each first target child has exactly 2 of the 32 initial lines as
    # parents, including the target itself.
    return min(U,initial(q,old))

def cascades(shapes,M):
    """Union over the deepest unvisited reconstructed root. All 16 children
    have actual visitors. Also require exact-leaf suppliers at distant guards;
    a supplier may be one of the 16 visitors or any other history.
    """
    n=len(shapes); guards=[i for i,s in enumerate(shapes) if s[2]]
    def partitions(seq):
        if not seq:
            yield (); return
        x,*rest=seq
        for p in partitions(rest):
            yield ((x,),)+p
            for i in range(len(p)): yield p[:i]+((x,)+p[i],)+p[i+1:]
    def path(block,k=None):
        required=[]
        for j in block:
            d=len(shapes[j][0])-1
            required.append((j,min(j+1,n-1),Q(1,1<<d)))
        if k is not None: required.append((k,k,1))
        required.sort()
        ans=Q(1,32 if required[0][0]==0 else 256)
        end=required[0][0]
        for j,h,f in required:
            assert j>=end
            ans*=f*(M[j-end] if j>end else 1)
            end=h
        return ans*(256 if k is not None else 1)
    scale=256*Q(prod(L-i for i in range(16)),(256*T)**16)
    total=0
    for r in range(1,n-1):
        if shapes[r-1][2] or shapes[r][2]:continue
        k=r+1
        far=[j for j in guards if not j<=k<=min(j+1,n-1)]
        # Partition by equality of supplying history. Distinct histories'
        # requirements factor conditional on the 16 designated visits.
        # Overbound the number of injective assignments, not their joint law.
        bound=sum(prod(16*path(bl,k)+Q(L-16,T)*path(bl) for bl in part)
                  for part in partitions(far))
        total+=scale*min(1,bound)
    return total

def bound(shapes=CAND,cut=47):
    p=mass();total=2*p[C+1]
    for q in range(C+1):
        v=pred(q,shapes) if q<=cut else direct_upper(q,shapes)
        total+=rnd(p[q]*v)
    deep=cascades(shapes,kernel_max(line,len(shapes)-1))
    return Q(total,U),deep

if __name__=='__main__':
    direct,deep=bound()
    _,_,g=gate(CAND); up=direct+deep
    print('direct',bits(direct),'deep',bits(deep),'conditional',bits(up),
          'raw',bits(up*g),'margin',bits(ALLOW/(up*g)))
