"""Inspect a finite forest neighbourhood at the inherited rates. Stop early
ONLY if nonnegative terms already make the proposed upper certificate too
large, never to claim actual failure. Passing requires a full sum.
"""
from root_search import *
from collections import Counter
from pool_bound import evaluation
def cases():
    # One removed round; extra guard(s) or changed ordinary caps/sums.
    for c in [GL[0],(6,7,8,5),(7,8,8,5),(8,8,8,4),(7,10,8,4)]:
        for s in [10,11,12,13]:
            for loc in [(),(0,),(2,),(4,),(7,),(2,7),(2,8),(2,4,7)]:
                a=[R0]+[(c,s,False)]*4+[G]+[(c,s,False)]*4+[F]
                for i in loc:a[i]=((6,7,6,3,9),12,True)
                yield 'delete',None,tuple(a[:6]),tuple(a[6:])
    # Keep the round; shorter guarded terminal and/or a shallower first tree.
    for o in [R0,((4,6,8,10),11,False)]:
        for f in [((5,7,12),10,True),((6,10,14),12,True),((8,12,20),18,True)]:
            for u in [16,32]:
                yield 'keep',u if u<32 else None,(o,)+(GL,)*4+(G,),(GL,)*5+(f,)
    for u,a,b in shapes():
        if costs(u,a,b)[0]<2844:yield 'keep',u,a,b
def exact_check():
    p=mass();qs=sorted(range(C+1),key=lambda q:abs(q-15))
    seen=set();stat=Counter()
    for key,u,a,b in cases():
        if (u,a,b) in seen:continue
        seen.add((u,a,b)); sz,lim,costs1=costs(u,a,b) if u else price(a,b)
        # same rounded 5 search factors as leader; 3,396,500 is a conservative
        # fixed-work screen (we make no impossibility claim for discarded rows).
        if not costs1 or costs1[0]>3396500:stat[key,'cost screen']+=1;continue
        direct=0
        for q in qs:
            if u is None: val=halves(q,list(map(row,a)),list(map(row,b)))[0]
            else: val=run(q,u,a,b)[0]
            direct+=rnd(p[q]*val)
            if GATE*Fraction(direct,U)>ALLOW:break
        else:
            if u is None:
                cond=calc(a,b); gate=gate_for(a+b)
            else:
                _,_,gate,cond=full(u,a,b)
            if gate*cond<=ALLOW:
                print('PASS',key,u,a,b,sz,costs1,bits(ALLOW/(gate*cond)),flush=True)
                stat[key,'passes']+=1;continue
        stat[key,'certificate misses']+=1
    print('tested',len(seen),dict(stat),flush=True)
if __name__=='__main__':exact_check()
