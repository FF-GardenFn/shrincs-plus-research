"""Reproducible cost grid; one occupancy row prioritizes, never certifies.
k2_search.py later bounds complete cases incl. deep reconstruction."""
from k2_run import *
from occupancy import bits,GL,G,F,R0
from math import log2
from itertools import product
# Fixed-sum remaining lengths, top sibling to bottom then optional guard.
# Presets use more costly caps near the root (lower build multiplicity).
LIB={
1:([((12,),6,False)], [((12,12),12,True),((16,16),14,True)]),
2:([((9,7),7,False),((12,8),9,False)],
   [((9,8,9),10,True),((10,9,12),12,True),((12,12,15),14,True)]),
3:([((8,8,4),9,False),((9,9,5),9,False),((6,7,3),7,False),((8,6,3),7,False)],
   [((7,7,5,8),10,True),((7,6,5,6),9,True),((6,5,3,5),8,True),((8,8,7,11),12,True)]),
4:([GL,((8,7,6,3),9,False),((5,5,4,2),7,False)],
   [G,((5,5,4,3,5),8,True),((6,6,5,5,8),10,True)]),
5:([((6,6,5,5,3),9,False),((4,4,3,3,2),7,False)],
   [((5,4,4,3,3,5),8,True),((4,4,3,3,2,3),6,True)])}
TERM={1:((12,16),12,True),2:((8,12,16),14,True),3:F,4:G}
def places(n,j):
    if j==0:return ()
    # j internal guards approximately evenly spaced before terminal.
    return tuple((i*n)//(j+1)-1 for i in range(1,j+1))
def cases():
    for d,m in product(range(1,6),range(1,4)):
        for k in sorted({min(i,d*m) for i in [1,3,5,7,d*m]}):
            for n in range(6, min(45,1+(51-k)//d)+1):
                for dt in sorted({max(1,d-1),min(d,3)}):
                    for gl,gd in product(*LIB[d]):
                        for j in sorted({0,1,2,(n-1)//2,n//2,n-1}):
                            sh=[gl]*(n-1)+[TERM[dt]]
                            for i in places(n,j):sh[i]=gd
                            yield Case(d,m,k,tuple(sh))
def grid():
    grouped={};seen=set(); raw={}; ranks={}
    for case in cases():
        if case in seen:continue
        seen.add(case)
        d,m,k,ss,_=case
        nf,v,b,size,rate,kc,D=costs(case)
        if nf>51 or v>491 or b>647000 or kc*D>1<<203: continue
        # Additional survivors must meet their own byte-count compression cap for a score.
        prefix=(d,m); raw[prefix]=raw.get(prefix,0)+1
        # rigorous replay ceiling; screen only plots/scores, keep best representatives
        # of weak families as well. Density predicts a plausible area in code space.
        score=log2(D)-3
        grouped.setdefault((d,m,k,len(ss),sum(s[2] for s in ss)),[]).append((score,case))
    # Keep top few codebooks per shape/guard count, with enough target entropy.
    trials={}
    for key,v in grouped.items():
        p=key[:2]
        res=sorted(v,reverse=True)
        trials.setdefault(p,[]).extend(c for s,c in res[:2] if s>=108)
    import pickle
    rows=[]
    for p in sorted(raw):
        cases0=sorted(set(trials.get(p,[])))
        if not cases0: # keep informative low-rate controls
            cases0=[c for _,c in sorted((max(v) for key,v in grouped.items() if key[:2]==p),reverse=True)[:4]]
        # full lower at q=15 or direct-only as sorting criterion
        if not cases0:continue
        q=15
        lines=evaluate([(c,'phys',5,12,0,q,q) for c in cases0])
        vals=[]
        for c,(v,) in zip(cases0,lines):
            st=costs(c); score=-log2(v) if v>0 else 225
            vals.append((score,c))
        vals.sort(reverse=True);ranks[p]=vals
        print('u,m,cost-points,prioritized,best-q15',2**p[0],p[1],raw[p],len(vals),[(round(x,3),(c.k,len(c.shapes),sum(s[2] for s in c.shapes)),costs(c)[:4]) for x,c in vals[:2]],flush=True)
    (TMP/'grid.pkl').write_bytes(pickle.dumps(ranks))
    return ranks
if __name__=='__main__':grid()
