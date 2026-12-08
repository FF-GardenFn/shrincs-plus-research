"""Refine optimistic rate frontiers and compute full upper certificates on
representatives. Output bounds on each family maximum; rates need not coincide."""
from k2_catalog import *
import time
def run():
    rec=pickle.loads((TMP/'catalog.pkl').read_bytes());cs=sorted(rec)
    meta={c:costs(c)[:4] for c in cs}
    def metrics(x,c):
        v,V,_,_=meta[c]
        return (x,x/v,x/V)
    groups=defaultdict(list)
    for c in cs:groups[c.d,c.m].append(c)
    for key,arr in groups.items():
        # Refine all potential winners, including on either rate separately.
        # A weaker interval for a loser is still a valid catalogue bound.
        best=[0,0,0]
        for c in arr:
            y=metrics(-bits(rec[c][1]),c);best=[max(a,b) for a,b in zip(best,y)]
        chosen=set()
        for i in range(3):
            chosen.update(sorted(arr,key=lambda c:metrics(-bits(rec[c][0]),c)[i],reverse=True)[:12])
        for c in arr:
            q=metrics(-bits(rec[c][0]),c)
            if q[0]>=106 or q[1]>=2.08 or q[2]>=.39:chosen.add(c)
        chosen=sorted(chosen)
        for j in range(0,len(chosen),400):
            block=chosen[j:j+400]
            ans=evaluate([(c,'phys',kk(c,8),20,0,7,25) for c in block])
            for c,a in zip(block,ans):rec[c][0]=max(rec[c][0],integral(a,0,7))
        print('refined',key,len(chosen),flush=True)
    (TMP/'front-lower.pkl').write_bytes(pickle.dumps(rec))
    return rec
def finalists(rec):
    groups=defaultdict(list);meta={c:costs(c)[:4] for c in rec}
    for c in rec:groups[c.d,c.m].append(c)
    chosen=set()
    for key,arr in groups.items():
        for idx in (None,0,1):
            # For finalists use a common q-window at higher accuracy. Partial
            # certificate exponents alone are NOT comparable as point estimates.
            pre=sorted(arr,key=lambda c:-bits(rec[c][0])/(meta[c][idx] if idx is not None else 1),reverse=True)[:8]
            g=pickle.loads((TMP/'grid.pkl').read_bytes()).get(key,[])[:2]
            pp=set(pre+[c for _,c in g if c in rec])
            ans=evaluate([(c,'phys',kk(c,10),24,0,5,32) for c in sorted(pp)])
            dct={}
            for c,a in zip(sorted(pp),ans):
                rec[c][0]=max(rec[c][0],integral(a,0,5));dct[c]=-bits(integral(a,0,5))/(meta[c][idx] if idx is not None else 1)
            chosen.add(max(pp,key=lambda c:dct[c]))
    opt=pickle.loads((TMP/'opt.pkl').read_bytes())
    for a in opt.values():chosen.add(a[0][0])
    mixed=pickle.loads((TMP/'mixed.pkl').read_bytes())
    distinct=[c for c in groups[3,3] if len(set(len(s[0])-s[2] for s in c.shapes[:-1]))>1]
    if distinct:chosen.add(max(distinct,key=lambda c:-bits(rec[c][0])))
    chosen.add(mixed[0][0])
    # Add high-coverage 8/3 points with multiple firewalls and the three top
    # whole-exponent candidates after q-window refinement.
    for key in [(3,3),(4,2)]:
        def top(ss):return sorted(ss,key=lambda c:-bits(rec[c][0]),reverse=True)[:2]
        arr=groups[key];chosen.update(top(arr))
        for j in (2,4,6):chosen.update(top([c for c in arr if sum(s[2] for s in c.shapes)>=j])[:1])
    return sorted(chosen)
def finish(rec):
    selected=finalists(rec);out={}
    # Second pass may be resumed from this scratch snapshot.
    (TMP/'selected.pkl').write_bytes(pickle.dumps(selected))
    for c in selected:
        lo,hi=full(c,cap=10);v,V,B,S=costs(c)[:4]
        rec[c][:2]=[max(rec[c][0],lo),min(rec[c][1],hi)];out[c]=rec[c]
        print('final',c.d,c.m,c.k,len(c.shapes),v,V,B,round(-bits(hi),4),round(-bits(lo),4),flush=True)
        (TMP/'detailed.pkl').write_bytes(pickle.dumps(out))
    save(rec);save(out,'k2-finalists')
    (TMP/'front.pkl').write_bytes(pickle.dumps(rec))
if __name__=='__main__':finish(run())
