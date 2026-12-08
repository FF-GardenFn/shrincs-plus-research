"""Finite neighbourhood, with a physical-failure/certificate-miss distinction.
All reported comparisons are integer or rational. No ranking score is a pass.
"""
from collections import Counter
from itertools import combinations
from line_model import *
from line_upper import cascades, bound
from lane_bound import lane_lower
from shift_screen import costret, qscore, rough
from occupancy import halves, row, sums
from packing import point

def shape_cases():
    short=[((8,8,12),12,True),((8,12,20),18,True),((12,13,20),22,True)]
    tiny=[((8,14),12,True),((12,16),14,True)]
    for n,terms in [(11,[F]),(12,[F]+short+tiny)]:
        for last in terms:
            for s in (GL,((7,7,9,4),11,False)):
                for ng in range(4):
                    for guards in combinations(range(n-1),ng):
                        sh=[R0]+[s]*(n-2)+[last]
                        for r in guards: sh[r]=G
                        sh=tuple(sh)
                        if ledger(sh)[1]<2844: yield sh

def routes():
    # The per-layer coordinate scaling (a,b)->(s*a,t*b) conjugates the
    # OWNER walk to (e,c*a*e+d*b). At the next layer t'=d*t,
    # s'=t'/(c*s), so edge e is relabeled s'*e. Uniform edge laws,
    # maxima of transition powers and a single exceptional second edge
    # carry over; no binary sibling isometry is claimed for a scaling.
    inv={a:next(b for b in range(1,16) if mul(a,b)==1) for a in range(1,16)}
    for c,d in product(range(1,16),repeat=2):
        s=t=1
        for r in range(12):
            T1=mul(d,t); S1=mul(T1,inv[mul(c,s)])
            assert mul(c,mul(s,S1))==T1
            s,t=S1,T1
    # For the actual line, all 16 values of e give 16-to-1 maps; the
    # 2-step target exception has probability 1/16 conditional on the
    # past INCLUDING the first edge (not just its marginal probability).
    pts=[set(line(p,e) for e in range(16)) for p in range(256)]
    assert max(len(a&b) for i,a in enumerate(pts) for b in pts[:i])==1
    for e in range(16):
        assert Counter(Counter(line(p,e) for p in range(256)).values())=={16:16}
    for p,a in enumerate(pts):
        two=Counter(v for u in a for v in pts[u])
        for u in a:
            assert sorted(two[v] for v in pts[u])==[1]*15+[16]
    # Independent owner-dependent XOR in every local tree is a prefix-
    # preserving relabeling, including the entire reconstruction recursion.
    masks={tuple(mul(s,a)^t for a in range(16)) for s,t in product(range(16),repeat=2)}
    masks.update(tuple((((a<<1)&15)|(a>>3))^t for a in range(16)) for t in range(16))
    assert len(masks)==272
    for mask in masks:
        for a in range(16):
            for j in range(4):
                assert {((0^mask[a])>>(3-j))^((e^mask[a])>>(3-j)) for e in range(16)
                        if e>>(3-j)==1}=={1}
    return 15**2,len(masks)

def search():
    print('map families',routes(),flush=True)
    M=kernel_max(line,11); p=mass()
    stat=Counter(); largest_kill=Counter()
    candidates=set(shape_cases())
    print('placement and terminal shapes',len(candidates),flush=True)
    # Also consider the selected cap-and-weight variants, separately reported
    # from the prescribed placements. Full or early rational tests follow.
    selected={sh for _,sh in rough()}
    print('selected extra shift shapes',len(selected-candidates),flush=True)
    for sh in sorted(candidates|selected):
        n=len(sh);size=ledger(sh)[1]; _,_,rate=gate(sh)
        w=costret(sh)
        if not w or w[4]>395263 or moment(w[0],rate)>65536:
            stat['cost screen',n]+=1;continue
        if sh in candidates:
            lane=lane_lower(sh)
            assert lane*rate>ALLOW, ('unresolved lane',sh)
            stat['physical lane kill',n]+=1
            lo=lower(sh,M)
            if lo*rate>ALLOW:
                stat['physical line kill',n]+=1
                largest_kill[size]+=1
            else:
                # A nonnegative term of this UPPER bound is enough to
                # reject that certificate; it doesn't prove physical failure.
                deep=cascades(sh,M)
                if deep*rate>ALLOW: stat['line upper miss',n]+=1
                else:
                    direct,deep=bound(sh); up=direct+deep
                    stat['line upper pass' if rate*up<=ALLOW else 'line upper miss',n]+=1
                    if rate*up<=ALLOW:print('LINE PASS',size,sh,w,bits(ALLOW/(rate*up)))
        part=0
        for q in (15,16,14,17,13,18,12,19,11,20,10,21):
            part+=rnd(p[q]*qscore(sh,q))
            if rate*Q(part,U)>ALLOW:break
        if rate*Q(part,U)>ALLOW:stat['shift upper miss',n]+=1;continue
        # If a partial sum does not reject, actually price the full certificate.
        guards=[i for i,s in enumerate(sh[:-1]) if s[2]]
        if guards:
            j=min(guards,key=lambda j:abs(2*j+1-n))
            a,b=list(map(row,sh[:j+1])),list(map(row,sh[j+1:]))
            pred=[halves(q,a,b) for q in range(C+1)]
            up=Q(sum(sums(pred,sites=tuple(16*max(0,len(x)-2) for x in (a,b)))),U)
        else:
            up=Q(sum(rnd(p[q]*qscore(sh,q)) for q in range(C+1))+2*p[C+1],U)
            up+=256*n*Q(prod(L-i for i in range(16)),(256*T)**16)
        stat['shift upper pass' if rate*up<=ALLOW else 'shift upper miss',n]+=1
        if rate*up<=ALLOW:print('SHIFT PASS',size,sh,w,bits(ALLOW/(rate*up)))
    print('search counts',sorted(stat.items()),'physical kills by bytes',sorted(largest_kill.items()))
    # Passing neighbour: injective fixed-edge affine XOR shift, 12 original
    # shapes, original gate. Once packed, carbon-copy occupation law.
    a,b=list(map(row,OLD[:6])),list(map(row,OLD[6:]))
    up=Q(sum(sums([halves(q,a,b,True) for q in range(C+1)])),U)
    assert up==Q(1506744997644522711747396022709925,U) and GATE*up<=ALLOW
    print('passing XOR shift margin',bits(ALLOW/(GATE*up)),flush=True)
    point()

if __name__=='__main__': search()
