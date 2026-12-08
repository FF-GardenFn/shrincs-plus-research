"""Ordered ablations on the actual 32-start/256-owner entry, fixed L."""
from k2_run import *
from occupancy import bits,R0,GL,G,F
from line_model import OLD
def main():
    c=Case(4,2,5,OLD); *_,P=costs(c); ref=Q(1506744997644522711747396022709925,U)
    rp=Q(L,T*P);lo=rp-Q(L*(L-1),2*(T*P)**2)
    print('pattern',bits(P),'replay I',-bits(rp),-bits(lo),flush=True)
    stages={}
    for mode in ('row','eq','dom','div','direct','foreign1','phys'):
        k=16 if mode in ('row','eq','dom') else 9
        h=25
        a,b=evaluate([(c,mode,k,h,up,0,85) for up in (0,1)])
        lo=integral(a,0);hi=integral(b,1)
        stages[mode]=(lo,hi)
        print(mode,'I',-bits(hi),-bits(lo),'tail-free estimator',-bits(sum(Q(masses(True,L,85)[i],U)*Q(b[i]) for i in range(len(b)))),flush=True)
    p=mass(); tail=Q(2*p[68],U)
    print('certificate',-bits(ref),'tail',bits(tail),'certificate bits paid for tail',bits(ref/(ref-tail)))
    qterms=[Q(masses(True,L,85)[i],U)*Q(b[i]) for i in range(len(b))]
    z=sum(qterms)
    print('direct occupancy shares',[(i,float(x/z)) for i,x in enumerate(qterms) if x/z>0.05])
    from calibrate import BASE,published
    from occupancy import rnd
    from k2_bounds import shadow
    directtable=sum(rnd(mass()[i]*v) for i,v in enumerate(published((BASE/'OccDP.lean').read_text(),'f5PredArr')))
    print('certificate increment, local truncation+rounding interval',bits(Q(directtable,U)/stages['phys'][1]),bits(Q(directtable,U)/stages['phys'][0]))
    print('certificate increment, recursive exception reserve',bits((ref-tail)/Q(directtable,U)))
    print('q8 direct I',-bits(b[8]),'fraction of shallow contribution at q=12..20',float(sum(qterms[12:21])/z))
    print('map-independent two-complete-route-donor witness I',-bits(shadow(c,2)-shadow(c,1)))
    print('total loss',bits(P)+bits(ref))
if __name__=='__main__': main()
