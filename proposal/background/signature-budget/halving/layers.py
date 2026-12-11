"""Layer widths, field splitting and optimal heights from mixed-layers/search.py."""
from dataclasses import dataclass
from math import ceil, inf, log, log1p
from model import chain, digits, tip, up

@dataclass(frozen=True)
class Kind:
    m: str
    b: int
    n: int
    unit: int
    wire: int
    cen: object
    lo: int
    hi: int
    av: float      # best possible routine verify incl. tips, excluding heights
    mx: int
    upper: int     # largest possible saved suffix on top
    basic: int

def alphabet(logq, family, relax_abort=False, trial_cap=None):
    ans=[]
    # Both published signing-frontier grids and the suite constructor use 1..8.
    # Keep this format boundary also in the counter-reliability counterfactual.
    for b in range(1,9):
        if family in ("no-pad","source-TW") and 128%b: continue
        for m in (('T',) if family!='mixed' else ('T','C')):
            c=chain(m,b)
            hi=lo=0
            if m=='C':
                def usable(c):
                    return c.p>=1/trial_cap if relax_abort else c.miss-logq>=128
                if not usable(c): continue
                # Symmetric unimodal counts. Binary-search all admissible targets.
                bad=len(digits(b))-len(digits(b))//2
                while bad-hi>1:
                    mid=(hi+bad)//2
                    if usable(chain(m,b,mid)): hi=mid
                    else: bad=mid
                # The padded law is symmetric; the centre rounds UP for odd max.
                lo=-hi-(1 if (len(digits(b))-1)%2 else 0)
                assert chain(m,b,lo).miss==chain(m,b,hi).miss
            extra=tip(c.n)+(m=='C')
            ans.append(Kind(m,b,c.n,c.unit,16*c.n+2*(m=='C'),c,lo,hi,
                            extra+c.v-hi,extra+c.vmax-hi,c.vmax-lo,extra))
    return sorted(ans,key=lambda x:(-x.wire,x.m))

@dataclass(frozen=True)
class Forest:
    H:int
    a:int
    k:int
    g:int
    wire:int
    v:int
    fixed:int
    lowmean:int
    lowtail:int
    small:float

def filterq(g):
    if not g: return 4
    return 4*ceil(log(.01)/log1p(-2.**-g))

def fields(H,bottom,a,k,g):
    return (H-bottom<=64 and
            8*(up(a*k,8)+up(H-bottom,8)+up(bottom,8))+g<=256)

# Among all heights in the allowed interval, the i-th next doubling has a
# nondecreasing marginal cost. The top saves one join per added height.
def arrange(ks,H,kgcap,hmax,bottom=None):
    n=len(ks); top=n-1
    h=[1]*n
    upper=[hmax]*n
    upper[top]=min(hmax,((int(kgcap)+1)//ks[top].unit).bit_length()-1) if kgcap<inf else hmax
    if bottom is not None: h[bottom[0]]=upper[bottom[0]]=bottom[1]
    if h[top]>upper[top] or not sum(h)<=H<=sum(upper): return None
    increments=sorted(((k.unit<<z)-(i==top),i) for i,k in enumerate(ks)
                      for z in range(h[i],upper[i]))
    for _,i in increments[:H-sum(h)]: h[i]+=1
    return list(zip(h,ks))

