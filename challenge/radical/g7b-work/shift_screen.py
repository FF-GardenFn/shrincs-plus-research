"""Screen fixed-sum shapes with a depth-two terminal, using a shift-equivalent
affine route. A single occupancy row is ONLY a priority score. The bounded
shortlist is evaluated separately with all 68 rows and reconstruction terms.
"""
from itertools import product
from functools import lru_cache
from occupancy import *
from neighbours import cost
from root_search import cheapest
from line_model import ledger, gate, moment

@lru_cache(None)
def costret(sh):
    nf,size,v,tot,lim,build,fixed=ledger(sh)
    w=cheapest(lim-tot)
    if w is None: return None
    delta,dv,rg,words,kg=w
    return (fixed+delta,tot+dv,rg,words,kg)

def qscore(sh,q=15):
    a=terminal(q,row(sh[-1]))
    for s in sh[-2::-1]:a=row(s).step(q,a)
    return initial(q,a)

def top(choices,n):
    # Fixed work cap below which retuned WOTS rank counts imply passing
    # moment at the inherited gate. The final points get an explicit MGF.
    ranks=[]
    for sh in set(choices):
        w=costret(sh)
        if w and w[0]<=3396500:
            ranks.append((qscore(sh),sh))
    return sorted(ranks)[:n]

def rough():
    short=((8,12,16),16,True)
    mains=[]
    for c in product((5,7,9,11),(5,7,9,11),(5,7,9),(3,4,5,6)):
        for s in (9,11,13,15):
            if max(c)>s or cost((c,s,False))[1]>240:continue
            mains.append((c,s,False))
    def make(c,f=short,root=R0,gd=G):
        return (root,)+(c,)*4+(gd,)+(c,)*5+(f,)
    pool=top((make(c) for c in mains),6)
    print('ordinary shortlist',[(round(bits(Q(u,U)),3),sh[1]) for u,sh in pool],flush=True)
    fs=[((a,b,h),s,True) for a,b,h in product((4,8,12),(5,9,13),(8,14,20))
        for s in (10,14,18,22) if max(a,b,h)<=s+3 and s<=a+b+h]
    pool=top((make(sh[1],f) for _,sh in pool for f in fs),6)
    print('terminal shortlist',[(round(bits(Q(u,U)),3),sh[1],sh[-1]) for u,sh in pool],flush=True)
    roots=[R0]+[(c,s,False) for c in ((5,6,8,10),(5,8,10,12),(6,9,10,9),(7,7,7,7),(8,10,10,10),
                                      (10,10,10,10),(7,10,12,14),(4,6,7,9))
                for s in (11,14,17,20)]
    guards=[G]+[(c,s,True) for c in ((4,5,6,4,6),(5,6,7,6,7),(5,7,8,6,9),(6,6,7,5,9))
                for s in (10,12,14,16)]
    pool=top((make(sh[1],sh[-1],rt,gd) for _,sh in pool for rt in roots for gd in guards),10)
    for u,sh in pool:
        print('priority',bits(Q(u,U)),sh[0],sh[1],sh[5],sh[-1],costret(sh),flush=True)
    return pool

from fractions import Fraction as Q
if __name__=='__main__':rough()
