"""Price local forest shapes and select WOTS retunings with non-decreasing rank counts."""
from occupancy import *
from itertools import product
from decimal import Decimal, getcontext
getcontext().prec=55
LG=(23,22,21,20); RG=(36,43,52,69); OLDV=(361,407,461,509); LE=(1024,1024,512,257)
@cache
def wc(l,w,v):return sum((-1)**j*comb(l,j)*comb(v-w*j+l-1,l-1) for j in range(min(l,v//w)+1))
@cache
def opts(i):
    l,w,v=LG[i],RG[i],OLDV[i];t=wc(l,w,v);out=[]
    for d in range(-1,10):
        if i==3 and d>7: continue
        a=w+d;b=l*(a-1)//2
        if wc(l,a,b)<t:continue
        low=0
        while low<b:
            m=(low+b)//2
            if wc(l,a,m)>=t:b=m
            else:low=m+1
        out.append((l*d*LE[i],low-v,d,low))
    return out
def cost(sh):
    cap,s,g=sh;d=len(cap)-int(g)
    return (1+d+s+sum(cap[:d]), (2<<(d))-1+sum((2<<i)*c for i,c in enumerate(cap[:d]))+((1<<d)*(1+cap[-1]) if g else 0))
def price(upper,lower):
    shapes=upper+lower
    chains=136+sum(len(x[0]) for x in shapes)-49
    bits=35**(chains+41) << (123*chains+122*41+112)
    size=((bits-1).bit_length()+7)//8;limit=size*4121//5024
    V=2332+sum(cost(s)[0] for s in shapes)-523
    D=3387238+sum(cost(s)[1]*(256 if i else 32) for i,s in enumerate(shapes))-(637183-31)
    best=None
    for a in product(*[opts(i) for i in range(4)]):
        v=V+sum(x[1] for x in a);fixed=D+sum(x[0] for x in a)
        if v<=limit and (best is None or fixed<best[0]):best=(fixed,v,[RG[i]+x[2] for i,x in enumerate(a)],[x[3] for x in a],355071+a[-1][2]*20*256)
    return size,limit,best
def calc(upper,lower,sample=False):
    if sample:
        # Compare at a single conditioning value only to prioritize points.
        v=halves(15,list(map(row,upper)),list(map(row,lower)))[0]
        return round(bits(Fraction(v,U)),4)
    p=[halves(q,list(map(row,upper)),list(map(row,lower))) for q in range(C+1)]
    return Fraction(sum(sums(p,sites=(16*max(0,len(upper)-2),16*max(0,len(lower)-2)))),U)
def gate_for(shapes):
    D=32*16**(len(shapes)-1)*8
    for caps,s,g in shapes:D*=count(tuple(c+1 for c in caps),s)
    return propose_gate(D)[0]
def try_shapes():
    for new in (False,True):
        for h in [(R0[0],12),((8,12,12,12),18),((8,12,14,14),21),((10,16,16,16),27)]:
            first=(h[0]+((10,) if new else ()),h[1],new)
            for rr in [(GL[0],11),((7,8,8,5),12),((8,8,8,4),12)]:
                s=(rr[0],rr[1],False);u=[first]+[s]*4+[G];l=[s]*4+[F]
                pr=price(u,l)
                if pr[2] and pr[2][0] <= 3400000:
                    print('new',new,h,rr,pr,'cond15',calc(u,l,True),flush=True)
if __name__=='__main__':try_shapes()
