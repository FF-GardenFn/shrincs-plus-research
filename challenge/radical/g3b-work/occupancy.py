"""Integer Model E / firewall calculation. No exported numeric tables used as inputs."""
from functools import lru_cache
from itertools import product
from math import comb, prod, log2
from collections import Counter
from fractions import Fraction

cache = lru_cache(None)
B = 224
U = 1 << B
T = 1 << 37
L = (1 << 40) + (1 << 31) + (1 << 20)
C = 67
LO = (1 << 129) - 64 * ((1 << 128)//35 + 1) - 4
ALLOW = Fraction(LO,1 << 256) * Fraction(1 << 50,(1 << 50)+1)
GATE = Fraction((1209*T)*(1 << 64)*(61777*375*240**5)*(8950*240**4*1218*510),1 << 256)
R0 = ((6,9,10,9),12,False)
GL = ((7,8,8,4),11,False)
G = ((5,6,7,6,7),12,True)
F = ((5,7,11,14),17,True)
def ceil(n,d): return -(-n//d)
def rnd(n,k=1): return (n+((1 << (k*B))-1)) >> (k*B)
def bits(x): return log2(float(x))
@cache
def binrow(d,n):
    return tuple(ceil(U*comb(n,k)*(d-1)**(n-k),d**n) for k in range(n+1))
def mass(n=L,up=True):
    div=ceil if up else int.__floordiv__
    b=div(U*(T-1),T); x=U; e=n
    while e:
        if e&1: x=div(x*b,U)
        b=div(b*b,U); e//=2
    out=[x]
    for k in range(1,C+2): out.append(div(out[-1]*(n-k+1),k*(T-1)))
    return out
@cache
def surj(n,k):
    return sum((-1)**j*comb(k,j)*(k-j)**n for j in range(k+1))
@cache
def bu(q,sites=64):
    return min(U,sites*ceil(U*sum(comb(q,k)*240**(q-k)*surj(k,16) for k in range(16,q+1)),256**q))
@cache
def cross(mask,n=18):
    a=[1]+[0]*n
    for i,k in enumerate((8,4,2,1)):
        w=[k**j-(surj(j,k) if mask>>i&1 else 0) for j in range(n+1)]
        a=[sum(comb(t,j)*a[t-j]*w[j] for j in range(t+1)) for t in range(n+1)]
    return a
@cache
def count(lens,weight):
    # [x^weight] product (1+...+x^(length-1)), packed without carries.
    if 0 in lens: return 0
    stride=max(1,prod(lens).bit_length())
    mask=(1<<stride)-1
    return (prod(((1<<(stride*k))-1)//mask for k in lens)>>(stride*weight))&mask
@cache
def local_table(shape):
    caps,s,g=shape
    depth=len(caps)-int(g); D=1<<depth
    words=[t for t in product(*(range(c+1) for c in caps)) if sum(t)==s]
    N=len(words)
    max_m=8 if g else 6
    cells=[(v,o) for v in range(int(g),max_m+1) for o in range(max_m+1-v)]
    accum={c:[0]*(1 if g else 19) for c in cells}
    for mask in range(1<<len(caps)):
        # Given target word t, a exact-edge choices and d (edge,word)
        # unequal-edge choices miss ALL coordinates named by mask.
        hist=Counter()
        for t in words:
            lens=[c+1 for c in caps]
            d=0
            for i in range(len(caps)):
                if i<depth and not mask>>i&1:
                    d+=(1<<(depth-1-i))*count(tuple(lens),s)
                if mask>>i&1: lens[i]=t[i]
            hist[count(tuple(lens),s),d]+=1
        sign=(-1)**mask.bit_count()
        for (v,o),acc in accum.items():
            val=sign*sum(n*a**v*d**o for (a,d),n in hist.items())
            if g: acc[0]+=val
            else:
                for u,h in enumerate(cross(mask)): acc[u]+=val*h
    ans={}
    for (v,o),acc in accum.items():
        for u,x in enumerate(acc):
            den=N**(1+v+o)*(D-1)**(o+u)
            assert 0<=x<=den
            ans[(v,o,u)]=ceil(U*x,den)
    return ans
def standard(shape):
    table=local_table(shape)
    if shape[2]:
        return lambda v,o,u: 0 if v==0 else table.get((v,o,0),U)
    return lambda v,o,u: table.get((v,o,u),U)

class Row:
    def __init__(self,law,depth=4):
        self.law=law;self.depth=depth
        self.kernel=cache(self.kernel)
    def terminal(self,z):
        return [rnd(sum(a*self.law(v,m-v,0) for v,a in enumerate(binrow(1<<self.depth,m)))) for m in range(z+1)]
    def kernel(self,z):
        # m full-owner matches of z recent-nibble matches; j match
        # both recent and outgoing, of which v from the full owner.
        out=[]
        for m in range(z+1):
            a=binrow(16,m); h=z-m; b=binrow(16,h); tmp=[0]*(z+1)
            for v,av in enumerate(a):
                o=m-v
                for w,bw in enumerate(b):
                    tmp[v+w]+=av*bw*self.law(v,o,h-w)
            out.append(tuple(rnd(x,2) for x in tmp))
        return out
    def step(self,q,old):
        new=[]
        for z in range(q+1):
            p=binrow(16,q-z)
            tmp=[rnd(sum(a*old[j+b][j] for b,a in enumerate(p))) for j in range(z+1)]
            new.append([rnd(sum(map(int.__mul__,k,tmp))) for k in self.kernel(z)])
        return new

@cache
def row(shape):
    return Row(standard(shape),len(shape[0])-int(shape[2]))
def terminal(q,r):
    t=r.terminal(q)
    return [t[:z+1] for z in range(q+1)]
def initial(q,s):
    return rnd(sum(p*sum(map(int.__mul__,binrow(2,z),s[z])) for z,p in enumerate(binrow(16,q))),2)
def halves(q,upper,lower,diagonal=False):
    # Lists are in chronological order, each half ends at a guarded row.
    d=terminal(q,lower[-1])
    for r in lower[-2::-1]: d=r.step(q,d)
    lo=rnd(sum(p*(d[z][z] if diagonal else max(d[z])) for z,p in enumerate(binrow(16,q))))
    if diagonal: assert all(a[-1]==max(a) for a in d)
    both=upper[-1].step(q,d)
    up=terminal(q,upper[-1])
    for r in upper[-2::-1]:
        both=r.step(q,both);up=r.step(q,up)
    return initial(q,both),lo,initial(q,up)
def sums(pred,load=L,sites=(64,64)):
    p=mass(load); ans=[2*p[C+1],0,0,0]
    for q,(full,lo,up) in enumerate(pred):
        a,b=bu(q,sites[0]),bu(q,sites[1])
        for k,v in enumerate([rnd(p[q]*full),rnd(p[q]*a*lo,2),rnd(p[q]*b*up,2),rnd(p[q]*a*b,2)]): ans[k]+=v
    return ans
def propose_gate(nlocal, reference=GATE):
    # 203-bit local block after the 37-bit position and keyed 16-bit carry.
    # Include the 2^-16 carry test in the RAW probability.
    k=ceil(reference.numerator*(1<<219),reference.denominator*nlocal)
    assert k*nlocal <= 1<<203
    return Fraction(k*nlocal,1<<219),k
