"""A deterministic lower bound: true target quartets, independent dominated
prior row words proved feasible by transport. Keep only direct Model E terms;
floor arithmetic, omitted histories / local cells / target sums count zero.
"""
from pooled import law,gatesize,nominal,HERE
from coverage import *
from coupling import mix
from math import log2
import sys,json

@cache
def b16(n):
    return tuple((U*comb(n,k)*15**(n-k))>>(4*n) for k in range(n+1))
@cache
def lcols(f,z):
    C=[0]*(z+1)
    for m in range(z+1):
        a=b16(z-m); k=[0]*(z+1)
        for v,x in enumerate(b16(m)):
            for h,y in enumerate(a):
                k[v+h]+=x*y*f(v,m-v,z-m-h)
        for j,x in enumerate(k):C[j]|=(x>>448)<<(512*m)
    return C

def tmp(q,old):
    return [[sum(w*old[h+j][j] for h,w in enumerate(b16(q-z)))>>224 for j in range(z+1)] for z in range(q+1)]
def trans(q,f,t):
    out=[]
    for z in range(q+1):
        k=sum(c*x for c,x in zip(lcols(f,z),t[z]))
        a=[];mask=(1<<512)-1
        for m in range(z+1):
            a.append((k&mask)>>224);k>>=512
        out.append(a)
    return out
def nextrow(q,f,old):return trans(q,f,tmp(q,old))
def lowerlocal(shape,guard,t=None):
    a=local(shape,guard,target=t,down=True)
    return lambda v,o,u:a.get((v,o,0 if guard else u),0)
@cache
def layer(shape,g,t=None):return lowerlocal(shape,g,t)
def grp(q,S,allowed,source,old,fullN):
    # Mix by the exact count of target words at each subtotal. Normalize each
    # slice before packed multiplication and use the full book at the final slice.
    caps=SO[0];counts={i:len(words(caps,i)) for i in allowed}
    fs={i:layer((caps,source),False,i) for i in allowed}
    dp={0:(old,1)}
    low=min(allowed);high=max(allowed)
    for r in range(1,5):
        mixout={}
        for k,(M,n) in dp.items():
            tt=tmp(q,M)
            for s,f in fs.items():
                j=k+s
                if not (j+(4-r)*low<=S<=j+(4-r)*high):continue
                z=trans(q,f,tt); w=n*counts[s]
                if j not in mixout:mixout[j]=([[0]*(i+1) for i in range(q+1)],0)
                tot,N=mixout[j]
                for line,data in zip(tot,z):
                    for i,v in enumerate(data):line[i]+=v*w
                mixout[j]=tot,N+w
        dp={j:([[x//(fullN if r==4 else n) for x in li] for li in M],n) for j,(M,n) in mixout.items()}
    return dp[S][0]

def calc(which,qr,custom=None):
    g1=which=='g1';lo,hi=(9,13) if g1 else (0,27); ss=(44,44) if g1 else (39,40)
    pr={9:3,10:4,11:3} if custom is None else custom
    if not g1 and custom is None:
        pr={int(k):{int(j):v for j,v in vals.items()} for k,vals in json.loads((HERE/'surrogates.json').read_text()).items()}
    srcs=[mix(SO[0],4,s,lo,hi,pr if g1 else pr[s]) for s in ss]
    f0,fg,fl=layer(S0,False),layer(SG,True),layer(SL,True)
    N=[law(SO[0],4,s,lo,hi)[1] for s in ss]
    gate=gatesize(nominal([(4,ss[0],lo,hi)],[(4,ss[1],lo,hi)]))[1]
    # B=2,8 have exact dyadic bins for these q; all other operations floor.
    pm=masses(LIFE,up=False,n=max(qr)); total=0; out={}
    allowed=range(9,14) if g1 else range(0,24)
    for q in qr:
        assert q<56
        l=[sum(w*fl(v,m-v,0) for v,w in enumerate(binrow(8,m)))>>224 for m in range(q+1)]
        A=[l[:z+1] for z in range(q+1)]
        A=grp(q,ss[1],allowed,srcs[1],A,N[1]);A=nextrow(q,fg,A)
        A=grp(q,ss[0],allowed,srcs[0],A,N[0]);A=nextrow(q,f0,A)
        x=sum(w*sum(y*v for y,v in zip(binrow(2,z),A[z])) for z,w in enumerate(b16(q)))>>448
        out[q]=x*pm[q]>>224;total+=out[q]
        print(which,q,'single/additive',round(log2(out[q]/U),5),'margin to date',round(log2(ALLOW/(gate*F(total,U))),5),flush=True)
    if set(qr)==set(range(12,21)):assert gate*F(total,U)>ALLOW
    result=dict(mode=which,prior=pr,terms=out,unit=U,raw_lower_log2=log2(gate*F(total,U)),margin=log2(ALLOW/(gate*F(total,U))))
    (HERE/(which+'-lower.json')).write_text(json.dumps(result,indent=2)+'\n')
    return result
if __name__=='__main__':
    which=sys.argv[1];qr=list(map(int,sys.argv[2:])) or [16,14,18,15,17,13,19,12,20]
    calc(which,qr)
