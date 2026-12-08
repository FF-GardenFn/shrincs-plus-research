"""Finite same-address search. A partial sum can reject the tested upper
certificate, never reject the physical predicate. Full evaluation for survivors.
WOTS candidates retain the original rank capacity at layer 2 or increase it.
The fixed markup uses the rigorous leader geometric factors.
"""
from coverage import *
from pooled import law, gatesize, HERE
from math import log2
from itertools import product
import json

def vt(sh,g):
    c,s=sh;d=len(c)-g
    return 1+d+sum(c[:d])+s
def st(sh,g):
    c,s=sh;d=len(c)-g
    return 2**(d+1)-1+sum((2**(i+1))*cap for i,cap in enumerate(c[:d]))+(2**d*(1+c[-1]) if g else 0)

def coeff(w,L,v):
    return sum((-1)**j*comb(L,j)*comb(v-j*w+L-1,L-1) for j in range(min(L,v//w)+1))
@cache
def wv(w):
    goal=coeff(52,21,461)
    return next(v for v in range(21*(w-1)//2+1) if coeff(w,21,v)>=goal)

# Rational upper bound on 2^(16 D/B), from exp(n/1e12)
# with ln(2)<693147180560/10^12. Taylor remainder from n=100.
@cache
def moment(D):
    x=F(16*D*693147180560,3744996*10**12)
    t=F(1);a=t
    for i in range(1,101):t=t*x/i;a+=t
    a+=t*x/101/(1-x/102)
    return a*prod(F(x,10000) for x in [14900,11847,11696,11852,11468])
def nbytes(dc):
    W=35**(136+dc+41) << (123*(136+dc)+122*41+112)
    return ((W-1).bit_length()+7)//8
def patterns(n):
    yield [1]*n
    for k in (2,3,4):
        yield [k]*(n//k)+[1]*(n%k)
        if n%k:yield [1]*(n%k)+[k]*(n//k)

def grid():
    # Each entry is (c0, cOrd, cG, cL, raw group partitions before/after guard,
    # pooled sum offset per group and row sum halfwidth; optional new guarded rows).
    for n,sl in [(8,SL),(9,((0,),0)),(9,((12,12),12)),(9,((7,10,13),15)),
                 (9,((8,13,17),18)),(9,((10,16,20),23))]:
        for so in [SO,((6,8,9,5),12),((8,9,9,5),13),((8,10,10,5),14),((6,7,6,3),9),((7,8,8,4),12)]:
            for s0,sg in [(S0,SG),(((4,5,6,5),9),SG),(S0,((4,5,5,4,5),10))]:
                yield s0,so,sg,sl,([1]*4,[1]*(n-4)),0,0,()
        for a,b in product(patterns(4),patterns(n-4)):
            if max(a+b)==1:continue
            for delta,width in [(0,1),(0,2),(-1,27),(0,27)]:
                yield S0,SO,SG,sl,(a,b),delta,width,()
    # Undo part of one deletion by putting additional guards on ordinary leaves.
    # Extra guards can only reduce the occurrences needed in the BU union.
    for so in [SO,((5,6,7,4),9)]:
        for idx in [(2,),(2,8),(1,3,8)]:
            for gc in (0,2,5,7):
                for sl in [SL,((7,10,13),15)]:
                    yield S0,so,SG,sl,([1]*4,[1]*4),0,0,tuple((i,gc) for i in idx)

def calc_params(cfg):
    s0,so,sg,sl,(a,b),dx,width,ex=cfg;c,s=so
    n=sum(a+b);xs=dict(ex)
    code=32*16**(n+2)*(1<<(len(sl[0])-1))*len(words(*s0))*len(words(*sg))*len(words(*sl))
    v=vt(s0,False)+vt(sg,True)+vt(sl,True)
    D=32*st(s0,False)+256*(st(sg,True)+st(sl,True))
    blocks=[]
    for start,gr in ((1,a),(6,b)):
        rows=[]
        for k in gr:
            if k==1:
                g=start in xs;shape=(c+(xs[start],),s+(xs[start]+1)//2) if g else so
                code*=len(words(*shape));v+=vt(shape,g);D+=256*st(shape,g)
                rows.append((shape,g))
            else:
                S=k*s+dx; aa=max(0,s-width);bb=min(sum(c),s+width)
                shape,sz=law(c,k,S,aa,bb);code*=sz
                v+=k*(5+sum(c))+S;D+=256*k*st(so,False)
                rows += [(shape,False)]*k
            start+=k
        blocks.append(rows)
    dc=(n-9)*4+len(sl[0])-len(SL[0])+len(ex)
    S=nbytes(dc); gate=gatesize(code)[1]
    assert gate>=F(9006,10**9)
    V=2332-523+v;D=3387238-637183+31+D
    return blocks,V,D,S,gate

@cache
def main_q(args,q):
    fs=[rf(shape,g) for shape,g in args]
    K=term(*fs[-1],q);a=[K[:z+1] for z in range(q+1)]
    for f,_ in reversed(fs[:-1]):a=step(q,f,a)
    return init(q,a)

def sweep():
    out=[];seen=set();p=masses(LIFE)
    for cfg in grid():
        s0,so,sg,sl,*_=cfg
        reprcfg=repr(cfg)
        if reprcfg in seen:continue
        seen.add(reprcfg)
        (a,b),v,D,S,g=calc_params(cfg)
        opts=[]
        for w in range(52,58):
            V=v+wv(w)-461;cost=D+10752*(w-52)
            if V<=4121*S//5024 and cost<=3744996: # fixed work alone must fit
                if moment(cost)<=65536:opts.append((cost,V,w))
        args=tuple([(s0,False)]+a+[(sg,True)]+b+[(sl,True)])
        # Reject a failed upper even if the work budget already fails.
        # For each candidate this lower PART of that UPPER is exact in scaled units.
        part=0
        for q in [16,14,18,15,17,13,19,12,20,11,21,10,22,9,23,8,24,7,25,26]:
            part+=rnd(p[q]*main_q(args,q))
            if g*F(part,U)>ALLOW:break
        result=dict(design=reprcfg,bytes=S,priced_work=bool(opts),rank16=main_q(args,16),partial_margin=log2(ALLOW/(g*F(part,U))))
        if g*F(part,U)<=ALLOW:
            pieces=price(score([rf(s0)]+[rf(sh,gu) for sh,gu in a]+[rf(sg,True)],
                               [rf(sh,gu) for sh,gu in b]+[rf(sl,True)],diag_assert=False))
            x=sum(pieces);result['full_margin']=log2(ALLOW/(g*F(x,U)))
            if g*F(x,U)<=ALLOW and opts:
                d,ver,w=min(opts);result['pass']=dict(fixed=d,verifier=ver,W=w,moment_ceil=ceil(moment(d).numerator,moment(d).denominator),keygen=355071)
        out.append(result)
    best={}
    import ast
    for row in sorted(out,key=lambda x:x['rank16']):
        S=row['bytes']
        if not row['priced_work'] or S in best:continue
        cfg=ast.literal_eval(row['design'])
        s0,so,sg,sl,*_=cfg
        (a,b),_,_,_,g=calc_params(cfg)
        z=sum(price(score([rf(s0)]+[rf(sh,gu) for sh,gu in a]+[rf(sg,True)],
                          [rf(sh,gu) for sh,gu in b]+[rf(sl,True)],diag_assert=False)))
        best[S]=dict(design=repr(cfg),full_margin=log2(ALLOW/(g*F(z,U))))
    (HERE/'closest.json').write_text(json.dumps(best,indent=2)+'\n')
    (HERE/'neighbours.json').write_text(json.dumps(out,indent=1)+'\n')
    print('count',len(out),'budget eligible',sum(x['priced_work'] for x in out),'passing',[x for x in out if x.get('pass')])
if __name__=='__main__':sweep()
