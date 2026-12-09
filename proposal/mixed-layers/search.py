"""Mixed TW / WOTS+C with filtered FORS. See RUNS.md for search certificates."""
import argparse, json, sys, time
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import ceil, floor, inf, log, log1p, log2, prod
from pathlib import Path

from model import (chain, digits, tree, tip, up, itsr, score, filter_miss,
                   DRAFT, REVIEW, LANEB, security, basecost, Tail, tail)

ROOT=Path(__file__).resolve().parent
D=score(*DRAFT)
KEYS=('avg','max','mean','p99','kg')
NAMES=('all','avg','max','mean','p99','kg','reserve1','reserve2')
def fmt(layers):
    return [[h,c.mode,c.b,c.offset] for h,c in layers]

def winner(args):
    layers,a,k,g=args
    return dict(layers=fmt(layers),a=a,k=k,g=g,**score(*args))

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

def alphabet(t):
    ans=[]
    for b in range(1,9):
        for m in ('T','C'):
            c=chain(m,b)
            hi=lo=0
            if m=='C':
                if c.miss-40<128+t: continue
                while chain(m,b,hi+1).miss-40>=128+t: hi+=1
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

@lru_cache(None)
def forests(t):
    out=[]
    for H in range(32,78):
        for a in range(1,21):
            for k in range(1,min(159,256//a)+1):
                if a*k+H>256 or 17+16*(H+k*(a+1)+18*up(H,13))>5131: continue
                if k*(3*(1<<a)-1)>D['p99']: continue
                sec=itsr(H,a,k)
                g=max(0,ceil(128+t-sec-1e-9))  # optimistic at an integer boundary; rescreen full rows
                if g>18 or not any(fields(H,b,a,k,g) for b in range(1,14)): continue
                b=3+k*(3*(1<<a)-1)+tip(k)
                v=4+H+k*(a+1)+tip(k)
                out.append(Forest(H,a,k,g,17+16*(H+k*(a+1)),v,b,
                                  b+4*(1<<g),b+filterq(g),sec+g-128))
    return out

# Among all heights in the allowed interval, the i-th next doubling has a
# nondecreasing marginal cost. The top saves one join per added height.
def arrange(ks,H,kgcap,fixtop,bottom=None):
    n=len(ks); top=n-1
    h=[1]*n
    upper=[13]*n
    upper[top]=min(13,((int(kgcap)+1)//ks[top].unit).bit_length()-1) if kgcap<inf else 13
    if fixtop is not None:
        if fixtop>upper[top]: return None
        h[top]=upper[top]=fixtop
    if bottom is not None: h[bottom[0]]=upper[bottom[0]]=bottom[1]
    if h[top]>upper[top] or not sum(h)<=H<=sum(upper): return None
    increments=sorted(((k.unit<<z)-(i==top),i) for i,k in enumerate(ks)
                      for z in range(h[i],upper[i]))
    for _,i in increments[:H-sum(h)]: h[i]+=1
    return list(zip(h,ks))

def layout(ks,f,kgcap):
    def bottom_order(row):
        if row is None: return
        for i,(h,_) in enumerate(row[:-1]):
            if fields(f.H,h,f.a,f.k,f.g): return [row[i]]+row[:i]+row[i+1:]
    row=arrange(ks,f.H,kgcap,None)
    v=bottom_order(row)
    if row is None or v: return v
    # Digest-byte boundaries can make the unconstrained cheapest bottom invalid.
    best=None; val=inf
    for i,k in enumerate(ks[:-1]):
        if k in ks[:i]: continue
        for b in range(1,14):
            if not fields(f.H,b,f.a,f.k,f.g): continue
            row=bottom_order(arrange(ks,f.H,kgcap,None,(i,b)))
            if row:
                cost=sum(k.unit<<h for h,k in row)-row[-1][0]
                if cost<val: best,val=row,cost
    return best

class Search:
    def __init__(self,name,initial=None,record=winner):
        self.record=record
        self.name=name
        self.reserve={'reserve1':1,'reserve2':2}.get(name,0)
        self.K=alphabet(self.reserve)
        self.caps={x:inf if x==name else D[x] for x in KEYS}
        self.count=Counter()
        self.best=None
        # Start with priced feasible witnesses; for reserve rows one additional
        # independent gate bit increases the reuse exponent by exactly one.
        start=[REVIEW,DRAFT,LANEB]
        for g in (10,11): start.append((*REVIEW[:3],g))
        if initial:
            start+=initial
        for args in start:
            self.submit(args)
        assert self.best
        self.F=forests(self.reserve)
    def submit(self,args):
        layers,a,k,g=args
        res=self.record(args)
        self.count['fully_scored']+=1
        if min(res['reuse'],res['abort'])<128+self.reserve: return False
        if any(res[x]>self.caps[x] for x in KEYS): return False
        if self.best is None or res['bytes']<self.best['bytes']:
            self.best=res
            self.count['improvements']+=1
        return True
    def offsets(self,row,f,fixed):
        """Complete offset feasibility search, after structural lower bounds."""
        K=[k for h,k in row]; heights=[h for h,k in row]
        top=K[-1]; cn=list(i for i,k in enumerate(K) if k.m=='C')
        cx=sum(k.basic+k.cen.v for k in K)+f.v
        cy=sum(k.basic+k.cen.vmax for k in K)+f.v
        need=ceil(max(cx-self.caps['avg'],cy-self.caps['max'])-1e-10)
        def trial(off):
            layers=[(h,chain(k.m,k.b,s)) for h,k,s in zip(heights,K,off)]
            topc=layers[-1][1]
            fail=security(layers,f.a,f.k,f.g)[1]
            if fail<128+self.reserve: return False
            mean=fixed-topc.v+4*(1<<f.g)+sum(1/c.p for h,c in layers if c.p)
            if mean>self.caps['mean']: return False
            if fixed-topc.vmax+filterq(f.g)+len(cn)>self.caps['p99']: return False
            return self.submit((layers,f.a,f.k,f.g))
        # Often all the required shifts can be spread in proportion to the
        # available movement. Try this before the exact branch search.
        cap=sum(K[i].hi for i in cn)
        if need>cap: return False
        seed=[0]*len(K)
        if need>0:
            for i in cn: seed[i]=need*K[i].hi//cap
            for i in sorted(cn,key=lambda i:-(need*K[i].hi%cap)):
                if sum(seed)>=need: break
                seed[i]+=1
        if trial(seed): return True
        # Optimistic stochastic bound: every non-top gate is at its mode.
        # On top even allow the largest skipped suffix AND the mode at once.
        baseps=tuple(sorted(K[i].cen.p for i in cn))
        law=top.cen.law if top.m=='T' else ((0,1.),)
        credit=0 if top.m=='T' else top.upper
        if fixed+4*(1<<f.g)+sum(1/p for p in baseps)-(
                top.cen.v if top.m=='T' else credit)>self.caps['mean']: return False
        if self.caps['p99']<inf and fixed+tail(f.g,baseps,law)[0]-credit>self.caps['p99']:
            return False
        ids=[i for i in cn if i!=len(K)-1]
        ids.sort(key=lambda i:(K[i].b,K[i].hi))
        topvals=[0] if top.m=='T' else sorted(range(top.lo,top.hi+1),key=lambda v:abs(v-seed[-1]))
        # For a fixed top, extra positive shift on a lower layer only worsens
        # signing and exhaustion if the verification inequalities already hold.
        for s in topvals:
            required=max(0,need-s)
            if required>sum(K[i].hi for i in ids): continue
            off=[0]*len(K); off[-1]=s
            def dfs(j,todo):
                if j==len(ids): return not todo and trial(off)
                i=ids[j]
                lo=max(0,todo-sum(K[z].hi for z in ids[j+1:]))
                if j and K[i]==K[ids[j-1]]: lo=max(lo,off[ids[j-1]])
                hi=min(K[i].hi,todo)
                if lo>hi:return False
                for v in sorted(range(lo,hi+1),key=lambda v:abs(v-seed[i])):
                    off[i]=v
                    if dfs(j+1,todo-v): return True
                return False
            if dfs(0,required):return True
        return False
    def search_kinds(self,ks,d,fs,wire,av,mx):
        self.count['multisets']+=1
        tops=list(dict.fromkeys(ks))
        # AM-GM gives a floor on ALL assignments of heights, even nonintegral.
        gm=2.**(sum(log2(k.unit) for k in ks)/d)
        maxsuffix=max(k.upper+tip(k.n)+13 for k in tops)
        kgcap=self.caps['kg']; capmean=self.caps['mean']; capq=self.caps['p99']
        for f in fs:
            if f.wire+wire>=self.best['bytes']: break
            if av+f.v>self.caps['avg'] or mx+f.v>self.caps['max']: continue
            est=d*gm*2.**(f.H/d)-d-maxsuffix-0.01
            if est+f.lowmean>capmean or est+f.lowtail>capq: continue
            self.count['structural_pairs']+=1
            for t in tops:
                rest=list(ks); rest.remove(t)
                row=layout(rest+[t],f,kgcap)
                if not row: continue
                H=sum(h for h,k in row); ht=row[-1][0]
                treebase=sum((k.unit<<h)-1 for h,k in row)-tip(t.n)-ht
                if treebase-t.upper+f.lowmean>capmean or treebase-t.upper+f.lowtail>capq: continue
                if self.offsets(row,f,treebase+f.fixed): break
    def run(self):
        K=self.K; vm=self.caps['max']; va=self.caps['avg']
        for d in (5,4,6,3,*range(7,18)):
            # Generous independent minima. They only remove entire multiset branches.
            fs=[f for f in self.F if d<=f.H<=13*d and
                min(self.caps['p99']-f.lowtail,self.caps['mean']-f.lowmean)
                >=d*min(k.unit for k in K)*2.**(f.H/d)-d-max(k.upper+tip(k.n)+13 for k in K)-.01]
            fs.sort(key=lambda f:f.wire)
            if not fs:continue
            fb,fv=fs[0].wire,min(f.v for f in fs)
            # Supporting linear inequalities couple bytes and minimum verifier work.
            # Use the single binding verifier metric for these cheap prefix checks.
            attr='mx' if va==inf else 'av'; vc=vm if va==inf else va
            alphas=(0,.25,.75,1.5,3.)
            mins=[[min(k.wire+z*getattr(k,attr) for k in K[i:]) for z in alphas] for i in range(len(K))]
            fmins=[min(f.wire+z*f.v for f in fs) for z in alphas]
            def visit(ix,acc,width,v,x):
                n=d-len(acc)
                if width+fb>=self.best['bytes'] or v+fv>va or x+fv>vm:return
                if not n:
                    self.search_kinds(acc,d,fs,width,v,x)
                    return
                vx=x if va==inf else v
                if any(width+z*vx+n*m+fmin>=self.best['bytes']+z*vc+1e-7
                       for z,m,fmin in zip(alphas,mins[ix],fmins)):return
                for i in range(ix,len(K)):
                    k=K[i]
                    visit(i,acc+[k],width+k.wire,v+k.av,x+k.mx)
            visit(0,[],0,0,0)
        return self.best

def main():
    p=argparse.ArgumentParser()
    p.add_argument('name',choices=NAMES)
    ns=p.parse_args()
    tic=time.process_time()
    obj=Search(ns.name)
    res=obj.run()
    print(ns.name,json.dumps(res,sort_keys=True),dict(obj.count),'CPU',round(time.process_time()-tic,3),flush=True)

if __name__=='__main__':main()
