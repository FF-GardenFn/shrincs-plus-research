"""Reprice the finite family; --audit also recomputes every stored geometry floor."""
from fractions import Fraction as F
from pathlib import Path
import argparse
from frontier_geometry import level, words, gate
from frontier_coverage import histogram,visit2,any_words,probability
from frontier_retune import moment_ticks,rootscale,bound_from_hist
from frontier_axes import bank

def expected():
    from itertools import product
    g=set(product(range(9,12),range(6,11),range(2,7)))
    g.update((h,8,4) for h in range(6,15))
    g.update((10,s,12-s) for s in range(1,13))
    g.update((10,8,e) for e in range(24))
    return {t for t in g if level(t[0],1,44,t[1],t[2])}

def check(row):
    h,s,e,bb,y,audit,*edgearg=row;edge=bool(edgearg and edgearg[0]);g=level(h,1,44,s,e);m=45-s;bare=44+s+2*e
    init=F(y,1<<128);hh=None
    if audit:
        hh=histogram(h,45,s,e,bb)
        uniform,_=bound_from_hist(hh,g,m,506-2*e,bare)
        assert int(uniform*(1<<128))==y
    total=narrow=0;weak=None;weak_n=None;pending={}
    for w in range((506-2*e)//bare):
        for v in range(min(w*m,506-2*e-(w+1)*bare)+1):
            d=words(m,w,v);simple=max(init,F(1,g*d))
            for b in range(16):
                price=(w+1)*bare+2*e+v+b
                if price>506+int(edge):break
                if edge and (price!=507 or b==0):continue
                enc,k=gate(g,d,1<<b)
                if not k:continue
                fac=F(enc,1<<129)*visit2(b)[0];score=simple*fac
                if b<=5:
                    narrow+=1; weak_n=score if weak_n is None else min(weak_n,score)
                if bank(h,b,w)-int(b>0)>3744996:continue
                total+=1
                if score<=1:
                    if (w,v) not in pending:pending[w,v]=[]
                    pending[w,v].append((b,fac))
                else:weak=score if weak is None else min(weak,score)
    # Each new histogram is a lower bound in its own right. Only small open sets
    # need a word-specific check; none of the old floors is increased by rounding.
    for breadth in (bb,max(bb+3,18),max(bb+6,22)):
        if not pending:break
        if hh is None or breadth!=bb:hh=histogram(h,45,s,e,breadth)
        r=any_words(hh,g,m)
        for (w,v),bs in list(pending.items()):
            t=moment_ticks(m,w,v)
            pp=max(init,r,F(sum(a*rootscale(t[i]+t[j]) for (i,j),a in hh.items()),(1<<192)*g**3))
            keep=[]
            for b,fac in bs:
                score=pp*fac
                if score<=1:keep.append((b,fac))
                else:weak=score if weak is None else min(weak,score)
            if keep:pending[w,v]=keep
            else:del pending[w,v]
    if pending:
        for (w,v),bs in list(pending.items()):
            p=probability(hh,g,m,w,v); keep=[]
            for b,fac in bs:
                score=p*fac
                if score<=1:keep.append((b,fac))
                else:weak=score if weak is None else min(weak,score)
            if keep:pending[w,v]=keep
            else:del pending[w,v]
    fail=sum(map(len,pending.values()))
    return h,s,e,narrow,int(1000*weak_n),total,fail,int(1000*weak),list(pending)[:3]

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--audit',action='store_true');ap.add_argument('--jobs',type=int,default=3)
    ap.add_argument('--verbose',action='store_true');ap.add_argument('--edges',action='store_true',help='only additional rows from returning the top pair without hashing it')
    args=ap.parse_args()
    rows=[tuple(map(int,line.split())) for line in Path(__file__).with_name('frontier-census.tsv').read_text().splitlines() if line and not line.startswith('#')]
    assert len(set(r[:3] for r in rows))==len(rows) and {r[:3] for r in rows}==expected()
    todo=[(*r,args.audit,args.edges) for r in rows]
    if args.jobs==1:
        res=[check(r) for r in todo]
    else:
        from multiprocessing import get_context
        # One independent geometry per process; do not retain its count tables in the next.
        with get_context('spawn').Pool(args.jobs,maxtasksperchild=1) as pool:
            res=[]
            for r in pool.imap_unordered(check,todo,chunksize=1):
                res.append(r)
                if args.verbose or r[6]:print(r,flush=True)
    print('geometries',len(res),'banks <=32',sum(r[3] for r in res),'least normalized lower x1000 floor',min(r[4] for r in res))
    print('bank-cost eligible',sum(r[5] for r in res),'not excluded',sum(r[6] for r in res),'least exclusion lower x1000 floor',min(r[7] for r in res))
if __name__=='__main__':main()
