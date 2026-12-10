"""Bound the other comparators using their own finite grids, not their JSON winners.

Ask only if a comparator could tie or improve a primary cell. Give it unlimited
P99 and no exhaustion constraint. An empty set is then a certificate for the
actual (stricter) problem, without assuming a security transfer for ranked OTS.
"""
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
import importlib.util
from math import ceil, comb, exp, fsum, inf, log, log1p, log2
import sys
from check import D, FLOORS, KG, M, MEAN, MULTS, OUT, P99
from solve import vmax

DIR=OUT.parent/'stateless-costs'


def module(name,file):
    spec=importlib.util.spec_from_file_location(name,DIR/(file+'.py'))
    m=importlib.util.module_from_spec(spec)
    sys.modules[name]=m
    spec.loader.exec_module(m)
    return m


def load():
    # The studies use conflicting absolute module names. Bind only during
    # import; afterwards each function retains its own module globals.
    old={k:sys.modules.get(k) for k in ('model','forests')}
    try:
        b=module('model','model')
        f=module('forests','forests')
        s=module('grid_search','search')
    finally:
        for k,val in old.items():
            if val is None: sys.modules.pop(k,None)
            else: sys.modules[k]=val
    return b,f,s


def screen(rows):
    b,f,s=load()
    counts=Counter()
    tests=Counter()
    hits=[]
    possibles=[]
    regs=('V0','V1','V2')
    widths={(reg,r):[rows[reg,m,r]['bytes'] for m in MULTS] for reg in regs for r in FLOORS}
    maxwire=max(max(v) for v in widths.values())
    means=[x*MEAN for x in MULTS]; kgs=[x*KG for x in MULTS]
    qs=[int(x*P99) for x in MULTS]
    def test(fam,wire,avg,mx,mean,kg,reuse,desc,qlo):
        # Lower m is the loosest size incumbent for this candidate. Compare
        # work to each stated budget directly, not a rounded displayed ratio.
        ix=max(bisect_left(means,mean),bisect_left(kgs,kg))
        qi=bisect_left(qs,qlo)
        if qi<len(MULTS):
            # Could it change the mixed-family binding diagnosis? Give away
            # all caps EXCEPT P99 and, for V0/V1, the singleton verifier cap
            # whose removal is already known to admit shorter mixed rows.
            for r in FLOORS:
                if reuse<128+r: continue
                for reg in regs:
                    if wire>=widths[reg,r][qi] or (reg=='V0' and avg>D['avg']) or (
                            reg=='V1' and mx>vmax(reg,wire)): continue
                    for j in range(qi,len(MULTS)):
                        if wire>=widths[reg,r][j]: break
                        possibles.append((reg,MULTS[j],r,wire,fam,desc,qlo,mx,mean,kg))
        if ix==len(MULTS): return
        counts[fam]+=1
        for r in FLOORS:
            if reuse<128+r: continue
            for reg in regs:
                if wire>widths[reg,r][ix] or (reg=='V0' and avg>D['avg']) or mx>vmax(reg,wire): continue
                for j in range(ix,len(MULTS)):
                    if wire>widths[reg,r][j]: break
                    tests[fam]+=1
                    hits.append((fam,reg,MULTS[j],r,wire,desc))

    @lru_cache(None)
    def fr(h,top):
        fs=[]
        for a in range(4,21):
            for k in range(3,33):
                if b.gate_needed(h,a,k) or 8*(b.divup(k*a,8)+b.divup(h-top,8)+b.divup(top,8))>256: continue
                num,shift=b.moment(h,k)
                bits=a*k+shift-log2(num)
                forest=b.fors(a,k,0)
                fs.append((16*forest.count,b.HM+forest.verify,b.PR+b.HM+forest.build,bits,a,k))
        return sorted(fs)

    # An R encoder is also in the dense grid; count it once. No filtered FORS
    # paired with ranked encoders, and no mixed rank/T/C layers in this study.
    for d,h,top,heights in s.geometries('dense'):
        fs=fr(h,top)
        if not fs: continue
        for o in s.encoders('dense'):
            treeb,tv,ts,kg=b.treepart(o,d,top)
            if 17+treeb+fs[0][0]>maxwire: continue
            raw=d*kg-b.bind(o.l)-top-o.vmax+(d if o.draws else 0)
            if raw>4*P99: continue
            for fb,fv,sw,bits,a,k in fs:
                wire=17+treeb+fb
                if wire>maxwire: break
                test('dense' if o.radix else 'rank',wire,tv+fv,tv+fv,ts+sw,kg,bits,
                     (d,h,top,o.name,a,k),round(raw+sw))
    assert set(s.encoders('rank')).issubset(s.encoders('dense'))

    # Shape-filtered PORS. Same moment bound and integer domain admission as
    # forests.pors, raising the independent gate only for the higher floor.
    # Credit no security for passing the proof-shape test. To certify exclusions
    # even give it zero forest work for the *average* verifier.
    @lru_cache(None)
    def pors(h):
        fs=[]
        for a in range(10,21):
            for k in range(6,21):
                num,shift=b.moment(h,k)
                num*=k**k
                bits=shift+a*k-log2(num)
                g0=max(0,128+(num-1).bit_length()-shift-a*k)
                space=comb(1<<a,k)<<h
                for g in sorted({g0,max(g0,ceil(128+FLOORS[1]-bits))}):
                    if g>18 or space>1<<(256-g): continue
                    base=f.trial_count(space,g)
                    for i,n in f.shape_counts(a,k):
                        draws=base*comb(1<<a,k)/n
                        fq=4*ceil(log(.01)/log1p(-1/draws)) if draws>1 else 4
                        if 4*draws>4*MEAN:
                            # Safe also for sensitivities that waive mean but keep P99.
                            assert fq>4*P99
                            continue
                        fs.append((16*(i+1),b.HM+i+k,b.PR+b.HM*draws+3*(1<<a)-1,
                                   bits+g,a,k,i,g,b.PR+3*(1<<a)-1+fq))
        return sorted(fs)
    for d,h,top,heights in s.geometries('PORS'):
        fs=pors(h)
        for o in s.encoders('PORS'):
            treeb,tv,ts,kg=b.treepart(o,d,top)
            qt=d*kg-b.bind(o.l)-top-o.vmax
            if qt>4*P99: continue
            av=tv-d*(o.vmax-o.vmean)+b.HM
            for fb,fv,sw,bits,a,k,i,g,qf in fs:
                wire=17+treeb+fb
                if wire>maxwire: break
                test('PORS',wire,av,tv+fv,ts+sw,kg,bits,(d,h,top,o.name,a,k,i,g),qt+qf)
    print('CHECKED comparator screen (structures within broad wire/mean/keygen cut):',
          dict(counts),'potential ties or improvements:',dict(tests),flush=True)
    assert not hits, hits[:10]
    enc={o.name:o for o in s.encoders('dense')}
    @lru_cache(None)
    def price(fam,desc):
        d,H,h,name,a,k,*rest=desc
        num,shift=b.moment(H,k)
        if fam=='PORS':
            i,g=rest
            o=M.chain('T',int(name[1:]))
            shapes=f.shape_counts(a,k)
            draws=dict(shapes)[i]
            space=comb(1<<a,k)<<H
            p=(((1<<(256-g))//space)*(1<<H)*draws)/(1<<256)
            bits=shift+a*k-log2(num*k**k)+g
            kg=(o.unit<<h)-1
            fixed=d*kg-M.tip(o.n)-h+b.PR+3*(1<<a)-1
            lf=log1p(-p) if p<1 else -inf
            def surv(t):
                def single(s):
                    n=(t-fixed+s)//4
                    return 1. if n<=0 else exp(n*lf)
                return fsum(mass*single(s) for s,mass in o.law)
            lo=fixed-o.vmax; hi=fixed+4*ceil(5/p)
            while hi-lo>1:
                mid=(hi+lo)//2
                if surv(mid)>.01: lo=mid
                else: hi=mid
            assert surv(hi-1)>.01>=surv(hi)
            q=hi; mean=fixed+4/p-o.v
            # Verification follows the admitted shape. The wire has checked
            # zero fill; hash only occupied vertices. No extra reuse credit.
            tot=last=0
            for x,cum in shapes:
                if x>i: break
                tot+=x*(cum-last)
                last=cum
            assert last==draws
            av=b.HM+d*(o.v+M.tip(o.n)+h)+k+tot/draws
            mx=b.HM+d*(o.vmax+M.tip(o.n)+h)+k+i
            abort=-(1<<32)*lf/log(2)-40
            size=17+16*(d*(o.n+h)+i+1)
        else:
            o=enc[name]
            forest=b.fors(a,k)
            treeb,tv,ts,kg=b.treepart(o,d,h)
            size=17+16*forest.count+treeb
            mean=ts+b.PR+b.HM+forest.build
            ps=(1/o.draws,)*d if o.draws else ()
            q=d*kg-b.bind(o.l)-h+b.PR+forest.build+M.tail(0,ps,((o.vmax,1.),))[0]
            abort=-o.radix*log1p(-ps[0])/log(2)-40-log2(d) if ps else inf
            bits=a*k+shift-log2(num)
            av=mx=b.HM+forest.verify+tv
        return dict(family=fam,params=desc,bytes=size,mean=mean,p99=q,avg=av,max=mx,
                    kg=kg,reuse=bits,abort=abort)
    extra={}
    for reg,m,res,wire,fam,desc,qlo,mx,mean,kg in possibles:
        r=price(fam,desc)
        assert r['bytes']==wire and abs(r['mean']-mean)<1e-7 and r['max']==mx and r['kg']==kg
        assert r['p99']>=qlo and r['reuse']>=128+res
        if r['p99']>m*P99 or r['abort']<128: continue
        viol=tuple(k for k,no in (
            ('average',reg=='V0' and r['avg']>D['avg']),
            ('maximum' if reg=='V0' else 'verify',r['max']>vmax(reg,wire)),
            ('mean',r['mean']>MEAN*m),('kg',r['kg']>KG*m)) if no)
        assert viol
        key=((reg,m,res),viol)
        if key not in extra or wire<extra[key]['bytes']: extra[key]=r
    print('CHECKED comparator sensitivity:',len(possibles),'optimistic candidates;',
          [(key,r['family'],r['bytes']) for key,r in sorted(extra.items())],flush=True)
    return dict(counts),extra


if __name__=='__main__':
    from solve import primary
    screen(primary())
