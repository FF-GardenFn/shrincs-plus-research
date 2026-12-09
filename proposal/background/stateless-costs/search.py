"""Search the stated finite grid; writes JSON for tables. Run from the workspace root."""
import json
from functools import lru_cache
from pathlib import Path
from model import (BASE, HM, PR, U, bind, cplus, divup, fors, gate_needed, ranks, tw)
from forests import pors, roundforest

ROOT = Path(__file__).resolve().parent
RULES = ('abs','483','820','both','printed','kg')
MULT = (1,2,4)
TYPES = ('TW','padded-TW','T+gate','C','C+gate','PORS','rank','dense','rounds','subtree')
WIDTHS = (*range(12,97),*range(98,129,2),*range(132,193,4),224,256)
JBITS = tuple(range(108,129,2))


@lru_cache(None)
def encoders(fam):
    if fam=='subtree':
        return encoders('rounds')
    if fam in ('TW','T+gate','PORS'):
        return tuple(tw(b) for b in (1,2,4,8))
    if fam=='padded-TW':
        return tuple(tw(b) for b in range(1,9))
    small = tuple(x for b in range(2,9) for bias in range(0,129,4)
                  if (x:=cplus(b,bias)))
    if fam in ('C','C+gate'):
        return small
    encs = set()
    for l in range(18,41):
        for w in WIDTHS:
            for j in ((128,) if fam=='rank' else JBITS):
                x = ranks(l,w,j,True)
                if x:
                    encs.add(x)
    if fam=='rounds':
        encs.update(small)
        encs.update(encoders('TW'))
    return tuple(sorted(encs,key=lambda x:(x.l,x.w,x.vmax,x.name)))


@lru_cache(None)
def bottoms(fam,h,d,top):
    if fam=='subtree':
        return [f for sites in (1,3) if (f:=roundforest(h,sites))]
    if fam=='rounds':
        f = roundforest(h)
        return [f] if f else []
    if fam=='PORS':
        return [f for a in range(10,21) for k in range(6,21) for f in pors(h,a,k)]
    out = []
    for a in range(4,21):
        for k in range(3,33):
            g = gate_needed(h,a,k)
            # Original byte-aligned fields. The additional gate, if used, tests
            # independent unused digest bits after those fields.
            if 8*(divup(k*a,8)+divup(h-top,8)+divup(top,8))+g>256:
                continue
            if g <= (18 if fam in ('C+gate','T+gate') else 0):
                out.append(fors(a,k,g))
    return out


def geometries(fam):
    mix = fam in ('rounds','subtree')
    for d in range(3,11):
        for h in range(32,73):
            lo,r=divmod(h,d)
            if not mix and r or lo<5 or lo+bool(r)>13:
                continue
            heights = [lo]*(d-r)+[lo+1]*r
            # The top may have either height; other permutations cost the same.
            for top in sorted(set(heights)):
                if h-top<=64:
                    yield d,h,top,heights


def blank():
    return {r:{m:None for m in MULT} for r in RULES}


def search(fam):
    ans = blank()
    # For a fixed tree choice prune only if all relevant cells already have a
    # strictly shorter signature. Bottoms sorted by length for this reason.
    capsize = 8192
    for d,h,top,heights in geometries(fam):
        def sites(f):
            return int(f.name[-1]) if fam=='subtree' else 0
        fs = sorted(((16*f.count-sites(f),HM+f.verify,PR+HM*f.trials+f.build+510*sites(f),f.name)
                     for f in bottoms(fam,h,d,top)),key=lambda t:t[0])
        if not fs:
            continue
        nodes=sum(1<<t for t in heights)
        for o in encoders(fam):
            # Mixed small fields, canonical unused bit patterns rejected.
            cb = (o.radix**d-1).bit_length() if o.radix else d*8*o.counter
            B = 17 + divup(128*(h+d*o.l) - d*o.carry + cb,8)
            if B+fs[0][0]>capsize:
                continue
            kg = (1<<top)*(o.leaf+1)-1
            tv = d*(o.vmax+bind(o.l)+o.gate_v)+h
            ts = nodes*(o.leaf+1)-d + d*o.draws-(o.vmean+bind(o.l)+top)
            if fam=='subtree':
                # All top leaves, both half-roots (no final join). Sign only
                # once per selected chain; retain the signature points in the walk.
                ts += o.vmean+bind(o.l)+top-1
                kg += 510
            if ts>4*BASE or tv>max(2792,820*capsize//1000):
                continue
            for b,v,s,name in fs:
                size = B+b
                if size>capsize:
                    break
                sc = ts+s
                if sc>4*BASE:
                    continue
                vc = tv+v
                a = vc<=2792
                b0 = vc*1000<=483*size
                c = vc*1000<=820*size
                exact = vc*5777<=2792*size
                tests = (a,b0,c,a and b0,a and exact,a and exact and kg<=292351)
                if not any(tests):
                    continue
                for rule,yes in zip(RULES,tests):
                    if not yes:
                        continue
                    for m in MULT:
                        old=ans[rule][m]
                        if sc<=m*BASE and (old is None or
                             (size,kg,sc,vc)<(old[0],old[3],old[1],old[2])):
                            ans[rule][m]=(size,sc,vc,kg,d,h,top,o.name,name,o.counter,o.carry,o.radix)
        if all(x for r in ans.values() for x in r.values()):
            capsize = max(x[0] for r in ans.values() for x in r.values())
    return ans


def summarize(fam,ans):
    for r in RULES:
        vals=[v[0] if v else None for v in ans[r].values()]
        print(f'{fam:10} {r:8} {vals}')


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family',choices=TYPES,nargs='+')
    for fam in parser.parse_args().family:
        ans=search(fam)
        (ROOT/(fam+'.json')).write_text(json.dumps(ans,indent=1)+'\n')
        summarize(fam,ans)
