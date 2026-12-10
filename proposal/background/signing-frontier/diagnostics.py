"""Byte-improvement counterfactuals; do not infer binding from utilization."""
from itertools import combinations
from check import FLOORS, MULTS
from solve import find

CODES={'average':'A','maximum':'X','verify':'V','mean':'M','p99':'P','kg':'K'}


def sensitivities(rows):
    out={}; controls=[]
    for reg in ('V0','V1','V2'):
        for m in MULTS:
            for reserve in FLOORS:
                key=(reg,m,reserve)
                current=rows[key]['bytes']
                atoms=(('average','maximum') if reg=='V0' else ('verify',))+('mean','p99','kg')
                # Report all inclusion-minimal sets of cost caps whose removal
                # admits a strictly shorter signature in the mixed family.
                unlocked=[]
                for n in range(1,len(atoms)+1):
                    for group in combinations(atoms,n):
                        sg=set(group)
                        if any(t<=sg for t in unlocked): continue
                        r=find(reg,m,reserve,current-1,group)
                        if r:
                            assert r['bytes']<current
                            unlocked.append(sg)
                            controls.append((key,group,r))
                assert unlocked
                names=['+'.join(CODES[a] for a in atoms if a in t) for t in unlocked]
                out[key]=', '.join(names)
                print(reg,m,reserve,out[key],flush=True)
    return out,controls


def merge(mixed,extra):
    bykey={}
    for key,group,r in mixed:
        bykey.setdefault(key,{})[group]=r
    for (key,group),r in extra.items():
        if group not in bykey[key] or bykey[key][group]['bytes']>r['bytes']:
            bykey[key][group]=r
    codes={}; proof=[]
    for key,groups in bykey.items():
        terms=[]
        for group,r in groups.items():
            if any(set(other)<set(group) for other in groups): continue
            code='+'.join(('B' if key[0]=='V1' else 'W') if a=='verify' else CODES[a] for a in group)
            terms.append(code)
            proof.append((key,group,r))
        codes[key]=', '.join(sorted(terms))
    return codes,proof


if __name__=='__main__':
    from solve import primary
    sensitivities(primary())
