"""Full finite-family ledger: CSV contains dyadic physical probability endpoints,
costs, gate copies, codebook IDs and owner schedules. No Monte Carlo.
Run grid, opt and mixed first to include their adaptive paths."""
from k2_bounds import *
from collections import defaultdict
import csv,gzip,json
from math import floor
from line_model import OLD
def enc(x,up):
    p=x*U
    return ceil(p.numerator,p.denominator) if up else p.numerator//p.denominator
def uncap(c):  # cap-defined base grid only (also valid for nonuniform schedules)
    return valid(c)
def allcases():
    base=set(c for c in cases() if valid(c))
    extra=set(extras())
    opt=pickle.loads((TMP/'opt.pkl').read_bytes())
    mix=pickle.loads((TMP/'mixed.pkl').read_bytes())
    other=set(c for arr in opt.values() for c,v in arr)
    other.update(c for c,v in mix)
    # Full adaptive search records when available.
    for source in ['opt-all.pkl','mixed-all.pkl']:
        if (TMP/source).is_file():other.update(pickle.loads((TMP/source).read_bytes()))
    # Affine replacement schedules on promising starting shapes at every degree.
    grid=pickle.loads((TMP/'grid.pkl').read_bytes());changed=set()
    for arr in grid.values():
        for _,c in arr[:10]:
            if c.m==1:continue
            n=len(c.shapes)
            for gap in (2,3,4,5):
                for ph in range(gap):
                    ins=tuple(c.m-2 if (i+ph)%gap==0 else c.m-1 for i in range(n-1))
                    cc=c._replace(ins=ins)
                    if valid(cc):changed.add(cc)
    return base,extra,changed,other
def unique_study():
    base,extra,changed,opt=allcases()
    allc=sorted(base|extra|changed|opt)
    print('sources base, extra high-width, scheduled, optimized, unique',len(base),len(extra),len(changed),len(opt),len(allc),flush=True)
    rec={};groups=defaultdict(list)
    for c in allc:
        v,V,B,S,g,k,D=costs(c)
        lo,hi=shadow(c),guard_upper(c)
        if c in base:src='grid'
        elif c in extra:src='wide'
        elif c in changed:src='schedule'
        else:src='adaptive'
        rec[c]=[lo,hi,src];groups[c.d,c.m].append(c)
    print('before route DP',sum(rec[c][0]*costs(c)[4]<=ALLOW for c in allc),flush=True)
    # Witness rows only: exact physical lower even on designs rejected early.
    for key,arr in groups.items():
        todo=[c for c in arr if rec[c][0]*costs(c)[4]<=ALLOW]
        for j in range(0,len(todo),1200):
            chunk=todo[j:j+1200]
            ans=evaluate([(c,'phys',kk(c),18,0,15,15) for c in chunk])
            for c,a in zip(chunk,ans):
                rec[c][0]=max(rec[c][0],integral(a,0,15))
        todo=[c for c in todo if rec[c][0]*costs(c)[4]<=ALLOW]
        for j in range(0,len(todo),800):
            chunk=todo[j:j+800]
            ans=evaluate([(c,'phys',kk(c,8),20,0,11,21) for c in chunk])
            for c,a in zip(chunk,ans):rec[c][0]=max(rec[c][0],integral(a,0,11))
        dead=sum(rec[c][0]*costs(c)[4]>ALLOW for c in arr)
        print('family',key,'cases',len(arr),'physically eliminated',dead,'open',len(arr)-dead,flush=True)
    (TMP/'catalog.pkl').write_bytes(pickle.dumps(rec))
    save(rec)
    return rec
def save(rec,stem='k2-catalog'):
    alphabet={sh:i for i,sh in enumerate(sorted({sh for c in rec for sh in c.shapes}))}
    (W/(stem+'-shapes.json')).write_text(json.dumps(list(alphabet),separators=(',',':'))+'\n')
    with gzip.open(W/(stem+'.csv.gz'),'wt') as f:
        out=csv.writer(f)
        out.writerow(('source','init_digit_bits','banks','root_bits','shapes','insertion_rank','values','forest_verify','build','fixed','wire_bytes','score_bytes','gate_copies','P_lo_over_2^224','P_hi_over_2^224'))
        for c,(lo,hi,src) in sorted(rec.items()):
            v,V,B,S,g,k,D=costs(c);scorebytes=max(S,ceil((V+1804)*5024,4121))
            out.writerow([src,c.d,c.m,c.k,' '.join(str(alphabet[sh]) for sh in c.shapes),''.join(map(str,c.ins)) or 'cycle',v,V,B,B+2750055,S,scorebytes,k,enc(lo,0),enc(hi,1)])
if __name__=='__main__':unique_study()
