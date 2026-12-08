"""Additional certificates near the high-coverage frontier, including separate
cost-efficient points with useful absolute I. Methods identical to k2_bounds."""
from k2_catalog import *
def main():
    rec=pickle.loads((TMP/'front.pkl').read_bytes())
    detail=pickle.loads((TMP/'detailed.pkl').read_bytes())
    todo=set()
    for key in [(4,2),(3,3)]:
        for guards in ([2,3] if key==(4,2) else [3,5,7]):
            arr=[]
            for c,(p,x,_) in rec.items():
                if (c.d,c.m)!=key or sum(s[2] for s in c.shapes)<guards:continue
                I=-bits(p)
                if I<99.8:continue
                v,V,*_=costs(c);arr.append((I/v,I/V,I,c))
            for i in range(3):
                # Do not spend repeated full passes on terminal-state relabelings.
                seen=set()
                for a in sorted(arr,key=lambda a:(a[i],a[-1]),reverse=True):
                    c=a[-1];tag=c.k,c.shapes,c.ins[:-1] if c.ins and min(c.ins[:-1],default=c.m-1)<c.m-1 else ()
                    if tag in seen:continue
                    seen.add(tag);todo.add(c)
                    if len(seen)==(3 if key==(4,2) else 1):break
    for c in sorted(todo-detail.keys()):
        lo,hi=full(c,cap=10);v,V,B,S=costs(c)[:4]
        rec[c][:2]=[max(rec[c][0],lo),min(rec[c][1],hi)];detail[c]=rec[c]
        print('rate tip',c.d,c.m,c.k,len(c.shapes),v,V,B,-bits(hi),-bits(lo),flush=True)
    save(rec);save(detail,'k2-finalists')
    (TMP/'front.pkl').write_bytes(pickle.dumps(rec));(TMP/'detailed.pkl').write_bytes(pickle.dumps(detail))
if __name__=='__main__':main()
