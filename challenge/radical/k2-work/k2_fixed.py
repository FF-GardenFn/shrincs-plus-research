"""Exhaustive physical comparison on the accepted shapes: all 2^11 choices
of which owner bank is next replaced, for BOTH first replacements."""
from k2_catalog import *
def main():
    ref=Q(1506744997644522711747396022709925,U)
    orig=Case(4,2,5,OLD)
    cs=[orig._replace(k=k,ins=ins) for k in (5,-5) for ins in product(range(2),repeat=11)]
    rec={};todo=cs
    for low,high in ((8,24),(1,38),(0,67)):
        todo=[c for c in todo if c not in rec or rec[c][0]<ref]
        if not todo:break
        for i in range(0,len(todo),120):
            chunk=todo[i:i+120]
            ans=evaluate([(c,'phys',9,24,0,low,high) for c in chunk])
            for c,a in zip(chunk,ans):
                lo=integral(a,0,low)
                rec[c]=[max(lo,rec[c][0] if c in rec else 0),guard_upper(c),'fixed']
        print('cut',low,high,'cannot physically improve',sum(v[0]>=ref for v in rec.values()),'of',len(cs),flush=True)
    s=sorted(cs,key=lambda c:rec[c][0])
    print('first',[(c.k,c.ins,-bits(rec[c][0]),costs(c)[2]) for c in s[:8]],flush=True)
    print('worst gain cap',-bits(rec[s[0]][0]/ref),'upper for accepted cert',-bits(ref))
    for c in cs:
        if c.k==5 and all(v==1 for v in c.ins[:-1]):rec[c][1]=min(rec[c][1],ref) # terminal owner renaming
    save(rec,'k2-fixed')
    (TMP/'fixed.pkl').write_bytes(pickle.dumps(rec))
if __name__=='__main__':main()
