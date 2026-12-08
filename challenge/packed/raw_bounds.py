"""Check induction variables and count all paths in both adapters, reading raw words only."""
from pathlib import Path
import struct,hashlib,json,argparse
ROOT=Path(__file__).resolve().parents[1]
REG=lambda w:(w>>7&31,w>>15&31,w>>20&31)
def sext(x,n):return (x^(1<<(n-1)))-(1<<(n-1))
def dec(w):
    op=w&127;d,a,b=REG(w);f=w>>12&7;imm=sext(w>>20,12)
    if op==0x63:
        off=sext((w>>31)<<12|(w>>7&1)<<11|(w>>25&63)<<5|(w>>8&15)<<1,13)
        assert f in (0,1,6,7) and off%4==0;return ('branch',None,a,b,f,off//4)
    if op==0x6f:
        off=sext((w>>31)<<20|(w&0xff000)|(w>>20&1)<<11|(w>>21&1023)<<1,21)
        assert d==0 and off%4==0;return ('jump',None,None,None,None,off//4)
    if op==0x73:assert w==0x73;return ('ecall',None,None,None,None,0)
    if op==0x37:return ('upper',d,None,None,None,w&0xfffff000)
    if op==0x13:
        assert f in (0,1,3,5,6,7) and (f not in (1,5) or w>>26==0)
        return (('addi' if f==0 else 'regimm'),d,a,None,f,imm)
    if op==0x33:
        assert (w>>25,f) in ((0,0),(32,0),(0,1),(0,5),(0,6),(0,7))
        return ('regreg',d,a,b,f,0)
    if op==0x03:assert f in (3,4,6);return ('load',d,a,None,f,imm)
    if op==0x23:assert f in (0,1,2,3);return ('store',None,a,b,f,0)
    raise ValueError(hex(w))
def analyze(mode,base,im):
    raw=(im/(mode+'.code')).read_bytes();words=struct.unpack('<%dI'%(len(raw)//4),raw)
    ds={i:dec(words[i]) for i in range(base,len(words))};edges=[];loops=[];hashes={};outside=[]
    def const(end,r):
        d=ds[end]
        if d[0]=='upper' and d[1]==r:return d[5]
        assert d[0]=='addi' and d[1]==r,(end,r,d)
        if d[2]==0:return d[5]
        assert d[2]==r and ds[end-1][0:2]==('upper',r)
        return ds[end-1][5]+d[5]
    for pc,d in ds.items():
        kind,_,a,b,f,off=d
        if kind in ('branch','jump'):
            target=pc+off
            if target<base:
                assert mode=='verify' and target==197 and kind=='jump';outside.append([pc,target]);continue
            assert target in ds;edges.append((pc,target))
            if target<=pc:
                assert kind=='branch'
                if f==1 and b==0:
                    assert ds[pc-1][:3]==('addi',a,a) and ds[pc-1][5]==-1
                    writes=[i for i in range(target,pc) if ds[i][1]==a];assert writes==[pc-1]
                    start=const(target-1,a);assert 0<start<1<<20
                    trips=start;delta=-1;end=0
                else:
                    assert f==6 and a!=b
                    assert ds[pc-2][:3]==('addi',a,a) and ds[pc-2][5]==1
                    writes=[i for i in range(target,pc) if ds[i][1]==a];assert writes==[pc-2]
                    start=const(target-1,a);end=const(pc-1,b);assert 0<=start<end<1<<20
                    trips=end-start;delta=1
                loops.append({'lo':target,'hi':pc,'register':a,'start':start,'stop':end,'step':delta,'max':trips})
        if kind=='ecall':
            if ds[pc-1][:3]==('addi',5,0) and ds[pc-1][5]==0:
                assert ds[pc-2][:3]==('addi',12,26) and ds[pc-2][5]==0
                sz=const(pc-3,11);assert sz in (64,192) and ds[pc-4][:3]==('addi',10,25)
                hashes[pc]=sz//64
            else:assert const(pc-2,5)==1 and const(pc-1,10) in (0,1)
        if kind not in ('jump','ecall') or pc in hashes:
            assert pc+1 in ds;edges.append((pc,pc+1))
    for x in loops:
        lo,hi=x['lo'],x['hi']
        for fr,to in edges:
            if not lo<=fr<=hi and lo<=to<=hi:
                assert to==lo and fr==lo-1,(x,fr,to)
        assert not any(lo<y['lo']<=hi<y['hi'] for y in loops)
    assert len(outside)==int(mode=='verify')
    # Each instruction in each loop executes at most its trip count per entry;
    # forward alternatives are both charged. All other instructions cost 1.
    nonhash=blocks=calls=0
    for pc in ds:
        visits=1
        for x in loops:
            if x['lo']<=pc<=x['hi']:visits*=x['max']
        if pc in hashes:calls+=visits;blocks+=visits*hashes[pc]
        else:nonhash+=visits
    return dict(image_sha256=hashlib.sha256(raw).hexdigest(),region=[base,len(words)],loops=loops,
                hash_sites=hashes,base_handoff=outside,extra_calls=calls,extra_compressions=blocks,
                non_hash_cycles=nonhash,cycles=nonhash+130*blocks)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--receipt',type=Path);a=ap.parse_args()
    im=ROOT/'packed/images';st={m:analyze(m,n,im) for m,n in [('sign',623),('verify',402)]}
    v=st['verify'];assert (v['extra_compressions'],v['cycles'])==(219,121173)
    assert st['sign']['cycles']==55291 and st['sign']['extra_calls']==0
    # Both original and packed verifiers pay for their first jump (same cost).
    cc=508712+v['cycles'];bc=3202+v['extra_compressions']
    st.update(official_checker=False,base_verification_cycles=508712,base_max_compressions=3202,
              combined_verify_cycle_bound=cc,combined_verify_compressions=bc,cycle_margin=848200-cc,
              compression_margin=4241*4121//5024-bc)
    assert cc<=848200 and 5024*bc<=4121*4241
    if a.receipt:a.receipt.parent.mkdir(parents=True,exist_ok=True);a.receipt.write_text(json.dumps(st,indent=2)+'\n')
    print(json.dumps({k:v for k,v in st.items() if k not in ('sign','verify')},indent=2))
if __name__=='__main__':main()
