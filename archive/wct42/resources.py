"""Disassemble every adapter control-flow edge; bound all branches, including rejections."""
import argparse,json,struct,tarfile
from functools import lru_cache
from pathlib import Path
from images import HERE,AR,sha,originals
from wire import SIZE
def sx(x,k):return x-(1<<k) if x>>(k-1) else x
def cfg(mode,orig):
    data=(HERE/'images'/(mode+'.code')).read_bytes();ws=struct.unpack('<%dI'%(len(data)//4),data);old=orig[mode];hole=208 if mode=='sign' else 0
    assert all(ws[i]==w for i,w in enumerate(old) if i!=hole);seen=set();mem=[];stores=[];costs={}
    @lru_cache(None)
    def solve(pc):
        if mode=='verify' and pc==1:return {'handoff':(0,0)}
        assert pc==hole or len(old)<=pc<len(ws),pc
        w=ws[pc];op=w&127;f=w>>12&7;rd=w>>7&31;cost=1;seen.add(pc)
        if op==0x73:
            assert w==0x73
            if ws[pc-2:pc]==(0x100293,0x100513):out='reject'
            else:assert mode=='sign' and ws[pc-1]&127==0x23;out='success'
            return {out:(1,1)}
        if op==0x6f:
            assert rd==0;off=sx((w>>31)<<20|(w&0xff000)|((w>>20)&1)<<11|((w>>21)&1023)<<1,21);assert off%4==0
            nxt=[pc+off//4]
        elif op==0x63:
            assert f in (6,7);off=sx(((w>>31)<<12)|(((w>>7)&1)<<11)|(((w>>25)&63)<<5)|(((w>>8)&15)<<1),13)
            assert off>0 and not off%4;nxt=[pc+1,pc+off//4]
        else:
            assert op in (0x37,0x13,0x33,3,0x23)
            if op==0x33 and w>>25==1:assert f in (0,5,7);cost=4
            if op in (3,0x23):
                assert ((w>>15)&31)==31 and f==(4 if op==3 else 0)
                off=sx(w>>20 if op==3 else (w>>25)<<5|((w>>7)&31),12)
                (mem if op==3 else stores).append(4096+off-80)
            nxt=[pc+1]
        ret={}
        for to in nxt:
            for name,(a,b) in solve(to).items():
                lo,hi=ret.get(name,(10**9,0));ret[name]=(min(lo,cost+a),max(hi,cost+b))
        return ret
    costs=solve(hole);assert seen=={hole,*range(len(old),len(ws))}
    assert (min(stores),max(stores))==((3434,3451)if mode=='sign' else (3434,3452))
    return {'minimum_and_maximum_cycles_including_entry_word':costs,'ordinary_and_halt_raw_words_audited':len(seen),'reads_offset_range':[min(mem),max(mem)],'writes_offset_range':[min(stores),max(stores)],'hash_ecalls':0,'image_sha256':sha(data)}
def build():
    old=originals();tags={}
    with tarfile.open(AR) as t:
        for n,fs in [('Machine/VerifyProof',['hstHM0 : Steps verifyImage s₀ 27 27 _','cost.cycles ≤ 510000','(verifyIdeal (msg, pk, sig)) 122100']),('Machine/SignProof',['1 + kBwc + 21','c.cycles ≤ 46000000000','c.cycles ≤ 35000000000']),('Machine/Helpers',['k ≤ 52500 ∧']),('Params',['KEYGEN_BLOCKS      : Nat := 367871','VERIFY_MAX_BLOCKS  : Nat := 2830']),('Scheme',['theorem compBlocks_verifyIdeal_le','compBlocks h (verifyWctLoop posBv.toNat coords p.nodes rem roots) = 46 * rem','theorem compBlocks_verifyTreeM'])]:
            s=next(t.extractfile(m).read().decode()for m in t.getmembers()if m.name.endswith('/Wct5/'+n+'.lean'));tags[n]={'sha256':sha(s.encode()),'line_numbers':{k:s[:s.index(k)].count('\n')+1 for k in fs}}
    paths={n:cfg(n,old)for n in ['sign','verify']}
    extra=paths['verify']['minimum_and_maximum_cycles_including_entry_word']['handoff'][1]-1
    sex=max(v[1]for v in paths['sign']['minimum_and_maximum_cycles_including_entry_word'].values())-1
    c=27+130+510000+1+extra;sc=1+52500+21+130+46_000_000_000+1+sex
    assert c<=SIZE*200 and 2830*5024<=4121*SIZE and sc<2**36
    a=json.loads((HERE/'images/manifest.json').read_text())['algorithm_bytes']
    return {'official_checker':False,'source':tags,'claim':{'S':SIZE,'A':a,'C':c},'arithmetic_score':(SIZE<<26)+a,'adapter_cfg':paths,'verification':{'source_certified_blocks':2830,'allowed_blocks':SIZE*4121//5024,'exact_block_derivation':1+5*46+2+5*(1+504+6)+42,'old_prefix_ordinary':27,'message_hash_cycles':130,'old_after_message_hash_bound':510000,'final_halt_cycles':1,'adapter_extra_at_most':extra,'derived_cycle_max':c,'allowed_cycles':SIZE*200},'sign':{'derived_cycle_max':sc,'adapter_extra_at_most':sex,'strict_limit':2**36},'keygen':{'identical_image':True,'compressions':367871},'scope':'Acyclic adapter bounds ignore branch correlations, so are conservative. Original oracle and cycle bounds transfer conditional on the full machine handoff; no new algorithmic hash calls. The two test runs are not used for these ceilings.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);a=p.parse_args();r=build()
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'claim':r['claim'],'score_arithmetic':r['arithmetic_score'],'paths':r['adapter_cfg']}))
