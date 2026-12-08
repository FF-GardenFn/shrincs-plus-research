"""Reproduce the two public vectors with full RV images and independently compare every verifier query."""
import argparse,hashlib,json,struct,tempfile
from pathlib import Path
from build import build
from core import HERE,ROOT,make
from lab import core_vector,runner,run,sha
from reference import verify,fields
from wire import parent,pack,scatter,TRIT,LIMIT,PREFIX

def last(q):
    tag=int.from_bytes(q[:8],'little');kind=tag%256
    if kind==3:return bytes(32) if tag>>8&7==7 else b'\xff'*32
    if kind!=36:return bytes(32)
    if (tag>>24)&7!=7:return b'\xff'*32
    w,n,t=((55,21,670),(44,22,534),(67,20,784),(46,22,587))[(tag>>8)&15]
    digits=[max(0,min(w-1,t-j*(w-1))) for j in range(n)]
    val=lambda ds:sum(x*w**i for i,x in enumerate(ds))
    return struct.pack('<4Q',val(digits[:n//2]),val(digits[n//2:]),1,0)

def replay(write=False):
    files=HERE/'vectors'
    if write:files.mkdir(exist_ok=True)
    def keep(path,raw):
        if write:path.write_bytes(raw)
        else:assert path.read_bytes()==raw,path
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td:
        d=Path(td);im=d/'images';meta=build(im)
        if write:(HERE/'images').mkdir(exist_ok=True)
        for p in im.iterdir():keep(HERE/'images'/p.name,p.read_bytes())
        core=make(d/'expanded');ex=runner(d)
        def check(pk,msg,sig,oracle='sha256'):
            r,_,seq=run(ex,im,'verify',pk+msg+sig,2934,True,oracle)
            qs=[];ok=verify(pk,msg,sig,qs,None if oracle=='sha256' else last)
            assert r['exit']==(0 if ok else 1)
            assert seq==b''.join(len(q).to_bytes(4,'little')+q for q in qs)
            assert r['blocks']==sum(len(q)//64 for q in qs)<=2406 and r['cycles']<=586800
            return r
        vectors={};cases={}
        tag=lambda x:hashlib.sha256(b'JointTrit public synthetic vector #2: '+x).digest()
        def flip(b,pos=0):return b[:pos]+bytes([b[pos]^1])+b[pos+1:]
        for name,sk,msg in [('ascending',bytes(range(32)),bytes(range(31,-1,-1))),('tagged',tag(b'secret seed'),tag(b'message'))]:
            sig0,pk0,seq,core_stats=core_vector(ex,core,sk,msg)
            k,pk,_=run(ex,im,'keygen',sk,2934);s,sig,_=run(ex,im,'sign',sk+msg,2934)
            assert pk==pk0 and k==core_stats['keygen'] and sig==sig0 and len(sig)==2934 and s['exit']==0
            assert s['ordered_sha256']==core_stats['sign']['ordered_sha256']
            v=check(pk,msg,sig)
            assert v['exit']==0 and v['ordered_sha256']==sha(seq)
            keep(files/(name+'.sig'),sig)
            _,cs=fields(sig)
            vectors[name]=dict(synthetic_seed=sk.hex(),message=msg.hex(),public_key=pk.hex(),
                signature_bytes=len(sig),signature_sha256=sha(sig),search_start_counters=cs,keygen=k,sign=s,verify=v,
                expanded_core_sign_cycles=core_stats['sign']['cycles'],expanded_core_verify_cycles=core_stats['verify']['cycles'])
            for label,x,y,z in [('wrong_key',flip(pk),msg,sig),('wrong_message',pk,flip(msg),sig),
                                ('auth_node',pk,msg,flip(sig,16)),('wots_node',pk,msg,flip(sig,960))]:
                reject=check(x,y,z);assert reject['exit']==1;cases[name+'_'+label]=reject
        zero=bytes(16);msg=bytes(32);base=bytes(PREFIX)
        cases['sha_zero_wire']=check(zero,msg,bytes(2934));assert cases['sha_zero_wire']['exit']==1
        for name,sig in [('out_of_range_trits',scatter(base,TRIT)+(TRIT>>140).to_bytes(22,'little')),
                         ('out_of_range_rank',base+(LIMIT<<82).to_bytes(22,'little'))]:
            t=check(zero,msg,sig);assert t['exit']==1 and t['calls']==0;cases[name]=t
        for name,groups in [('all_last_zero',(0,0,0,0,0)),
                            ('all_last_high_sum_60',(1,50*9229,0,0,10*8001))]:
            sig=pack(parent(base,0,groups));assert sig is not None
            t=check(zero,msg,sig,'jt-last');assert t['exit']==0 and t['blocks']==2406;cases[name]=t
        source={p:sha((HERE/p).read_bytes()) for p in ('core.py','adapter.c','build.py','wire.py','reference.py','lab.py','last.cinc','replay.py')}
        r=dict(command='python3 -B jointtrit/replay.py',source_sha256=source,images=meta,
               interpreter_source_sha256=sha((d/'runner.c').read_bytes()),
               organizer_comparator='sources/PROMOTION-2935-271.json',official_score=None,vectors=vectors,cases=cases,
               scope='Local RV64IM run. Positive SHA-256 signatures were produced from public synthetic seeds. Independent direct wire verifier agrees on each ordered query. The two jt-last fixtures use a diagnostic oracle and are not SHA-256 signatures. No universal resource or security certificate.')
        keep(files/'receipt.json',(json.dumps(r,indent=2)+'\n').encode())
        return r
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--write-vectors',action='store_true')
    r=replay(ap.parse_args().write_vectors);print(json.dumps({'vectors':{k:[v['signature_bytes'],v['verify']['cycles'],v['verify']['blocks']] for k,v in r['vectors'].items()},'cases':len(r['cases']),'five_last':r['cases']['all_last_high_sum_60']['blocks'],'score':None}))
