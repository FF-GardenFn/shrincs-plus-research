"""Rebuild real programs, replay the two synthetic signatures, and compare every public query."""
import argparse, hashlib, json, tempfile
from pathlib import Path
from build_rv import build
from harness import compile_runner,run,ROOT,HERE,sha
from seedwire import *
from keygen_ref import keygen as independent_keygen
from reference import verify,W,L,SUM,oracle as real_oracle
def diag(name,q):
    if name=='sha256':return real_oracle(q)
    assert name in ['v3last','v3many',*('v3miss'+str(i) for i in range(5))]
    tag=q[0]
    if tag not in (3,36):return bytes(32)
    h=int.from_bytes(q[:8],'little'); site=0 if tag==3 else 1+((h>>8)&15); w=WINDOW[site]
    off=(h>>(8 if site==0 else 24))%w
    if name=='v3miss'+str(site) or off!=w-1 and not (name=='v3many' and off==1):return bytes([255])*32
    if site==0:return bytes(32)
    l=site-1;n=L[l];s=SUM[l];digits=[s//n+int(j<s%n) for j in range(n)]
    return b''.join(sum(v*W[l]**i for i,v in enumerate(h)).to_bytes(8,'little') for h in (digits[:n//2],digits[n//2:]))+bytes(16)
def replay(write=False):
    vp=HERE/'vectors';vp.mkdir(exist_ok=True)
    def keep(name,b):
        f=vp/name
        if write:f.write_bytes(b)
        else:assert f.read_bytes()==b,f
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td:
        d=Path(td);im=d/'im';core=d/'core';meta=build(im,core);ex,runner_hash=compile_runner(d)
        for f in im.iterdir():assert (HERE/'images'/f.name).read_bytes()==f.read_bytes()
        def agree(pk,msg,sig,name='sha256'):
            actual,_,seq=run(ex,d,im,'verify',pk+msg+sig,name,trace=True)
            stream=[];valid=verify(pk,msg,sig,lambda q:diag(name,q),stream)
            expected=b''.join(len(q).to_bytes(4,'little')+q for q in stream)
            assert expected==seq,'public hash transcript mismatch'
            assert actual['exit']==int(not valid) and actual['blocks']==sum(len(q)//64 for q in stream)<=2412
            assert actual['cycles']<=588200
            return actual
        vec={};cases={}
        for label in ('ascending','tagged'):
            if label=='ascending':sk=bytes(range(32));msg=sk[::-1]
            else:sk=hashlib.sha256(b'seedstream2941 synthetic seed 2').digest();msg=hashlib.sha256(b'seedstream2941 synthetic message 2').digest()
            key,pk,_=run(ex,d,im,'keygen',sk);sign,sig,_=run(ex,d,im,'sign',sk+msg)
            independent=independent_keygen(sk)
            assert independent==(pk,key['blocks'],key['ordered_sha256']), (label,independent[1:],key)
            parent,long,_=run(ex,d,core,'sign',sk+msg,sz=2944)
            assert key['exit']==sign['exit']==parent['exit']==0 and sig==pack(long)
            assert sign['ordered_sha256']==parent['ordered_sha256'] and sign['blocks']==parent['blocks']
            vr=agree(pk,msg,sig); cr,_,_=run(ex,d,core,'verify',pk+msg+long,sz=2944)
            assert vr['exit']==cr['exit']==0 and cr['blocks']<=2352
            _,_,cs=full_parts(long)
            assert vr['blocks']==cr['blocks']+sum(c%w for c,w in zip(cs,WINDOW,strict=True))
            assert sign['blocks']==3440204+sum(c+1 for c in cs) and key['blocks']==387455
            keep(label+'.sig',sig)
            vec[label]=dict(independent_keygen_transcript_agrees=True,conditional_sign_det_reconstructed=sign['blocks']-sum(c+1 for c in cs),synthetic_seed=sk.hex(),message=msg.hex(),public_key=pk.hex(),signature_sha256=sha(sig),core_signature_sha256=sha(long),recovered_counters=cs,keygen=key,sign=sign,verify=vr,expanded_core_verify=cr)
            def flip(x,i):return x[:i]+bytes([x[i]^1])+x[i+1:]
            for case,pp,mm,ss in [('pk',flip(pk,0),msg,sig),('msg',pk,flip(msg,0),sig),('node',pk,msg,flip(sig,960)),('randomizer',pk,msg,flip(sig,0)),('nodeflag',pk,msg,flip(sig,2912)),('counter',pk,msg,flip(sig,2935))]:
                rr=agree(pp,mm,ss);assert rr['exit']==1;cases[label+'_'+case]=rr
        p=bytes(PREFIX);flags=(0,0,0);zpk=bytes(16);zm=bytes(32)
        for name in ['v3last','v3many',*('v3miss'+str(j) for j in range(5))]:
            r=agree(zpk,zm,bytes(S),name);assert r['exit']==int(name.startswith('v3miss'));cases[name]=r
        assert cases['v3last']['blocks']==2412 and cases['v3many']['blocks']==2357
        for name,a,b in [('first_unused_a',A_LIMIT,0),('first_unused_b',0,B_LIMIT),('max_spare_a',2**47-1,0),('max_spare_b',0,2**45-1),('last_layer_overflow',0,RAD[1]*RAD[3]*rank((0,0,0,60)))]:
            ss=p+join((*flags,a,b),SHORT_WIDTH).to_bytes(29,'little')
            r=agree(zpk,zm,ss);assert r['exit']==1 and r['calls']==0;cases[name]=r
        for name,h,f in [('zero',(0,0,0,0),12),('lastfits',(15,15,15,15),FG*13-1),('overflow',(16,15,15,15),0),('fts_end',(0,0,0,0),FG*13)]:
            cs=(f,*(13*n*z+12 for n,z in zip(h,RAD,strict=True)))
            long=full(p,((1<<41)-1,(1<<44)-1,(1<<55)-1),cs)
            r,sig,_=run(ex,d,im,'pack',long)
            assert r['calls']==0 and r['exit']==int(sum(h)>60 or f>=FG*13)
            if r['exit']==0:assert sig==pack(long)
            cases['sign_'+name]=r
    receipt=dict(parent=meta['parent'],source_sha256=meta['source_sha256'],images=meta,runner_sha256=runner_hash,
        local_sources={f:sha((HERE/f).read_bytes()) for f in ('build_rv.py','seedwire.py','entropy.py','keygen_ref.py','reference.py','harness.py','main.cinc','oracle.cinc','replay.py')},
        command='python3 -B seedstream/replay.py',oracle='SHA-256, deterministic diagnostics labeled separately',vectors=vec,boundary_cases=cases,official_score=None,
        scope='Exact ordered verifier query stream and output agree with independent public verification on every listed case. No all-oracle cycle proof or official checker receipt.')
    keep('receipt.json',(json.dumps(receipt,indent=2)+'\n').encode())
    return receipt
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write-vectors',action='store_true');r=replay(p.parse_args().write_vectors)
    print(json.dumps(dict(vectors={n:(v['verify']['blocks'],v['verify']['cycles']) for n,v in r['vectors'].items()},negative_and_boundary=len(r['boundary_cases']),forced_last=r['boundary_cases']['v3last']['blocks'],score=None)))
