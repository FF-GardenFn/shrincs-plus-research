"""Compare literal RV images, math reference, valid SHA-256 vectors and synthetic boundaries."""
import argparse,hashlib,importlib.util,json,os,shlex,shutil,subprocess,tempfile
from pathlib import Path
import reference as r
from wire import RADICES,LOW,CAP,SIZE,BASE,AT,base_fields,base_wire,pack,expand
from images import ROOT,HERE,generate,sha
def build_runner():
    # Reuse the committed interpreter without importing its unrelated candidate.
    ex=ROOT/'.cache/rank42-runner'
    if shutil.which('pkg-config') and subprocess.run(['pkg-config','--exists','libcrypto']).returncode==0:
        flags=shlex.split(subprocess.check_output(['pkg-config','--cflags','--libs','libcrypto'],text=True))
    elif Path('/opt/homebrew/opt/openssl@3').is_dir():
        flags=['-I/opt/homebrew/opt/openssl@3/include','-L/opt/homebrew/opt/openssl@3/lib','-lcrypto']
    else:flags=['-lcrypto']
    subprocess.run([os.getenv('CC','cc'),'-O2','-Wall','-Wextra',str(ROOT/'rv/runner.c'),*flags,'-o',str(ex)],check=True)
    return ex
def run(ex,d,im,mode,tag,inp,oracle='sha256'):
    i,o=d/'input',d/'output';i.write_bytes(inp)
    v=json.loads(subprocess.check_output([str(ex),mode,str(im/(mode+'.code')),str(im/(mode+'.data')),str(i),str(o),oracle,tag],text=True))
    assert v['cycles']==v['instructions_including_ecalls']-v['calls']+3*(v['mul_instructions']+v['divrem_instructions'])+130*v['compressions']
    return v,o.read_bytes()
def flip(x,i,m):return x[:i]+bytes([x[i]^m])+x[i+1:]
def check(write,full):
    old=ROOT/'.cache/wct42-base';new=HERE/'images';reb=ROOT/'.cache/rank42-rebuild';generate(reb,old)
    assert all((new/f.name).read_bytes()==f.read_bytes() for f in reb.iterdir());exe=build_runner();vectors={};extra={};vp=HERE/'vectors';vp.mkdir(exist_ok=True)
    def persist(f,b):
        if write:f.write_bytes(b)
        else:assert f.read_bytes()==b,f
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as tmp:
        d=Path(tmp);same=('calls','compressions','ordered_query_sha256')
        def eq(t,u,fields):
            for k in fields:assert t[k]==u[k],(k,t[k],u[k])
        def mathtrace(h,t):
            assert (h.calls,h.blocks,h.trace.hexdigest())==(t['calls'],t['compressions'],t['ordered_query_sha256'])
        def verify(pk,msg,x,want,oracle='sha256'):
            v,_=run(exe,d,new,'verify','rank3452',pk+msg+x,oracle);y=expand(x)
            h=r.Oracle(None if oracle=='sha256' else lambda q:bytes([255 if oracle=='ones' else 0])*32)
            assert r.verify(h,pk,msg,x)==want and (v['exit']==0)==want;mathtrace(h,v)
            if y is None:assert v['calls']==0 and not v['handoff_ram_sha256'] and v['cycles']<=240
            else:
                assert pack(y)==x;u,_=run(exe,d,old,'verify','wct3453',pk+msg+y,oracle)
                eq(v,u,same+('exit','handoff_ram_sha256','handoff_regs_sha256'));assert v['handoff_ram_sha256'] and 0<v['cycles']-u['cycles']<=240
            assert v['cycles']<=511000 and v['compressions']<=2830
            return v
        for tag,sk,m in [('ascending',bytes(range(32)),bytes(range(32,64))),('tagged',hashlib.sha256(b'WCT5-H42 public synthetic key').digest(),hashlib.sha256(b'WCT5-H42 public synthetic message').digest())]:
            k0,pk=run(exe,d,old,'keygen','wct3453',sk);k,pk2=run(exe,d,new,'keygen','rank3452',sk);eq(k0,k,same+('cycles','exit'));assert pk==pk2 and k['exit']==0
            b,y=run(exe,d,old,'sign','wct3453',sk+m);t,x=run(exe,d,new,'sign','rank3452',sk+m)
            assert b['exit']==t['exit']==0 and pack(y)==x and expand(x)==y and len(x)==SIZE;eq(t,b,same)
            assert 0<t['cycles']-b['cycles']<=170
            if full:
                h=r.Oracle();assert r.keygen(h,sk)==pk;mathtrace(h,k)
                h=r.Oracle();assert r.base_sign(h,sk,m)==y;mathtrace(h,b)
            tr={'valid':verify(pk,m,x,True),'bad_key':verify(flip(pk,0,1),m,x,False),'bad_message':verify(pk,flip(m,4,16),x,False)}
            assert tr['valid']['compressions']==2830,tr['valid']
            for i,mask in [(0,1),(16,128),(3408,4),(3434,1),(3435,8),(3437,1),(3451,128)]:
                tr[f'changed_{i}_{mask}']=verify(pk,m,flip(x,i,mask),False)
            for oracle in ('ones','zero'):tr[oracle]=verify(pk,m,x,False,oracle)
            for bad in (x[:-1],x+b'z'):assert not r.verify(r.Oracle(),pk,m,bad)
            persist(vp/(tag+'.sig'),x);persist(vp/(tag+'.wct5.sig'),y)
            vectors[tag]={'synthetic_secret':sk.hex(),'public_key':pk.hex(),'message':m.hex(),'compact_sha256':sha(x),'original_sha256':sha(y),'counters':base_fields(y),'keygen':k,'sign':t,'original_sign':b,'verify':tr}
        pre=bytes((i*131+67)%256 for i in range(AT+1))
        for name,cs in [('max',tuple(v*LOW-1 for v in RADICES)),('min',(0,)*6),('mixed',tuple(((j*17)%v)*LOW+1234*j for j,v in enumerate(RADICES)))]+[(f'overflow_{j}',tuple((n*LOW if j==i else 77)for i,n in enumerate(RADICES)))for j in range(6)]:
            y=base_wire(pre,cs);v,x=run(exe,d,new,'sign','pack42-test',y);enc=pack(y)
            assert (v['exit']==0)==(enc is not None) and v['calls']==0 and v['cycles']<=170
            if enc is not None:
                assert x==enc and expand(x)==y;extra['decode_'+name]=verify(pk,m,x,False)
            extra['pack_'+name]=v
        for rank in (CAP,CAP+1,(1<<20)-1):
            x=pre[:AT]+((rank<<4)|15).to_bytes(3,'little')+bytes(15);assert expand(x) is None
            extra['invalid_rank_'+str(rank)]=verify(pk,m,x,False)
    res={'official_checker':False,'fixtures':'two public SHA-256 vectors; constant-oracle and synthetic adapter-entry tests marked separately','normal_vectors':vectors,'synthetic_boundaries':extra}
    persist(vp/'receipt.json',(json.dumps(res,indent=2)+'\n').encode())
    if full:
        v={'official_checker':False,'source_sha256':sha((HERE/'reference.py').read_bytes()),'wire_sha256':sha((HERE/'wire.py').read_bytes()),'full_keygen_sign_verify_checked':list(vectors),'ordered_hash_transcripts_match':True}
        persist(vp/'reference.json',(json.dumps(v,indent=2)+'\n').encode())
    print(json.dumps({n:[v['compact_sha256'],v['verify']['valid']['cycles'],v['sign']['calls'],v['verify']['valid']['compressions']]for n,v in vectors.items()}))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--reference-sign',action='store_true');a=p.parse_args();check(a.write,a.reference_sign)
