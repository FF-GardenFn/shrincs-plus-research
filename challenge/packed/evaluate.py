"""Replay base and packed raw RV64IM images against the independent public codec."""
import argparse,hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path
from codec import *
import base_images
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'rv'))
from check import build_runner
def sha(b):return hashlib.sha256(b).hexdigest()
def execute(ex,d,im,layout,name,inp,oracle='sha256'):
    ip,op=d/'input',d/'output';ip.write_bytes(inp)
    args=[str(ex),name,str(im/(name+'.code')),str(im/(name+'.data')),str(ip),str(op),oracle,layout]
    t=json.loads(subprocess.check_output(args,text=True))
    assert t['cycles']==t['instructions_including_ecalls']-t['calls']+3*t['mul_instructions']+130*t['compressions']
    return t,op.read_bytes()
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--base-only',action='store_true');ap.add_argument('--write',action='store_true')
    a=ap.parse_args();bd=ROOT/'.cache/w2-base';bi=base_images.emit(bd);ex=build_runner()
    dest=ROOT/'packed/vectors';dest.mkdir(exist_ok=True);im=ROOT/'packed/images';res={}
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as tmp:
        d=Path(tmp)
        for name,sk,m in [('ascending',bytes(range(32)),bytes(range(32,64))),('tagged',bytes.fromhex(sha(b'public packed seed v1')),bytes.fromhex(sha(b'public packed message v1')))]:
            tr={};tr['base_keygen'],pk=execute(ex,d,bd,'w2base','keygen',sk)
            tr['base_sign'],sig=execute(ex,d,bd,'w2base','sign',sk+m)
            tr['base_verify'],_=execute(ex,d,bd,'w2base','verify',pk+m+sig)
            assert all(t['exit']==0 for t in tr.values()),tr
            h=Oracle();assert base_verify(h,pk,m,sig) and (h.calls,h.blocks)==(tr['base_verify']['calls'],tr['base_verify']['compressions'])
            z=encode(sig);h=Oracle();assert expand(h,m,z)==sig
            cdec={'calls':h.calls,'compressions':h.blocks};h=Oracle();assert verify(h,pk,m,z)
            hh=(h.calls,h.blocks);r,p,ws,_=parts(sig)
            if not a.base_only:
                tr['keygen'],k=execute(ex,d,im,'packed4241','keygen',sk)
                tr['sign'],s=execute(ex,d,im,'packed4241','sign',sk+m)
                assert k==pk and s==z and tr['sign']['exit']==0 and tr['sign']['calls']==tr['base_sign']['calls'] and tr['sign']['compressions']==tr['base_sign']['compressions']
                def case(n,k,m,z,ok,fn=None,oracle='sha256'):
                    h=Oracle(fn);assert verify(h,k,m,z)==ok,(name,n)
                    t,_=execute(ex,d,im,'packed4241','verify',k+m+z,oracle)
                    assert (t['exit']==0)==ok and (t['calls'],t['compressions'])==(h.calls,h.blocks),(n,t,h.calls,h.blocks)
                    assert t['ordered_query_sha256']==h.trace.hexdigest()
                    if ok:
                        old=expand(Oracle(fn),m,z)
                        b,_=execute(ex,d,bd,'w2base','verify',k+m+old,oracle)
                        assert b['exit']==0 and all(b[k]==t[k] and b[k] for k in ('handoff_ram_sha256','handoff_regs_sha256'))
                    assert t['cycles']<=848200 and 5024*t['compressions']<=4121*S
                    tr[n]=t
                def flip(b,i):return b[:i]+bytes([b[i]^1])+b[i+1:]
                case('valid',pk,m,z,True);case('changed_pk',flip(pk,9),m,z,False)
                case('changed_message',pk,flip(m,16),z,False)
                for off in (0,19,32,33,1953,4240):case('changed_byte_'+str(off),pk,m,flip(z,off),False)
                case('zero_oracle',pk,m,z,False,lambda _:bytes(32),'zero')
                case('ones_oracle',pk,m,z,False,lambda _:bytes([255])*32,'ones')
                if name=='ascending':
                    for synth,loP,loW in [('last',31,63),('multiple',1,2)]:
                        def fn(q,many=synth=='multiple'):
                            if q[0]==2 and (q[8]&31)!=31 and not(many and (q[8]&31)==1):return bytes([255])*32
                            if q[0]==7 and ((q[32]&63)==63 or many and (q[32]&63)==2):
                                return le(sum(33<<(6*i) for i in range(10)),8)*2+bytes(16)
                            return bytes(32)
                        # Last representable high buckets deliberately lie beyond honest signing cutoffs.
                        y=assemble((1<<134)-1,((1<<21)-1)*32+loP,[((1<<17)-1)*64+loW]+[(1<<23)-1]*4,bytes(range(256))*16+bytes(range(112)))
                        zz=encode(y)
                        assert expand(Oracle(fn),m,zz)==y and encode(expand(Oracle(fn),m,zz))==zz
                        case(synth+'_oracle',bytes(16),m,zz,True,fn,synth)
                    assert tr['last_oracle']['compressions']==3421 and tr['last_oracle']['calls']==3392
                assert not verify(Oracle(),pk,m,z[:-1]) and not verify(Oracle(),pk,m,z+b'x')
            entry={'key':sk.hex(),'message':m.hex(),'public_key':pk.hex(),'pow':p,'wots':ws,'packed_sha256':sha(z),'base_sha256':sha(sig),'decode':cdec,'packed_calls_blocks':hh,'traces':tr}
            res[name]=entry
            for fname,b in ((name+'.sig',z),(name+'.w2.sig',sig)):
                f=dest/fname
                if a.write:f.write_bytes(b)
                else:assert f.read_bytes()==b
    ret={'official_checker':False,'oracle':'SHA-256 on each full framed query','upstream_images':bi,'vectors':res}
    if a.write:(dest/('base.json' if a.base_only else 'receipt.json')).write_text(json.dumps(ret,indent=2)+'\n')
    print(json.dumps({n:{'pk':v['public_key'],'packed_sha256':v['packed_sha256'],'packed_verify_calls_blocks':v['packed_calls_blocks'],'cycles':v['traces'].get('valid',{}).get('cycles')} for n,v in res.items()},indent=2))
if __name__=='__main__':main()
