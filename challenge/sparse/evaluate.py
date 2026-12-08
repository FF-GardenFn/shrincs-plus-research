"""Replay exact images, independent math, rejection and worst-case synthetic oracle paths."""
from pathlib import Path
import argparse,hashlib,json,subprocess,sys,tempfile,importlib.util
ROOT=Path(__file__).resolve().parents[1];LOCAL=ROOT/'sparse'
def module(name,path):
    x=importlib.util.spec_from_file_location(name,path);o=importlib.util.module_from_spec(x);x.loader.exec_module(o);return o
gen=module('sparse_gen',LOCAL/'images.py');ref=module('sparse_ref',LOCAL/'reference.py')
sys.path.insert(0,str(ROOT/'rv'));from check import build_runner
def sha(b):return hashlib.sha256(b).hexdigest()
def execute(ex,d,im,tag,mode,data,oracle='sha256'):
    src,dst=d/'input',d/'output';src.write_bytes(data)
    t=json.loads(subprocess.check_output([str(ex),mode,str(im/(mode+'.code')),str(im/(mode+'.data')),str(src),str(dst),oracle,tag],text=True))
    assert t['cycles']==t['instructions_including_ecalls']-t['calls']+3*t['mul_instructions']+130*t['compressions']
    return t,dst.read_bytes()
def same(t,h):
    assert (t['calls'],t['compressions'],t['ordered_query_sha256'])==(h.calls,h.blocks,h.trace.hexdigest()),(t,h.calls,h.blocks,h.trace.hexdigest())
def synth(many):
    def fn(q):
        if q[0]==2 and not ((q[4]&31)==31 or many and (q[4]&31)==1):return bytes([255])*32
        if q[0]==7:return ref.le(sum(33<<(6*j) for j in range(10)),8)*2+bytes(16)
        return bytes(32)
    return fn
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--write',action='store_true');ap.add_argument('--reference-sign',action='store_true')
    a=ap.parse_args();ex=build_runner();im=LOCAL/'images';old=ROOT/'.cache/w2a-base';gen.make(ROOT/'.cache/sparse-images',old)
    for f in im.iterdir():assert f.read_bytes()==(ROOT/'.cache/sparse-images'/f.name).read_bytes()
    vectors=LOCAL/'vectors';vectors.mkdir(exist_ok=True);out={};trials={};keys=[]
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as tmp:
        d=Path(tmp)
        def case(n,pk,m,x,want,fn=None,oracle='sha256'):
            h=ref.Oracle(fn);assert ref.verify(h,pk,m,x)==want,n
            t,_=execute(ex,d,im,'sparse4226','verify',pk+m+x,oracle);same(t,h)
            assert (t['exit']==0)==want and t['cycles']<=513413 and t['compressions']<=3233
            y=ref.expand(ref.Oracle(fn),m,x)
            if y is not None:
                assert ref.encode(y)==x
                b,_=execute(ex,d,old,'w2abase','verify',pk+m+y,oracle)
                assert all(t[k] and t[k]==b[k] for k in ['handoff_ram_sha256','handoff_regs_sha256'])
                assert (b['exit']==0)==want
            return t
        for name,sk,m in [('ascending',bytes(range(32)),bytes(range(32,64))),
                          ('tagged',bytes.fromhex(sha(b'public W2A sparse seed')),bytes.fromhex(sha(b'public W2A sparse message')))]:
            tr={};tr['base_keygen'],k=execute(ex,d,old,'w2abase','keygen',sk)
            tr['base_sign'],y=execute(ex,d,old,'w2abase','sign',sk+m)
            tr['base_verify'],_=execute(ex,d,old,'w2abase','verify',k+m+y)
            b=ref.Oracle();assert ref.base_verify(b,k,m,y);same(tr['base_verify'],b)
            tr['keygen'],newk=execute(ex,d,im,'sparse4226','keygen',sk)
            tr['sign'],x=execute(ex,d,im,'sparse4226','sign',sk+m)
            assert newk==k and x==ref.encode(y) and ref.expand(ref.Oracle(),m,x)==y
            for nm in ('keygen','sign'):
                for f in ('calls','compressions','ordered_query_sha256'):
                    assert tr['base_'+nm][f]==tr[nm][f]
            assert all(t['exit']==0 for t in tr.values())
            if a.reference_sign:
                h=ref.Oracle();assert ref.keygen(h,sk)==k;same(tr['keygen'],h)
                h=ref.Oracle();yy=ref.base_sign(h,sk,m);assert yy==y and ref.encode(yy)==x;same(tr['sign'],h)
            tr['valid']=case(name,k,m,x,True)
            def flip(b,i):return b[:i]+bytes([b[i]^128])+b[i+1:]
            tr['bad_key']=case('bad_key',flip(k,1),m,x,False);tr['bad_message']=case('bad_message',k,flip(m,8),x,False)
            for i in [0,16,17,18,19,20,21,*ref.HIGH,4225]:
                tr['changed_'+str(i)]=case('mutated '+str(i),k,m,flip(x,i),False)
            for oracle,byte in [('ones',255),('zero',0)]:
                tr[oracle]=case(oracle,k,m,x,False,lambda q:bytes([byte])*32,oracle)
            assert not ref.verify(ref.Oracle(),k,m,x[:-1]) and not ref.verify(ref.Oracle(),k,m,x+b'x')
            for fname,data in [(name+'.sig',x),(name+'.w2a.sig',y)]:
                f=vectors/fname
                if a.write:f.write_bytes(data)
                else:assert f.read_bytes()==data
            out[name]={'key':sk.hex(),'message':m.hex(),'public_key':k.hex(),'base_sha256':sha(y),'signature_sha256':sha(x),
                       'pow_counter':int.from_bytes(y[17:21],'little'),'traces':tr}
            keys.append((k,m,x))
        trials['cross_key']=case('cross-key',keys[0][0],keys[1][1],keys[1][2],False)
        m=bytes(range(32))
        for oracle,low,many in [('powlast',31,False),('powmany',1,True)]:
            # Top representable counter block; every wire bit is meaningful on arbitrary inputs.
            x=bytes([255])*ref.SIZE;h=ref.Oracle(synth(many));y=ref.expand(h,m,x)
            assert ref.encode(y)==x and int.from_bytes(y[17:21],'little')==(1<<26)-32+low and h.calls==low+1
            trials[oracle]=case(oracle,bytes(16),m,x,True,synth(many),oracle)
        assert trials['powlast']['compressions']==3233
    r={'official_checker':False,'full_python_signer_checked':a.reference_sign,'oracle_default':'SHA-256 over complete framed queries',
       'vectors':out,'synthetic_and_cross_key':trials}
    if a.write:(vectors/('receipt.json' if a.reference_sign else 'rv-only.json')).write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'reference_sign':a.reference_sign,'sample':{n:[v['traces']['valid']['cycles'],v['traces']['valid']['compressions'],v['signature_sha256']] for n,v in out.items()},'worst_synthetic':{k:trials['powlast'][k] for k in ('calls','compressions','cycles')}},indent=2))
if __name__=='__main__':main()
