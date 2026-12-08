"""Exact-image differential tests on two deterministic public SHA-256 fixtures."""
import argparse,hashlib,importlib.util,json,subprocess,sys,tempfile
from pathlib import Path
from codec import pack,expand,honest_domain,PAD,TOP,TAIL,BASE,SIZE
from images import generate,ROOT,LOCAL
sys.path.insert(0,str(ROOT/'rv'));from check import build_runner
def sha(b):return hashlib.sha256(b).hexdigest()
def run(ex,d,im,tag,mode,inp,oracle='sha256'):
    i,o=d/'in',d/'out';i.write_bytes(inp)
    t=json.loads(subprocess.check_output([str(ex),mode,str(im/(mode+'.code')),str(im/(mode+'.data')),str(i),str(o),oracle,tag],text=True))
    assert t['cycles']==t['instructions_including_ecalls']-t['calls']+3*t['mul_instructions']+130*t['compressions']
    return t,o.read_bytes()
def changed(x,idx,mask):return x[:idx]+bytes([x[idx]^mask])+x[idx+1:]
def verify_pair(ex,d,old,new,pk,msg,x,want,oracle='sha256'):
    y=expand(x);assert pack(y)==x
    orig,_=run(ex,d,old,'wct3599','verify',pk+msg+y,oracle);t,_=run(ex,d,new,'wct3598','verify',pk+msg+x,oracle)
    for k in ('exit','compressions','calls','ordered_query_sha256','handoff_ram_sha256','handoff_regs_sha256'):
        assert t[k]==orig[k],(k,t[k],orig[k])
    assert t['handoff_ram_sha256'] and t['handoff_regs_sha256'] and t['cycles']==orig['cycles']+14
    assert (t['exit']==0)==want and t['compressions']<=2924 and t['cycles']<=460480
    return t
def evaluate(write):
    ex=build_runner();new=LOCAL/'images';old=ROOT/'.cache/wct-base';rebuilt=ROOT/'.cache/wct-rebuilt';generate(rebuilt,old)
    for f in rebuilt.iterdir():assert f.read_bytes()==(new/f.name).read_bytes()
    vectors=LOCAL/'vectors';vectors.mkdir(exist_ok=True);results={};keys=[]
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as tmp:
        d=Path(tmp);trials={}
        for name,sk,msg in [('ascending',bytes(range(32)),bytes(range(32,64))),('tagged',bytes.fromhex(sha(b'WCT5 public synthetic key')),bytes.fromhex(sha(b'WCT5 public synthetic message')))]:
            traces={};k0,pk=run(ex,d,old,'wct3599','keygen',sk);s0,y=run(ex,d,old,'wct3599','sign',sk+msg)
            k,pk2=run(ex,d,new,'wct3598','keygen',sk);s,x=run(ex,d,new,'wct3598','sign',sk+msg)
            assert all(t['exit']==0 for t in (k0,s0,k,s));assert pk2==pk and honest_domain(y) and pack(y)==x and expand(x)==y
            for a,b in [(k0,k),(s0,s)]:
                for f in ('calls','compressions','ordered_query_sha256'):assert a[f]==b[f]
            assert k['cycles']==k0['cycles'] and s['cycles']==s0['cycles']+11
            traces.update(keygen=k,sign=s,original_sign=s0)
            traces['valid']=verify_pair(ex,d,old,new,pk,msg,x,True)
            traces['bad_pk']=verify_pair(ex,d,old,new,changed(pk,1,128),msg,x,False)
            traces['bad_message']=verify_pair(ex,d,old,new,pk,changed(msg,8,128),x,False)
            for idx,mask in [(0,128),(16,1),(3552,1),(PAD,32),(PAD,64),(PAD,128),(TOP,128),(TAIL-1,128)]:
                traces['changed_%d_%d'%(idx,mask)]=verify_pair(ex,d,old,new,pk,msg,changed(x,idx,mask),False)
            for label in ['ones','zero']:traces[label]=verify_pair(ex,d,old,new,pk,msg,x,False,label)
            assert traces['valid']['compressions']==2924 and traces['changed_3579_64']['calls']==traces['changed_3579_128']['calls']==0
            for ext,data in [('sig',x),('wct5.sig',y)]:
                f=vectors/(name+'.'+ext)
                if write:f.write_bytes(data)
                else:assert f.read_bytes()==data
            results[name]={'synthetic_secret':sk.hex(),'public_key':pk.hex(),'message':msg.hex(),'wct5_sha256':sha(y),'compact_sha256':sha(x),'fts_counter':int.from_bytes(y[3580:3584],'little'),'traces':traces}
            keys.append((pk,msg,x))
        trials['cross_key']=verify_pair(ex,d,old,new,keys[0][0],keys[1][1],keys[1][2],False)
        y=bytearray((i*5+1)%256 for i in range(BASE));y[TOP]=1;y[PAD]&=223;y[TAIL]=255
        assert honest_domain(y) and expand(pack(y))==y and pack(y)[PAD]&32
        trials['fts_bit24_set']=verify_pair(ex,d,old,new,keys[0][0],keys[0][1],pack(y),False)
    result={'official_checker':False,'fixtures':'public SHA-256 and explicitly labelled synthetic oracles','vectors':results,'cases':trials}
    if write:(vectors/'receipt.json').write_text(json.dumps(result,indent=2)+'\n')
    else:assert json.loads((vectors/'receipt.json').read_text())==result
    print(json.dumps({k:[v['traces']['valid']['cycles'],v['traces']['valid']['compressions'],v['compact_sha256']] for k,v in results.items()},indent=2))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');evaluate(p.parse_args().write)
