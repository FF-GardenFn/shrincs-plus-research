"""Byte-for-byte native RV execution and independent Python signing/verification; synthetic edge oracles."""
import argparse,hashlib,json,tempfile
from codec import *
from assembler import generate,sha
from candidate_ref import Oracle,verification,keygen,legacy_sign
from evaluate import build_runner,run as machine
def custom(name):
    if name=='sha256':return None
    if name in ('zero','ones'):return lambda q:bytes([255 if name=='ones'else 0])*32
    assert name in ('win42last','win42many',*['win42miss'+str(i)for i in range(6)])
    def answer(q):
        tag=q[0];out=bytes(32)
        if tag in (3,4):
            slot=q[4 if tag==3 else 3]&7;lane=0 if tag==3 else 1+(q[1]&15)
            if (name.endswith(str(lane)) or slot!=7 and not(name=='win42many' and slot==1)):out=bytes([255])*32
            elif tag==4:out=b''.join(sum((24 if k==1 and j>=5 else 25)*72**j for j in range(10)).to_bytes(8,'little')for k in range(2))+bytes(16)
        return out
    return answer
def same(H,t):
    a,b=(H.calls,H.blocks,H.trace.hexdigest()),(t['calls'],t['compressions'],t['ordered_query_sha256']);assert a==b,(a,b)
def check(write,full):
    out=HERE/'vectors';out.mkdir(exist_ok=True);reb=ROOT/'.cache/window42-rebuild';im=HERE/'images';generate(reb)
    assert all((im/f.name).read_bytes()==f.read_bytes() for f in reb.iterdir())
    def save(p,b):
        if write:p.write_bytes(b)
        else:assert p.read_bytes()==b,p
    exe=build_runner();vectors={};edges={}
    def flip(b,i,k):return b[:i]+bytes([b[i]^k])+b[i+1:]
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache')as tmp:
        d=Path(tmp)
        def rv(mode,data,oracle='sha256',packtest=False):return machine(exe,d,im,mode,'win42-pack'if packtest else 'window3450',data,oracle)
        def ver(pk,m,x,expected,name='sha256'):
            h=Oracle(custom(name));ok,y=verification(h,pk,m,x);v,_=rv('verify',pk+m+x,name)
            assert expected==ok==(v['exit']==0),(name,expected,ok,v)
            same(h,v);assert v['compressions']<=2827 and v['cycles']<=690000
            if y is not None:assert pack(y)==x
            return v,y
        for label,sk,m in [('ascending',bytes(range(32)),bytes(range(32,64))),('tagged',hashlib.sha256(b'WCT5-H42 public synthetic key').digest(),hashlib.sha256(b'WCT5-H42 public synthetic message').digest())]:
            k,pk=rv('keygen',sk);s,x=rv('sign',sk+m);assert k['exit']==s['exit']==0 and len(x)==3450
            valid,y=ver(pk,m,x,True);assert y is not None
            if full:
                h=Oracle();assert keygen(h,sk)==pk;same(h,k)
                h=Oracle();assert legacy_sign(h,sk,m)==y;same(h,s)
            trs={'valid':valid,'wrong_key':ver(flip(pk,1,1),m,x,False)[0],'wrong_message':ver(pk,flip(m,0,1),x,False)[0]}
            for i in [0,16,3408,3434,3435,3440,3449]:trs['changed_'+str(i)]=ver(pk,m,flip(x,i,128),False)[0]
            for name in ('zero','ones'):trs[name]=ver(pk,m,x,False,name)[0]
            save(out/(label+'.sig'),x);save(out/(label+'.legacy-v495.sig'),y)
            vectors[label]={'synthetic_secret':sk.hex(),'message':m.hex(),'public_key':pk.hex(),'compact_sha256':sha(x),'lifted_sha256':sha(y),'full_counters':base_fields(y),'window_starts':starts(x),'keygen':k,'sign':s,'verification':trs}
        pre=bytes((133*j+17)%256 for j in range(AT+1));sk=m=bytes(32);pk=bytes(16)
        for name,cs in [('zero',(0,)*6),('largest',tuple(rad*65536-1 for rad in RAD)),('mixed',tuple((rad//3)*65536+909*j for j,rad in enumerate(RAD)))]+[('overflow'+str(j),tuple((n*65536 if j==i else 0) for i,n in enumerate(RAD)))for j in range(6)]:
            y=base_wire(pre,cs);expect=pack(y);t,x=rv('sign',y,packtest=True)
            assert (t['exit']==0)==(expect is not None) and t['calls']==0
            if expect is not None:assert expect==x and all(v==k//8*8 for v,k in zip(starts(x),cs))
            edges['pack_'+name]=t
        for rk in (CAP,CAP+1,2**46-1):
            x=bytes(AT)+(rk<<4).to_bytes(16,'little');v,_=ver(pk,m,x,False);assert v['calls']==0;edges['reserved_'+str(rk)]=v
        x=bytes(SIZE)
        for name,at in [('win42last',7),('win42many',1)]:
            v,y=ver(pk,m,x,True,name);assert base_fields(y)==(at,)*6 and v['compressions']==2785+6*at;edges[name]=v
        for j in range(6):
            tag='win42miss'+str(j);v,y=ver(pk,m,x,False,tag);assert y is None;edges[tag]=v
    r={'official_checker':False,'normal_vectors':vectors,'synthetic_boundaries':edges};save(out/'receipt.json',(json.dumps(r,indent=2)+'\n').encode())
    if full:
        names=['window42/candidate_ref.py','window42/codec.py','wct42/reference.py','wct42/wire.py']
        v={'official_checker':False,'independent_implementations_agree':list(vectors),'ordered_query_bytes_match':True,'source_sha256':{n:sha((ROOT/n).read_bytes()) for n in names}}
        save(out/'reference.json',(json.dumps(v,indent=2)+'\n').encode())
    print(json.dumps({n:{'sign_calls':v['sign']['calls'],'verification_cycles':v['verification']['valid']['cycles'],'verification_blocks':v['verification']['valid']['compressions'],'sig_sha256':v['compact_sha256']}for n,v in vectors.items()}))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--reference-sign',action='store_true');a=p.parse_args();check(a.write,a.reference_sign)
