"""Rebuild and compare the 2,889-byte candidate, public #356 parent, and an independent verifier."""
import argparse
import json
from hashlib import sha256
import math
import struct
import tempfile
from pathlib import Path
from gateparent import HERE,ROOT,PIN,REV,load,sha
from gatebuild import build
from gatelab import runner,run
from gateref import RAD,fields,pack,project,verify

def frames(stream):
    a=[];off=0
    while off<len(stream):
        n=struct.unpack_from("<I",stream,off)[0];off+=4
        assert n and n%64==0 and off+n<=len(stream)
        a.append(stream[off:off+n]);off+=n
    assert off==len(stream);return a

def first_trial(sk,msg,low_fragments,salt):
    le=lambda x,n:x.to_bytes(n,"little")
    start=int.from_bytes(sha256(le(2,8)+sk[:16]+msg+bytes(8)).digest(),"little")%2**94
    last=(salt-start)%2**94
    assert last<400000  # bounded replay on the three named fixtures
    for i in range(last+1):
        frame=le(3,8)+le((start+i)%2**94,16)+msg+bytes(8)
        w0,w1,w2,w3=struct.unpack("<4Q",sha256(frame).digest())
        g=w0%2**27|((w1>>51)<<27);pos=w0>>27
        ok=(pos<416*2**28 and g%2**24<15441834 and max(w2,w3)<22483*5352**4
            and g>>24==low_fragments[1-(pos>>36)])
        assert ok==(i==last),("earlier admitted message trial",i,last)
    return last+1

def replay(write=False):
    def save(path,raw):
        if write:path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw)
        else:assert path.read_bytes()==raw,path
    def flip(b,n):
        u=bytearray(b);u[n//8]^=1<<(n%8);return bytes(u)
    originals=load()
    oldf=HERE.parent/"full/vectors"
    seeds=json.loads((oldf/"receipt.json").read_text())["vectors"]
    historical=set(seeds)
    seeds["opposite"]={**seeds["ascending"],"message":sha256(b"Enum15 Gate16 opposite top child "+bytes([1])).hexdigest()}
    rows,negative,boundary={},{},{}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as wd:
        d=Path(wd);im=d/"images";parent=d/"promoted";parent.mkdir()
        m=build(im);ex=runner(d)
        assert sum(x["code_bytes"]+x["data_bytes"] for x in m["images"].values())==m["algorithm_bytes"]
        for k,(c,data,_) in originals.items():
            (parent/(k+".code")).write_bytes(c);(parent/(k+".data")).write_bytes(data)
            if k=="keygen":assert (im/(k+".code")).read_bytes()==c and (im/(k+".data")).read_bytes()==data
        for p in im.iterdir():save(HERE/"images"/p.name,p.read_bytes())
        def compare(pk,msg,sig):
            v,_,q=run(ex,im,"verify",pk+msg+sig,trace=True)
            tr=bytearray();st=[];g={}
            ok=verify(pk,msg,sig,tr,st,g)
            assert q==tr,("query disagreement",len(q),len(tr),next((i for i,(x,y) in enumerate(zip(q,tr)) if x!=y),None))
            assert v["exit"]==int(not ok) and v["blocks"]<=2369 and v["cycles"]<=577800
            return ok,v,q,st,g
        for name,seed in seeds.items():
            sk=bytes.fromhex(seed["synthetic_seed"]);msg=bytes.fromhex(seed["message"])
            kg,pk,_=run(ex,im,"keygen",sk);assert kg["exit"]==0 and pk.hex()==seed["public_key"]
            sg,sig,_=run(ex,im,"sign",sk+msg);assert sg["exit"]==0 and len(sig)==2889
            ok,vc,q,st,gate=compare(pk,msg,sig);assert ok and len(st)==4
            ctr,nodes=fields(sig);assert pack(ctr,nodes)==sig
            # Same seed/message through the unchanged public parent. Its own verifier must accept.
            ps,psig,_=run(ex,parent,"sign",sk+msg,2890);assert ps["exit"]==0 and len(psig)==2890
            pv,_,pq=run(ex,parent,"verify",pk+msg+psig,2890,trace=True);assert pv["exit"]==0
            ours,theirs=frames(q),frames(pq)
            def before_wots(z):return next(i for i,b in enumerate(z) if b[0]==4)
            k=before_wots(ours);assert k==before_wots(theirs) and ours[:k]==theirs[:k]
            assert ours[-1]==theirs[-1] and len(ours[-1])==64
            header=int.from_bytes(ours[-1][:8],"little")
            assert header>>8&15==2 and header>>12&15==3 and header>>28&15==8
            side=1-(gate["position"]>>36&1)
            sibling=int.from_bytes(ours[-1][16+16*side:32+16*side],"little")
            assert sibling==nodes[180]|gate["fragment"] and sibling%65536==gate["fragment"]
            lows=[int.from_bytes(ours[-1][16+16*i:18+16*i],"little") for i in range(2)]
            trials=first_trial(sk,msg,lows,nodes[12])
            stale_check=None
            if name in historical:
                prev=(oldf/(name+".sig")).read_bytes();assert sha(prev)==seed["signature_sha256"]
                stale,fragment=project(prev);assert stale!=sig
                wrong,fail,_,_,_=compare(pk,msg,stale);assert not wrong
                stale_check=dict(omitted_fragment=fragment,rejected=True,cycles=fail["cycles"])
            save(HERE/"vectors"/(name+".sig"),sig)
            rows[name]=dict(synthetic_seed=sk.hex(),message=msg.hex(),public_key=pk.hex(),signature_bytes=len(sig),
               signature_sha256=sha(sig),sign_counters=list(ctr),keygen=kg,sign=sg,verify=vc,layers=st,
               gate=dict(**gate,first_admitted_trial=trials,root_children_low16=lows,slot=180,root_child="right" if side else "left",canonical_sibling_hex=f"{sibling:032x}"),
               parent=dict(signature_sha256=sha(psig),signature_bytes=len(psig),sign=ps,verify=pv,
                     matching_initial_hash_frames=k,matching_final_top_root_frame_sha256=sha(ours[-1])),
               old_projection=stale_check)
            for lbl,x,y,z in [("wrong-key",flip(pk,3),msg,sig),("wrong-message",pk,flip(msg,5),sig),
                             ("changed-salt",pk,msg,flip(sig,1184+12*121+42)),
                             ("changed-step-node",pk,msg,flip(sig,1184+98)),
                             ("changed-parity",pk,msg,flip(sig,23110)),
                             ("changed-auth",pk,msg,flip(sig,18500)),
                             ("changed-gate-sibling-upper",pk,msg,flip(sig,23005))]:
                ok,n,q,_,_=compare(x,y,z);assert not ok
                negative[name+"-"+lbl]=dict(cycles=n["cycles"],blocks=n["blocks"],calls=n["calls"],trace_sha256=sha(q))
        assert {v["gate"]["root_child"] for v in rows.values()}=={"left","right"}
        limit=math.prod(RAD)*141**12*67**168
        for label,y in (("first-reserved",limit),("last-reserved",2**1184-1),("last-canonical",limit-1)):
            test=((int.from_bytes(sig,"little")&~(2**1184-1))|y).to_bytes(2889,"little")
            ok,n,_,_,_=compare(pk,msg,test);assert not ok
            if y>=limit:assert n["calls"]==0 and fields(test) is None
            else:assert pack(*fields(test))==test
            boundary[label]=dict(cycles=n["cycles"],blocks=n["blocks"],calls=n["calls"])
        assert not verify(pk,msg,sig+b"\x00") and not verify(pk,msg,sig[:-1])
        r=dict(command="python3 -B enum15/gate16/gatereplay.py",parent_revision=REV,parent_archive_sha256=PIN,
               images=m,source_sha256={f:sha((HERE/f).read_bytes()) for f in ("wire.c","gateparent.py","gatebuild.py","gatelab.py","gateref.py","gatereplay.py")},
               reference_base_sha256=sha((HERE.parent/"full/reference.py").read_bytes()),
               local_interpreter_sha256=sha((d/"runner.c").read_bytes()),vectors=rows,rejected_cases=negative,
               codec_boundaries=boundary,official_checker=False,official_score=None,
               scope="Complete deterministic synthetic signatures. Independent vs RV every public hash frame; same-input validated #356 comparison including the canonical final sibling. Finite results, not all-input resource or adaptive-security theorems.")
        save(HERE/"vectors/receipt.json",(json.dumps(r,indent=2)+"\n").encode());return r

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--record",action="store_true");a=ap.parse_args()
    r=replay(a.record)
    for k,v in r["vectors"].items():print(k,v["signature_bytes"],v["verify"]["blocks"],v["verify"]["cycles"],v["gate"]["fragment"],v["gate"]["root_child"])
    print("Program bytes",r["images"]["algorithm_bytes"],"; official score: none")
