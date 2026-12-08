"""Build, sign and compare every ordered public hash frame on the synthetic Root20 vectors."""
import argparse
import json
from hashlib import sha256
import struct
import tempfile
from pathlib import Path
from model import HERE,ROOT,S,K,M,C,R,MB,MIX,SLOTS,fields,pack,size
from rootref import verify
from buildroot import build,REV,PIN,sha
from rootlab import runner,run

def frames(q):
    p=0;out=[]
    while p<len(q):
        n,=struct.unpack_from("<I",q,p);assert n and n%64==0 and p+4+n<=len(q)
        out.append(bytes(q[p+4:p+4+n]));p+=4+n
    assert p==len(q);return out

def replay(record):
    def save(path,b):
        if record:path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(b)
        else:assert path.read_bytes()==b,path
    base=ROOT/"enum15/gate16/vectors/receipt.json";old=json.loads(base.read_bytes())
    rows={};neg={};seen={};sides=set()
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:
        d=Path(tmp);im=d/"images";m=build(im);ex=runner(d)
        for p in im.iterdir():save(HERE/"images"/p.name,p.read_bytes())
        def pair(pk,msg,sig):
            vr,_,tr=run(ex,im,"verify",pk+msg+sig,trace=True)
            q=bytearray();st=[];g={};f={}
            ok=verify(pk,msg,sig,q,st,g,f)
            assert q==tr and vr["exit"]==int(not ok),(vr["exit"],ok,len(q),len(tr))
            assert vr["cycles"]<=577600 and vr["blocks"]<=2368
            return ok,vr,frames(q),st,g,f
        seeds={**old["vectors"],"fresh":dict(
            synthetic_seed=sha256(b"Root20 fresh synthetic seed 2026-12-05").hexdigest(),
            message=sha256(b"Root20 fresh public message 2026-12-05").hexdigest())}
        for name,v in seeds.items():
            sk=bytes.fromhex(v["synthetic_seed"]);msg=bytes.fromhex(v["message"])
            if sk not in seen:
                kg,pk,rootlog=run(ex,im,"keygen",sk,trace=True);roots=frames(rootlog)
                assert kg["exit"]==0 and len(roots)==1 and sha256(roots[0]).digest()[:16]==pk
                seen[sk]=(kg,pk,roots[0])
            kg,pk,keyframe=seen[sk]
            if "public_key" in v:assert pk.hex()==v["public_key"]
            sg,sig,_=run(ex,im,"sign",sk+msg);assert sg["exit"]==0 and len(sig)==S
            ok,vr,t,st,g,f=pair(pk,msg,sig);assert ok and len(st)==4
            assert vr["blocks"]==2344+f["trials"] and 1<=f["trials"]<=K
            if "gate" in v:
                assert g["position"]==v["gate"]["position"] and g["fragment"]==v["gate"]["fragment"]
                assert f["candidate"]==int(v["gate"]["canonical_sibling_hex"],16)
                assert sha(t[-1])==v["parent"]["matching_final_top_root_frame_sha256"]
            assert t[-1]==keyframe
            side=f["side"]
            authentic=int.from_bytes(keyframe[16+16*side:32+16*side],"little")
            ref_log=bytearray()
            assert f["candidate"]==authentic and verify(pk,msg,sig,ref_log,complete_top_node=authentic)
            ref_frames=frames(ref_log)
            assert ref_frames==t[:-f["trials"]]+[keyframe] and sum(len(a)//64 for a in ref_frames)==2345
            assert len(set(t[-f["trials"]:]))==f["trials"]
            sides.add(f["side"])
            ctr,nodes=fields(sig);assert pack(ctr,nodes)==sig
            lifted=nodes.copy()
            for i,item in zip(SLOTS,st,strict=True):lifted[i]+=item["carry"]
            lifted[180]=f["candidate"];assert pack(ctr,lifted)==sig
            save(HERE/"vectors"/(name+".sig"),sig)
            rows[name]=dict(synthetic_seed=sk.hex(),public_key=pk.hex(),message=msg.hex(),bytes=len(sig),signature_sha256=sha(sig),
                keygen=kg,sign=sg,verify=vr,counters=ctr,decoded_stages=st,gate=g,final_root=f,
                matching_keygen_top_frame_sha256=sha(keyframe),full_node_reference_sha256=sha(ref_log),base_fixture_sha256=v.get("signature_sha256"))
            print(name,"accepted",len(sig),"bytes;",vr["blocks"],"blocks;",vr["cycles"],"cycles;",f["trials"],"final candidates",flush=True)
            bad_pk=bytes([pk[0]^1])+pk[1:];bad_msg=bytes([msg[0]^16])+msg[1:]
            salt=nodes.copy();salt[12]^=1
            last=nodes.copy();last[180]=(size(180)-1)*(K*65536)
            invalid=((int.from_bytes(sig,"little")>>MB)<<MB|MIX).to_bytes(S,"little")
            for label,pkey,mess,wire in (("changed-key",bad_pk,msg,sig),("changed-message",pk,bad_msg,sig),("changed-salt",pk,msg,pack(ctr,salt)),("last-partial-root",pk,msg,pack(ctr,last)),("first-reserved-mixed",pk,msg,invalid)):
                ok,res,_,_,_,final=pair(pkey,mess,wire);assert not ok,label
                if label=="changed-key":assert res["blocks"]==2364 and final["trials"]==20
                if label=="last-partial-root":assert final["trials"]==M//65536%K==4 and res["blocks"]==2348
                if label=="first-reserved-mixed":assert fields(wire) is None and res["calls"]==0
                neg[name+"/"+label]=dict(blocks=res["blocks"],cycles=res["cycles"],calls=res["calls"],root_trials=final.get("trials",0),ordered_sha256=res["ordered_sha256"])
        assert sides=={0,1}
        for suf in (b"X",):assert not verify(pk,msg,sig+suf) and not verify(pk,msg,sig[:-1])
        r=dict(command="python3 -B root20/replay.py",parent_revision=REV,parent_archive_sha256=PIN,control_images_revision="334eef7a430eefcc8ee875b48a5c6cdd01e98e90",
            control_receipt_sha256=sha(base.read_bytes()),images=m,source_sha256={f:sha((HERE/f).read_bytes()) for f in ("model.py","rootref.py","root.c","buildroot.py","rootlab.py","replay.py")},
            imported_sources_sha256={f:sha((ROOT/f).read_bytes()) for f in ("enum15/codec.py","enum15/full/reference.py","enum15/gate16/gateparent.py","enum15/gate16/gatebuild.py","rv/runner.c","rv/build.py","rv/emit.py","rv/listing.py","seedstream/main.cinc")},
            diagnostic_runner_sha256=sha((d/"runner.c").read_bytes()),vectors=rows,negative_cases=neg,
            scope="Full deterministic synthetic RV64IM signatures; independent public reference matches all ordered verifier frames. Finite observations, not worst-case resource or adaptive security proofs.",official_checker=False,official_score=None)
        save(HERE/"vectors/receipt.json",(json.dumps(r,indent=2)+"\n").encode());return r
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");a=p.parse_args()
    print("Program bytes:",replay(a.record)["images"]["algorithm_bytes"])
