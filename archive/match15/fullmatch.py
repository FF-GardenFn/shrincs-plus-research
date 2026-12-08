"""Rebuild, sign and compare complete Match15 outputs with the independent public path."""
import argparse,json,tempfile
from hashlib import sha256
from pathlib import Path
from tree15 import HERE,ROOT,Meter,keygen15,physical,path,climb
from parent import parent,sh
from buildmatch import build
from lab15 import runner,run,frames,public_verify,expand,shorten,completion,pack
def replay(record):
    def keep(path,b):
        if record:path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(b)
        else:assert path.read_bytes()==b,path
    manifest={};keys={};rows={};neg={};first=sha256(b"upperpad published synthetic key one, 2026-12-05").digest()
    second=sha256(b"Match15 second deterministic synthetic key").digest()
    inputs=[("right",first,1,394),("left",first,0,135),("crossed",first,30,248),("fresh",second,3,None)]
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as temp:
        d=Path(temp);im=d/"candidate";baseline=d/"parent";baseline.mkdir()
        manifest=build(im)
        for f in im.iterdir():keep(HERE/"images"/f.name,f.read_bytes())
        old,pin=parent()
        for role,(code,data,_) in old.items():
            (baseline/(role+".code")).write_bytes(code);(baseline/(role+".data")).write_bytes(data)
        ex=runner(d)
        def compare(pk,msg,sig):
            rv,_,blob=run(ex,im,"verify",pk+msg+sig,2886,True)
            ok,ref,meta=public_verify(ex,baseline,pk,msg,sig)
            assert (rv["exit"]==0)==ok and frames(blob)==ref
            assert sh(blob)==rv["ordered_sha256"] and rv["cycles"]<=577200 and rv["blocks"]<=2367
            return ok,rv,ref,meta
        for name,sk,j,expected in inputs:
            if sk not in keys:
                kg,pk,log=run(ex,im,"keygen",sk,2886,True);H=Meter();tree,left_counter,common=keygen15(H,sk[16:])
                assert tree is not None and kg["exit"]==0 and pk==tree.root.to_bytes(32,"little")[:16]
                assert kg["ordered_sha256"]==H.log.hexdigest() and (kg["calls"],kg["blocks"])==(H.calls,H.blocks)
                assert frames(log)==[H.last]
                for i in range(416):assert climb(Meter(),tree.raw[0,physical(i)],i,path(tree,i))==tree.root
                keys[sk]=pk,kg,H.last,tree.trials,left_counter,common
            pk,kg,keyframe,trials,left_counter,common=keys[sk];msg=sha256(f"Match15 synthetic message {j}".encode()).digest()
            sg,sig,_=run(ex,im,"sign",sk+msg,2886);assert sg["exit"]==0 and len(sig)==2886
            keep(HERE/"vectors"/(name+".sig"),sig)
            ok,vr,trace,meta=compare(pk,msg,sig)
            assert ok and meta and trace[-1]==keyframe and vr["blocks"]==2367 and shorten(expand(sig),0)==sig and meta["matching_label"]==common
            if expected is not None:assert meta["logical"]==expected
            long=completion(sig,common);assert shorten(long,common)==sig and not meta["parent_accepted"]
            rr,_,ob=run(ex,baseline,"verify",pk+msg+long,2888,True)
            assert (rr["exit"]==0)==(meta["logical"]<224)
            if rr["exit"]==0:assert frames(ob)==trace
            meta.update(correct_full_parent_accepted=rr["exit"]==0,public_completion_sha256=sh(long))
            rows[name]=dict(synthetic_secret_key=sk.hex(),message=msg.hex(),public_key=pk.hex(),signature_bytes=len(sig),signature_sha256=sh(sig),keygen=kg,half_root_trials=trials,winning_left_counter=left_counter,matching_label=common,sign=sg,verify=vr,top=meta,last_frame_sha256=sh(keyframe))
            for label,wrong,other,wire in [("changed-key",bytes([pk[0]^1])+pk[1:],msg,sig),
                ("changed-message",pk,bytes([msg[0]^1])+msg[1:],sig),
                ("changed-final-quotient",pk,msg,sig[:-1]+bytes([sig[-1]^8])),
                ("reserved-small",pk,msg,bytes([255])*148+sig[148:])]:
                valid,cost,_,info=compare(wrong,other,wire)
                assert not valid,(name,label)
                neg[name+"/"+label]=dict(cycles=cost["cycles"],blocks=cost["blocks"],ordered_sha256=cost["ordered_sha256"])
            assert not public_verify(ex,baseline,pk,msg,sig[:-1])[0] and not public_verify(ex,baseline,pk,msg,sig+b"x")[0]
        return dict(command="python3 -B match15/fullmatch.py",parent_revision=pin["promoted"],parent_archive_sha256=pin["archive_sha256"],image_manifest_sha256=sh((im/"manifest.json").read_bytes()),signature_bytes=2886,algorithm_bytes=manifest["algorithm_bytes"],source_sha256={f:sh((HERE/f).read_bytes()) for f in ("tree15.py","match.c","buildmatch.py","lab15.py","fullmatch.py")},diagnostic_interpreter_sha256=sh((d/"runner.c").read_bytes()),vectors=rows,negative_cases=neg,scope="Complete RV64IM keygen, signer and public verifier; compared complete ordered keygen traces to separate Python and every verifier frame to the unmodified compact-parent prefix plus independent Python physical-path and matched-field reconstruction. All 416 authentication paths tested on both keys; actually reissued winning left path charged. A public full-node completion is recorded. All tests use synthetic secrets. No universal bound, adaptive security theorem or official checker receipt.",official_checker=False,official_score=None)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");a=p.parse_args();r=replay(a.record);d=HERE/"vectors/receipt.json"
    if a.record:d.write_text(json.dumps(r,indent=2)+"\n")
    else:assert json.loads(d.read_bytes())==json.loads(json.dumps(r))
    print(r["algorithm_bytes"],[(k,v["top"]["logical"],v["verify"]["cycles"],v["verify"]["blocks"]) for k,v in r["vectors"].items()])
