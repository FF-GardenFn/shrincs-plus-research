"""Rebuild complete Enum15 keygen/sign/verify, sign synthetic messages and compare every public query."""
import argparse
import json
import math
import re
import struct
import sys
import tarfile
import tempfile
from hashlib import sha256
from pathlib import Path
from parent import HERE,ROOT,REV,PIN,sha,load
from build import build
from lab import runner,run
from reference import fields,pack,verify,RAD,SELECT_SHA256

def public_selector():
    with tarfile.open(ROOT/"sources/golf-658f5ff.tar.gz") as ar:
        f=f"shrincs.golf-{REV}/submission/ShrincsGolfCandidate/Bgs4/D180Sel.lean"
        src=ar.extractfile(f).read().decode()
    raw=b"".join(bytes(int(x,16) for x in re.findall(r"0x([0-9a-fA-F]+)#8",re.search(
                  r"def d180SelData"+str(i)+r" : List Byte := \[(.*?)\]",src,re.S)[1])) for i in range(6))
    assert len(raw)==10704 and sha(raw)==SELECT_SHA256 and (HERE/"d180-select.bin").read_bytes()==raw

def replay(write=False):
    def record(path,raw):
        if write:path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw)
        else:assert path.read_bytes()==raw,path
    def flip(blob,bit):
        d=bytearray(blob);d[bit//8]^=1<<(bit%8);return bytes(d)
    public_selector()
    original=load()
    rows,neg,wire={}, {}, {}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as temp:
        d=Path(temp);im=d/"images";m=build(im)
        assert (im/"keygen.code").read_bytes()==original["keygen"][0]
        for f in im.iterdir():record(HERE/"images"/f.name,f.read_bytes())
        ex=runner(d)
        def agree(pk,msg,sig):
            cost,_,q=run(ex,im,"verify",pk+msg+sig,trace=True)
            tr=bytearray();st=[]
            ans=verify(pk,msg,sig,tr,st)
            assert q==tr and cost["exit"]==int(not ans)
            assert cost["blocks"]<=2371 and cost["cycles"]<=578200
            return ans,cost,st
        fixtures=[("ascending",bytes(range(32)),bytes(range(31,-1,-1))),
                  ("tagged",sha256(b"Enum15 public synthetic seed 2").digest(),sha256(b"Enum15 public message 2").digest())]
        for name,sk,msg in fixtures:
            k,pk,_=run(ex,im,"keygen",sk)
            s,sig,_=run(ex,im,"sign",sk+msg)
            assert k["exit"]==s["exit"]==0 and len(sig)==2891
            yes,v,st=agree(pk,msg,sig)
            assert yes and len(st)==4
            ctr,nodes=fields(sig);assert pack(ctr,nodes)==sig
            record(HERE/"vectors"/(name+".sig"),sig)
            rows[name]=dict(synthetic_seed=sk.hex(),message=msg.hex(),public_key=pk.hex(),signature_sha256=sha(sig),
                            signature_bytes=len(sig),sign_counters=list(ctr),layers=st,keygen=k,sign=s,verify=v)
            for label,x,y,z in [("wrong-key",flip(pk,3),msg,sig),("wrong-message",pk,flip(msg,5),sig),
                                ("changed-step-node",pk,msg,flip(sig,1184+98)),("changed-salt",pk,msg,flip(sig,2636+42)),
                                ("changed-parity",pk,msg,flip(sig,23126)),("changed-auth",pk,msg,flip(sig,18500))]:
                ok,vc,_=agree(x,y,z);assert not ok
                neg[name+"-"+label]=dict(cycles=vc["cycles"],blocks=vc["blocks"],calls=vc["calls"],trace_sha256=vc["ordered_sha256"])
        maxsmall=math.prod(RAD)*141**12*67**168
        for key,val in (("first-reserved",maxsmall),("last-reserved",2**1184-1),("last-canonical",maxsmall-1)):
            z=((int.from_bytes(sig,"little")&~(2**1184-1))|val).to_bytes(2891,"little")
            ans,vc,_=agree(pk,msg,z);assert not ans
            wire[key]=dict(cycles=vc["cycles"],blocks=vc["blocks"],calls=vc["calls"])
            if val>=maxsmall:assert fields(z) is None and vc["calls"]==0
            else:assert pack(*fields(z))==z
        assert fields(sig[:-1]) is None and fields(sig+b"\x00") is None
        result=dict(command="python3 -B enum15/full/replay.py",parent_revision=REV,parent_archive_sha256=PIN,
                    images=m,source_sha256={f:sha((HERE/f).read_bytes()) for f in ("adapter.c","parent.py","lab.py","build.py","reference.py","d180-select.bin","replay.py")},
                    local_interpreter_sha256=sha((d/"runner.c").read_bytes()),vectors=rows,rejected_cases=neg,codec_boundary=wire,
                    official_checker=False,official_score=None,
                    scope="Two complete synthetic signatures. A standalone Python verifier agrees with every byte of all public RISC-V hash queries for positive and negative cases. Measurements are finite, not universal machine or adaptive-security certificates.")
        record(HERE/"vectors/receipt.json",(json.dumps(result,indent=2)+"\n").encode())
        return result
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true")
    r=replay(p.parse_args().record)
    print({n:(v["signature_bytes"],v["verify"]["blocks"],v["verify"]["cycles"]) for n,v in r["vectors"].items()})
    print(len(r["rejected_cases"])+len(r["codec_boundary"]),"negative/boundary cases; official score: none")
