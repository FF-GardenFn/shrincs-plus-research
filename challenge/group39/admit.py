"""Bind the group images to the competition admission predicate and run only its unmodified source policy."""
import argparse,json,re,subprocess,sys,tarfile,tempfile
from pathlib import Path
from design import HERE,ROOT,ARCH,PIN,REV,sha
from wire_check import compile_one,G,J
from image_check import image_modules,trusted,RV_SHA
from source import get

def check(lean):
    ims=image_modules(G,HERE/"images");units,pins=trusted(ARCH,PIN);units.update(ims)
    sub=(HERE/"Submission.lean").read_text();units[G+".Submission"]=sub
    facts={};version=subprocess.check_output([lean,"--version"],text=True).strip();assert "819816b2" in version
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:
        d=Path(td);packet=d/"submission";packet.mkdir()
        for name,body in units.items():
            ns=re.findall(r"^theorem (\w+)",body,re.M) if name.startswith(G+".") else []
            facts.update(compile_one(lean,d,name,body,ns,G))
        files={**ims,G+".Submission":sub,G+".Wire":(HERE/"Wire.lean").read_text(),J+".Wire":(ROOT/"joint39/Wire.lean").read_text(),
            "Solution":"import "+G+".Submission\nimport "+G+".Wire\nnamespace ShrincsGolf.Challenge\ndef submission : ShrincsGolf.Submission := "+G+".submission\nend ShrincsGolf.Challenge\n"}
        for n,b in files.items():
            f=packet/(n.replace(".","/")+".lean");f.parent.mkdir(parents=True,exist_ok=True);f.write_text(b)
        claim=dict(S=3307,A=9616,C=661400,layout=dict(message=0,secret_key=32,public_key=64,signature=2048))
        (packet/"claim.json").write_text(json.dumps(claim))
        with tarfile.open(ARCH) as tf:
            for path in ("verifier/check_submission.py","verifier/promotion.py"):
                f=d/path;f.parent.mkdir(exist_ok=True);f.write_bytes(get(tf,path))
        cmd=[sys.executable,"-B",str(d/"verifier/check_submission.py"),str(packet)]
        v=json.loads(subprocess.check_output(cmd,text=True));assert v["ok"] and not v["errors"] and v["claim"]==claim
    return dict(official_checker=False,certificate_export=False,driver_attempted=False,parent=REV,
        command="python3 -B group39/admit.py --receipt group39/admission.json",compiler=version,theorems=facts,
        source_modules_sha256={n:sha(b.encode()) for n,b in units.items()},source_declarations_sha256=pins,
        source_archive_sha256=PIN,riscv_archive_sha256=RV_SHA,words=197+773+738,source_policy_exit=0,
        source_policy=v,scope="Fixed layout, sizes and image Admission plus every ordinary instruction price. No all-state runtime or random-oracle certificate is exported.")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,default=ROOT/".cache/lean-mini/bin/lean");p.add_argument("--receipt",type=Path);a=p.parse_args()
    r=check(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps(dict(theorems=len(r["theorems"]),words=r["words"],source_policy=r["source_policy"]["ok"],official_checker=False)))
