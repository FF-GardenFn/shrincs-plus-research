"""Replay the organizer's exact promoted RV words with the same local vector oracle."""
import hashlib, json, re, struct, subprocess, tarfile, tempfile
from pathlib import Path
from check import ROOT, build_runner

def run_baseline():
    archive=ROOT/"sources/golf-cc25945.tar.gz"
    with tarfile.open(archive,"r:gz") as t:
        src=t.extractfile(next(m for m in t.getmembers() if m.name.endswith("/ShrincsGolfCandidate/ShrincsMachine.lean"))).read().decode()
    exe=build_runner()
    sk,msg=bytes(range(32)),bytes(range(32,64)); result={}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as temp:
        d=Path(temp); data=d/"data";data.write_bytes(b"")
        for name in ("keygen","sign","verify"):
            decl=src.split("def "+name+"Image :",1)[1].split("\ndef ",1)[0]
            assert "data := []" in decl
            literal=decl.split("code := [",1)[1].split("]",1)[0]
            if re.sub(r"0x[0-9a-fA-F]+|,|\s+","",literal): raise ValueError("not pure literal words")
            code=b"".join(struct.pack("<I",int(w,16)) for w in re.findall(r"0x[0-9a-fA-F]+",literal))
            path=d/(name+".code");path.write_bytes(code)
            inp=sk if name=="keygen" else sk+msg if name=="sign" else pk+msg+signature
            (d/"input").write_bytes(inp)
            trace=json.loads(subprocess.check_output([str(exe),name,str(path),str(data),str(d/"input"),str(d/"out"),"sha256","baseline5712"],text=True))
            assert trace["exit"]==0
            trace.update(code_bytes=len(code),code_sha256=hashlib.sha256(code).hexdigest())
            if name=="keygen":pk=(d/"out").read_bytes();trace["public_key"]=pk.hex()
            if name=="sign":
                signature=(d/"out").read_bytes();assert len(signature)==5712
                trace["signature_sha256"]=hashlib.sha256(signature).hexdigest()
            result[name]=trace
    assert sum(t["code_bytes"] for t in result.values())==7224
    return dict(official_checker=False, public_comparator="cc25945a7da0bdd6a0287bc165d7e3535871a9e6",
                oracle="SHA-256",fixture="same synthetic key and message as ascending.json",
                traces=result)
if __name__=="__main__":print(json.dumps(run_baseline(),indent=2))
