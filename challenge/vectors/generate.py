"""Recreate the two complete public SHA-256 vectors; defaults to a fresh scratch directory."""
from pathlib import Path
import argparse, hashlib, json, sys
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/"ref"))
from reference import Oracle,keygen,sign,verify
CASES={"ascending":(bytes(range(32)),bytes(range(32,64)),"public synthetic; incrementing bytes"),
       "tagged":(hashlib.sha256(b"FixedSum29/fixture/key/2").digest(),
                 hashlib.sha256(b"FixedSum29/fixture/message/2").digest(),"public synthetic; SHA-256 of FixedSum29/fixture/{key,message}/2")}
def generate(dest,name):
    key,msg,label=CASES[name];counts={}
    o=Oracle();pk=keygen(o,key);counts["keygen"]=[o.calls,o.blocks]
    o=Oracle();sig=sign(o,key,msg);counts["sign"]=[o.calls,o.blocks]
    o=Oracle();assert verify(o,pk,msg,sig);counts["verify"]=[o.calls,o.blocks]
    data=dict(fixture=label,oracle="SHA-256 on zero-padded whole query",sk=key.hex(),message=msg.hex(),pk=pk.hex(),
              signature_file=name+".sig",signature_sha256=hashlib.sha256(sig).hexdigest(),calls_then_compressions=counts)
    dest.mkdir(parents=True,exist_ok=True);(dest/(name+".sig")).write_bytes(sig)
    (dest/(name+".json")).write_text(json.dumps(data,indent=2)+"\n")
    return data
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--out",type=Path,default=ROOT/".cache/vectors")
    ap.add_argument("--case",choices=CASES);a=ap.parse_args()
    for name in ([a.case] if a.case else CASES):
        print(name,generate(a.out,name)["signature_sha256"])
