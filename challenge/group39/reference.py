"""Executable public reference using the unchanged parent cores and a separate Python message scanner."""
import argparse,hashlib,json,tempfile
from pathlib import Path
from design import ROOT,generate,pack,resolve
from replay import make_runner,machine,jbuild

def raw(s,length):
    b=bytes.fromhex(s)
    if len(b)!=length:raise ValueError(f"expected {length} bytes")
    return b
def main():
    p=argparse.ArgumentParser();cmd=p.add_subparsers(dest="mode",required=True)
    for mode in ("keygen","sign"):
        q=cmd.add_parser(mode);q.add_argument("--fixture",choices=("ascending","tagged"),required=True)
        if mode=="sign":q.add_argument("--message",help="32-byte hex; defaults to the public fixture");q.add_argument("--out",type=Path,required=True)
    q=cmd.add_parser("verify");q.add_argument("--public-key",required=True);q.add_argument("--message",required=True);q.add_argument("--signature",type=Path,required=True)
    a=p.parse_args();(ROOT/".cache").mkdir(exist_ok=True)
    if a.mode=="verify":
        sig=a.signature.read_bytes();msg=raw(a.message,32);pk=raw(a.public_key,16)
        out=None if len(sig)!=3307 else resolve(sig,msg,lambda z:hashlib.sha256(z).digest())[0]
        if out is None:print("reject");return 1
        inp=pk+msg+out
    else:
        f=json.loads((ROOT/"vectors"/(a.fixture+".json")).read_bytes());inp=raw(f["sk"],32)
        if a.mode=="sign":inp+=raw(a.message or f["message"],32)
    with tempfile.TemporaryDirectory(dir=ROOT/".cache")as td:
        d=Path(td);ex,_=make_runner(d)
        if a.mode=="verify":
            im=d/"grouped";generate(d/"candidate",im);abi="group3308"
        else:im=d/"base";jbuild.generate(d/"joint",im);abi="a39"
        v,b,_=machine(ex,d,im,a.mode,abi,inp)
    if a.mode=="verify":print("accept" if v["exit"]==0 else "reject");return int(v["exit"]!=0)
    if v["exit"]:print("failure");return 1
    if a.mode=="keygen":print(b.hex());return 0
    z=pack(b)
    if z is None:print("signing failure");return 1
    a.out.write_bytes(z);print(len(z));return 0
if __name__=="__main__":raise SystemExit(main())
