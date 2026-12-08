"""User-facing offline reference: exact promoted core plus independent Python wire codec.

Sign and keygen use only a named public synthetic fixture. Verify needs just the
message, public key and wire bytes. No secret, service or lookup table from the
signer is needed for verification.
"""
import argparse, json, tempfile
from pathlib import Path
from codec import HERE,ROOT,compact,expand
from build import originals
from evaluate import machine,runner
import struct

def fixed(x,n):
    b=bytes.fromhex(x)
    if len(b)!=n:raise ValueError(f"expected {n} bytes")
    return b
def main():
    cmd=argparse.ArgumentParser();p=cmd.add_subparsers(dest="mode",required=True)
    for mode in ("keygen","sign"):
        q=p.add_parser(mode);q.add_argument("--fixture",choices=("ascending","tagged"),required=True)
        if mode=="sign":
            q.add_argument("--message",help="32-byte hex; default: public fixture message");q.add_argument("--out",type=Path,required=True)
    q=p.add_parser("verify");q.add_argument("--public-key",required=True);q.add_argument("--message",required=True);q.add_argument("--signature",type=Path,required=True)
    a=cmd.parse_args()
    if a.mode=="verify":
        sig=a.signature.read_bytes()
        old=expand(sig) if len(sig)==3311 else None
        if old is None:print("reject");return 1
        inp=fixed(a.public_key,16)+fixed(a.message,32)+old
    else:
        v=json.loads((ROOT/"vectors"/(a.fixture+".json")).read_text());inp=fixed(v["sk"],32)
        if a.mode=="sign":inp+=fixed(a.message or v["message"],32)
    (ROOT/".cache").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:
        tmp=Path(td);ws,data=originals();words=ws[a.mode]
        (tmp/(a.mode+".code")).write_bytes(struct.pack(f"<{len(words)}I",*words));(tmp/(a.mode+".data")).write_bytes(data)
        ev,out=machine(runner(),tmp,tmp,a.mode,"a39",inp)
    if a.mode=="keygen":
        if ev["exit"]:return 1
        print(out.hex());return 0
    if a.mode=="sign":
        wire=None if ev["exit"] else compact(out)
        if wire is None:print("signing failure");return 1
        a.out.write_bytes(wire);print(len(wire));return 0
    print("accept" if ev["exit"]==0 else "reject");return int(ev["exit"]!=0)
if __name__=="__main__":raise SystemExit(main())
