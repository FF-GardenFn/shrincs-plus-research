"""The 256/64 window wire, independent first-accepted-message reference and actual images."""
import argparse, hashlib, json, re, struct, sys, tarfile
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent
sys.path.insert(0,str(ROOT/"joint39"))
import build as jbuild
from codec import bits,ALLOWED,INDEX,SLOTS
REV="c1107e648b06941a11b4986cf957f65ae206fa66"
ARCH=ROOT/"sources/golf-c1107e6.tar.gz"
PIN="c4e2dff48b032b62e69004ce99fe0c7e5822002bb809fd24f553f716e1bd163c"
sha=jbuild.digest

def old_tail(old):
    if len(old)!=3312:raise ValueError("parent length")
    t=int.from_bytes(old[SLOTS:],"little")
    if t>>254:return None
    return bits(t,0,25),[bits(t,25+23*i,23) for i in range(4)],t>>117
def pack(old):
    f=old_tail(old)
    if f is None:return None
    md,ct,hi=f;r=INDEX.get(tuple(x>>19 for x in ct))
    if r is None:return None
    t=(md>>8) | (r<<69) | (hi<<79)
    for i,x in enumerate(ct):t|=bits(x,6,13)<<(17+13*i)
    return old[:SLOTS]+t.to_bytes(27,"little")
def base_fields(sig):
    if len(sig)!=3307:raise ValueError("candidate length")
    t=int.from_bytes(sig[SLOTS:],"little");r=bits(t,69,10)
    if r>=len(ALLOWED):return None
    return bits(t,0,17)<<8,[(lo<<19)|(bits(t,17+13*i,13)<<6) for i,lo in enumerate(ALLOWED[r])],t>>79
def full_wire(prefix,md,ct,hi):
    t=md|(hi<<117)
    for i,x in enumerate(ct):t|=x<<(25+23*i)
    return prefix+t.to_bytes(32,"little")
def parent_group(prefix,md,ct,hi):
    t=(md>>6)|(hi<<87)
    for i,x in enumerate(ct):t|=(x>>6)<<(19+17*i)
    return prefix+t.to_bytes(28,"little")
def mdquery(ctr,r,msg):
    assert len(r)==16 and len(msg)==32
    return bytes([14])+ctr.to_bytes(7,"little")+r+msg+bytes(8)
def accepted(ans):
    val=int.from_bytes(ans,"little")
    return bits(val,39,32)<119008 and all(bits(val,78+44*j,37)<118119665664 for j in range(4))
def resolve(sig,msg,oracle):
    """Return #156 wire plus queries in failed complete 64-blocks.
    #156 performs the rest, including the entire winning 64-block itself."""
    f=base_fields(sig)
    if f is None:return None,b""
    md,ct,hi=f;log=bytearray()
    for off in range(256):
        query=mdquery(md+off,sig[:16],msg)
        if accepted(oracle(query)):
            complete=64*(off//64)
            return parent_group(sig[:SLOTS],md+off,ct,hi),bytes(log[:68*complete])
        log.extend((64).to_bytes(4,"little")+query)
    return None,bytes(log)
def grouped_originals():
    assert sha(ARCH.read_bytes())==PIN
    ims={};old,data=jbuild.originals()
    with tarfile.open(ARCH) as tf:
        def source(n):return tf.extractfile(f"shrincs.golf-{REV}/submission/ShrincsGolfCandidate/BigRung/Image/{n}.lean").read().decode()
        ds=source("DataBytes").split("def dataBytes : List Byte := [")[1].split("]")[0]
        assert bytes(int(n)for n in re.findall(r"\d+",ds))==data
        for mode,total in (("keygen",197),("sign",660),("verify",543)):
            s=source(mode.capitalize()).split("code := [")[1].split("]")[0]
            assert re.fullmatch(r"(?:\s*0x[0-9a-f]{8}\s*,?)+\s*",s)
            ims[mode]=[int(n,16)for n in re.findall(r"0x[0-9a-f]{8}",s)];assert len(ims[mode])==total
        assert ims["keygen"]==old["keygen"]
    return ims,data
def generate(out,grouped):
    old,data=jbuild.originals();base,_=grouped_originals();ims={};labels={}
    out.mkdir(parents=True,exist_ok=True);grouped.mkdir(parents=True,exist_ok=True)
    for mode in ("keygen","sign","verify"):
        words=(base if mode=="verify" else old)[mode].copy()
        if mode!="keygen":
            if mode=="verify":
                assert words[529]==jbuild.I(19,7,7,7,63) and words[538]==jbuild.I(19,7,7,6,63)
                words[529]=jbuild.I(19,7,7,7,255) # message only; upper-layer sentinel stays at 63
            site=126 if mode=="sign" else 0;assert words[site]==(0x73 if mode=="sign" else 0x7500006f)
            a=jbuild.adapter(mode,words,grouped=True);words[site]=jbuild.J(0,4*(len(words)-site))
            labels[mode]={n:len(words)+p for n,p in a.labels.items()}
            words+=a.w
            (out/(mode+".asm")).write_text("".join(f"{i+a.start:4} {v:08x}  {s}\n" for i,(v,s)in enumerate(zip(a.w,a.names,strict=True))))
        for d,w in ((grouped,base[mode]),(out,words)):
            b=struct.pack(f"<{len(w)}I",*w);(d/(mode+".code")).write_bytes(b);(d/(mode+".data")).write_bytes(data)
        ims[mode]=dict(words=len(words),code_sha256=sha(b),data_sha256=sha(data),bytes=len(b)+len(data))
    r=dict(grouped_parent=REV,parent_source_sha256=PIN,underlying_parent=jbuild.ARCHIVE_SHA,S=3307,A=sum(n["bytes"] for n in ims.values()),
           images=ims,labels=labels,digest_window=256,layer_windows=[64]*4,official_checker=False,official_score=None)
    (out/"manifest.json").write_text(json.dumps(r,indent=2)+"\n");return r
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--out",type=Path,default=ROOT/".cache/group39-build")
    p.add_argument("--parent",type=Path,default=ROOT/".cache/group39-parent");a=p.parse_args();print(json.dumps(generate(a.out,a.parent)))
