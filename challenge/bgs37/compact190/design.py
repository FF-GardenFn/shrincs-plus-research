"""Public 14-byte counter codec and reproducible RV64IM assembler for the 183-node BGS scheme."""
import argparse, hashlib, json, math, re, struct, sys, tarfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/"wct42"))
from images import A, I, J, S
sys.path.pop(0)
REV="f9e8506ff2ad6f69462833372f39b66789818969"
PIN="4a16a544c8df89f5d53f37d1a895e3674bf7d6e6456de99826b4d50734709485"
ARCHIVE=ROOT/"sources/golf-f9e8506.tar.gz"
PREFIX=2967
WIDTH=(26,23,23,24,24)
RAD=(31,9,9,8,6)
LOW=19
MASK=(1<<LOW)-1
COUNT=math.prod(RAD)
S_BYTES=2981
def sha(b): return hashlib.sha256(b).hexdigest()
def split(value,widths):
    fields=[]
    for w in widths:
        fields.append(value%2**w);value//=2**w
    assert value==0
    return fields
def join(values,widths):
    word=0
    for x,n in reversed(list(zip(values,widths,strict=True))):
        assert 0<=x<2**n
        word=(word<<n)|x
    return word
def fields(full):
    if len(full)!=2982: raise ValueError("expected 2982-byte full record")
    return split(int.from_bytes(full[PREFIX:],"little"),WIDTH)
def pack(full):
    c=fields(full)
    if full[PREFIX-1]&128:return None
    rank=0
    for x,rad in zip(c,RAD,strict=True):
        if x>>LOW>=rad:return None
        rank=rank*rad+(x>>LOW)
    bits=join([x&MASK for x in c]+[rank],[LOW]*5+[17])
    return full[:PREFIX]+bits.to_bytes(14,"little")
def expand(sig):
    if len(sig)!=S_BYTES or sig[PREFIX-1]&128:return None
    *c,rank=split(int.from_bytes(sig[PREFIX:],"little"),[LOW]*5+[17])
    if rank>=COUNT:return None
    for i in reversed(range(5)):
        rank,r=divmod(rank,RAD[i]);c[i]|=r<<LOW
    assert rank==0
    return sig[:PREFIX]+join(c,WIDTH).to_bytes(15,"little")
def originals():
    assert sha(ARCHIVE.read_bytes())==PIN
    with tarfile.open(ARCHIVE) as t:
        s=t.extractfile(f"shrincs.golf-{REV}/submission/ShrincsGolfCandidate/Bgs4/Machine/Images.lean").read().decode()
    images={}
    for n,count in zip(("keygen","sign","verify"),(264,1094,826),strict=True):
        part=s.split("def "+n+"Code : List (BitVec 32) := [",1)[1].split("]",1)[0]
        assert re.fullmatch(r"(?:\s*0x[0-9a-fA-F]{8}#32\s*,?)+\s*",part)
        ws=[int(x,16) for x in re.findall(r"0x([0-9a-fA-F]{8})#32",part)]
        assert len(ws)==count and f"def {n}Image" in s and f"⟨{n}Code, []⟩" in s
        images[n]=ws
    return images
class Tail(A):
    def mem(self,load,d,i):
        assert 0<=i<15
        off=80+PREFIX+i-4096
        self.emit(I(3,4,d,31,off) if load else S(0,31,d,off),f'{"lbu" if load else "sb"} x{d}, sig[{PREFIX+i}]')
def adapter(mode,old):
    regs=[13,14,15,16,17];a=Tail(len(old));a.li(31,4096)
    if mode=="sign":
        a.li(19,0);pos=0
        for r,width,rad in zip(regs,WIDTH,RAD,strict=True):
            a.get(r,pos,width);pos+=width
            a.ri(5,7,r,LOW);a.li(29,rad);a.br(7,7,29,"fail")
            if r!=13:a.rr(0,19,19,29,1)
            a.rr(0,19,19,7);a.ri(1,r,r,64-LOW);a.ri(5,r,r,64-LOW)
        a.put([(r,LOW) for r in regs]+[(19,17)])
        a.emit(0x73,"HALT signature ready (x5=1, x10=0)")
    else:
        a.get(19,95,17);a.li(29,COUNT);a.br(7,19,29,"fail")
        for i,r in enumerate(regs):a.get(r,i*LOW,LOW)
        for i in reversed(range(5)):
            r=regs[i]
            if i==0:a.ri(1,7,19,LOW)
            elif RAD[i]==8:
                a.ri(7,7,19,7);a.ri(5,19,19,3);a.ri(1,7,7,LOW)
            else:
                a.li(29,RAD[i]);a.rr(7,7,19,29,1);a.rr(5,19,19,29,1);a.ri(1,7,7,LOW)
            a.rr(6,r,r,7)
        a.put(list(zip(regs,WIDTH)))
        for r in [6,7,*regs,19,29,31]:a.li(r,0)
        # The parent's first word is a PC-relative JAL x1 to the node-padding gate.
        assert old[0]==J(1,822*4)
        a.li(1,0x1004);pc=len(old)+len(a.w)
        a.emit(J(0,(822-pc)*4),"enter original padding gate with link x1=0x1004")
    a.label("fail");a.li(5,1);a.li(10,1);a.emit(0x73,"HALT reject")
    a.end();return a
def generate(out,full=None,parent=None):
    original=originals();base={n:ws.copy() for n,ws in original.items()}
    for n,i in (("sign",295),("verify",371)):
        assert base[n][i]==I(19,0,6,0,578)
        base[n][i]=I(19,0,6,0,577)  # top row only, key generator has no accepted-sum gate.
    new={n:ws.copy() for n,ws in base.items()};adapters={}
    for n,hole in (("sign",1093),("verify",0)):
        assert new[n][hole]==(0x73 if n=="sign" else J(1,822*4))
        a=adapter(n,base[n]);new[n][hole]=J(0,(len(base[n])-hole)*4);new[n]+=a.w;adapters[n]=a
    meta=dict(parent=REV,archive_sha256=PIN,S=S_BYTES,top_sum=577,high_radices=RAD,low_bits=LOW,images={})
    for dest,ims in ((parent,original),(full,base),(out,new)):
        if dest is None:continue
        dest.mkdir(parents=True,exist_ok=True)
        for n,ws in ims.items():
            b=struct.pack(f"<{len(ws)}I",*ws)
            (dest/(n+".code")).write_bytes(b);(dest/(n+".data")).write_bytes(b"")
            if dest==out:
                meta["images"][n]=dict(words=len(ws),code_bytes=len(b),data_bytes=0,sha256=sha(b))
                if n in adapters:
                    a=adapters[n]
                    (out/(n+".asm")).write_text("\n".join(f"{i+a.start:4} {w:08x}  {name}" for i,(w,name) in enumerate(zip(a.w,a.names,strict=True)))+"\n")
    meta["A"]=sum(x["code_bytes"] for x in meta["images"].values())
    (out/"manifest.json").write_text(json.dumps(meta,indent=2)+"\n")
    return meta
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--out",type=Path,default=ROOT/".cache/compact190-build")
    p.add_argument("--full",type=Path);p.add_argument("--parent",type=Path);a=p.parse_args()
    print(json.dumps(generate(a.out,a.full,a.parent)))
