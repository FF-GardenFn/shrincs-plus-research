"""Construct RV64IM adapters. Reuse the exact program and data bytes pinned by #144."""
import argparse, hashlib, json, re, struct, sys, tarfile
from pathlib import Path
from codec import HERE,ROOT,REV
sys.path.insert(0,str(ROOT/"wct42"))
from images import A, I, R, S, B, J
sys.path.pop(0)

ARCHIVE = ROOT/"sources/golf-33e3093.tar.gz"
ARCHIVE_SHA = "7b89c4f1258c9b3d18ccacf472d5bebc46537f0b1da5c2b80a904c0eb5f06f06"
def digest(b): return hashlib.sha256(b).hexdigest()
def originals():
    assert digest(ARCHIVE.read_bytes()) == ARCHIVE_SHA
    with tarfile.open(ARCHIVE) as tf:
        def read(name):
            return tf.extractfile(f"shrincs.golf-{REV}/submission/ShrincsGolfCandidate/BigRung/Image/{name}.lean").read().decode()
        src = read("DataBytes")
        data = bytes(int(s) for s in re.findall(r"\d+",src.split("def dataBytes : List Byte := [")[1].split("]")[0]))
        assert len(data)==928 and digest(data) in src.split("-/")[0]
        ims = {}
        for mode,n in (("keygen",197),("sign",604),("verify",468)):
            src=read(mode.capitalize()); fields=src.split("code := [")[1].split("]")[0]
            assert re.fullmatch(r"(?:\s*0x[0-9a-f]{8}\s*,?)+\s*",fields)
            words=[int(s,16) for s in re.findall(r"0x[0-9a-f]{8}",fields)]
            assert len(words)==n and digest(struct.pack(f"<{n}I",*words)) in src.split("-/")[0]
            ims[mode]=words
    return ims,data

def jump(a,word):
    a.emit(J(0,4*(word-a.start-len(a.w))),f"j {word}")
def go(a,lab): jump(a,a.start+a.labels[lab])
def mov(a,d,r): a.ri(0,d,r,0)
def field(a,d,src,i,n):
    assert 0<=i<64 and i+n<=64
    if i: a.ri(5,d,src,i)
    else: mov(a,d,src)
    if i+n<64:
        if n<=10: a.ri(7,d,d,(1<<n)-1)
        else: a.ri(1,d,d,64-n);a.ri(5,d,d,64-n)
def join(a,src,start,width,dest):
    """Copy disjoint bit ranges from input words x11..14 into x24..27."""
    while width:
        n=min(width,64-start%64,64-dest%64)
        field(a,6,src+start//64,start%64,n)
        if dest%64: a.ri(1,6,6,dest%64)
        a.rr(6,24+dest//64,24+dest//64,6)
        start+=n;dest+=n;width-=n
def insert(a,r,dest,width):
    assert dest%64+width<=64
    a.ri(1,6,r,dest%64) if dest%64 else mov(a,6,r)
    a.rr(6,24+dest//64,24+dest//64,6)
def adapter(mode,old,grouped=False):
    sig=mode=="sign";a=A(len(old))
    # PC 126 is used by success and failure. Leave a failed parent failed.
    if sig:a.br(1,10,0,"bad")
    a.li(31,5328)
    for j in range(4):a.emit(I(3,3,11+j,31,8*j),f"ld input tail word {j}")
    groups=[((45-3*d)//5) for d in range(16)]
    prefix=0
    if sig:
        for i in range(4):
            pos=44+23*i
            field(a,16+i,11+pos//64,pos%64,4)
        # High tuple has to be in the finite alphabet. x16..19=a,b,c,d.
        a.rr(0,6,16,17);a.rr(0,6,6,18);a.ri(1,7,6,2);a.rr(0,6,6,7)
        a.ri(1,7,19,1);a.rr(0,7,7,19);a.rr(0,6,6,7);a.li(7,45);a.br(6,7,6,"bad")
    else:
        field(a,20,12,5 if grouped else 37,10);a.li(7,979);a.br(7,20,7,"bad")
    for d,s in enumerate(groups):
        size=(s+3)*(s+2)*(s+1)//6
        if sig:
            a.li(20,prefix);a.li(21,s)
            if d<15:a.li(7,d);a.br(0,19,7,"dReady")
        else:
            a.li(19,d);a.li(21,s)
            if d<15:
                a.li(7,size);a.br(6,20,7,"dReady");a.rr(0,20,20,7,32)
        prefix+=size
    assert prefix==979
    a.label("dReady")
    # For a fixed d, enumerate c,b,a with a+b+c <= s. Start with the
    # (s+1)(s+2)/2 possibilities for c=0. Count the smaller c and b blocks.
    a.ri(0,22,21,1);a.ri(0,23,21,2);a.rr(0,22,22,23,1);a.ri(5,22,22,1)
    if sig:a.li(28,0)
    else:a.li(18,0)
    a.label("cLoop")
    if sig:a.br(0,28,18,"cDone");a.rr(0,20,20,22);a.ri(0,28,28,1)
    else:a.br(6,20,22,"cDone");a.rr(0,20,20,22,32);a.ri(0,18,18,1)
    a.ri(0,23,21,1);a.rr(0,22,22,23,32);a.ri(0,21,21,-1);go(a,"cLoop");a.label("cDone")
    if sig:a.li(28,0)
    else:a.li(17,0)
    a.label("bLoop");a.ri(0,22,21,1)
    if sig:a.br(0,28,17,"bDone");a.rr(0,20,20,22);a.ri(0,28,28,1)
    else:a.br(6,20,22,"bDone");a.rr(0,20,20,22,32);a.ri(0,17,17,1)
    a.ri(0,21,21,-1);go(a,"bLoop");a.label("bDone")
    if sig:a.rr(0,20,20,16)
    else:mov(a,16,20)
    for j in range(4):a.li(24+j,0)
    if grouped:
        # Message 256-window; layer 64-windows. Decode the aligned base of each.
        join(a,11,8 if sig else 0,17,0 if sig else 8)
    else:join(a,11,0,25,0)
    for j in range(4):
        orig=25+23*j;wire=(17+13*j) if grouped else (25+19*j)
        lo=orig+(6 if grouped else 0);width=13 if grouped else 19
        join(a,11,lo if sig else wire,width,wire if sig else lo)
        if not sig:insert(a,16+j,orig+19,4)
    rank_at=69 if grouped else 101;high_at=rank_at+10
    if sig:insert(a,20,rank_at,10)
    join(a,11,117 if sig else high_at,137,high_at if sig else 117)
    for j in range(4):a.emit(S(3,31,24+j,8*j),f"sd output tail word {j}")
    if sig:a.li(5,1);a.li(10,0);a.emit(0x73,"HALT success")
    else:
        # Same initial register file and arena as the parent at its word 1.
        # Neither the embedded data nor its base changes.
        for r in [6,7,*range(11,15),*range(16,28),31]:a.li(r,0)
        a.emit(0x14b7 if grouped else old[0],"parent word 0: lui x9,1");jump(a,1)
    a.label("bad");a.li(5,1);a.li(10,1);a.emit(0x73,"HALT reject")
    a.end();return a

def generate(out,base):
    orig,data=originals();ims={};labels={}
    for folder in (out,base):folder.mkdir(parents=True,exist_ok=True)
    for mode,old in orig.items():
        words=old.copy()
        if mode!="keygen":
            a=adapter(mode,old);site=126 if mode=="sign" else 0
            assert old[site]==(0x73 if mode=="sign" else 0x14b7)
            words[site]=J(0,4*(len(old)-site));words+=a.w
            labels[mode]={k:len(old)+v for k,v in a.labels.items()}
            (out/(mode+".asm")).write_text("".join(f"{i+a.start:4} {w:08x}  {n}\n" for i,(w,n) in enumerate(zip(a.w,a.names,strict=True))))
        for folder,ws in ((base,old),(out,words)):
            bb=struct.pack(f"<{len(ws)}I",*ws)
            (folder/(mode+".code")).write_bytes(bb);(folder/(mode+".data")).write_bytes(data)
        ims[mode]=dict(words=len(words),code_sha256=digest(bb),data_sha256=digest(data),bytes=len(bb)+len(data))
    meta=dict(parent=REV,source_archive_sha256=ARCHIVE_SHA,S=3311,A=sum(x["bytes"] for x in ims.values()),images=ims,labels=labels,official_checker=False)
    (out/"manifest.json").write_text(json.dumps(meta,indent=2)+"\n");return meta
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--out",type=Path,default=ROOT/".cache/joint39-build");p.add_argument("--base",type=Path,default=ROOT/".cache/a39-original")
    args=p.parse_args();print(json.dumps(generate(args.out,args.base)))
