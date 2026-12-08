"""Recover the exact program words and selector data from the promoted #356 source."""
import hashlib
import json
import re
import struct
import tarfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
REV="1dd11c4f7cc45772b12d2c726e4c3ba47309a5c0"
PIN="3288044a3f3051b7f89efc1500b7b9622464400b95d0422a4c5decb99e44ac5f"
def sha(b):return hashlib.sha256(b).hexdigest()

def load():
    pin=json.loads((ROOT/"sources/PROMOTION-2890-356.json").read_bytes())
    archive=ROOT/"sources"/pin["archive"]
    assert REV==pin["promoted"] and sha(archive.read_bytes())==PIN==pin["archive_sha256"]
    base=f"shrincs.golf-{REV}/submission/ShrincsGolfCandidate/Bgs4/"
    with tarfile.open(archive) as t:
        def src(f):return t.extractfile(base+f).read().decode()
        image,layout,selector=map(src,("Machine/Images.lean","Machine/AutoLayout.lean","D180Sel.lean"))
    chunks=[]
    for i in range(6):
        body=re.search(r"def d180SelData"+str(i)+r" : List Byte := \[(.*?)\]",selector,re.S)
        chunks.append(bytes(int(x,16) for x in re.findall(r"0x([a-fA-F0-9]+)#8",body[1])))
    data=b"".join(chunks)
    assert len(data)==10704 and sha(data)=="0524c4f80144ef5ceb4f8f60ba4194699ed1abfe70a00261157fea4aac7790a4"
    assert (HERE.parent/"full/d180-select.bin").read_bytes()==data
    assert "SEL_BASE : Word := 0xffd630#64" in image and 2**24-len(data)==0xffd630
    ims={}
    for role,k in (("keygen","KG"),("sign","SG"),("verify","VR")):
        words=re.search(r"def "+role+r"Code : List \(BitVec 32\) := \[(.*?)\n\]",image,re.S)[1]
        w=[int(x,16) for x in re.findall(r"0x([a-fA-F0-9]+)#32",words)]
        raw=struct.pack(f"<{len(w)}I",*w)
        labs={name:int(v,16) for name,v in re.findall(r"def "+k+r"_PC_(\w+) : BitVec 64 := 0x([a-fA-F0-9]+)#64",layout)}
        ims[role]=(raw,b"" if role=="keygen" else data,labs)
    assert sum(len(c)+len(d) for c,d,_ in ims.values())==pin["claim"]["A"]==35664
    return ims
