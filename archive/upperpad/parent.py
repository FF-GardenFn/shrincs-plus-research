"""Extract the three scored #370 images from their public, pinned Lean definitions."""
from pathlib import Path
from hashlib import sha256
import json,re,struct,tarfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
def sh(b):return sha256(b).hexdigest()
def parent():
    pin=json.loads((ROOT/"sources/PROMOTION-2888-370.json").read_bytes());p=ROOT/"sources"/pin["archive"]
    assert sh(p.read_bytes())==pin["archive_sha256"]
    with tarfile.open(p) as t:
        base="shrincs.golf-"+pin["promoted"]+"/submission/ShrincsGolfCandidate/"
        read=lambda name:t.extractfile(base+name).read().decode()
        im=read("Bgs4/Machine/Images.lean");layout=read("Bgs4/Machine/AutoLayout.lean")
        kg=read("CompactKeygenBgs4/Compact.lean");gamma=read("Bgs4/D180GammaData.lean")
    z=re.search(r"def d180GammaPacked : Nat := 0x([a-fA-F0-9]+)",gamma)[1]
    data=int(z,16).to_bytes(2208,"little");ims={}
    for role,tag,src in (("keygen","KG",kg),("sign","SG",im),("verify","VR",im)):
        lit=re.search("def "+role+r"Code : List \(BitVec 32\) := \[(.*?)\n\]",src,re.S)[1]
        ws=[int(x,16) for x in re.findall(r"0x([a-fA-F0-9]+)#32",lit)]
        raw=struct.pack(f"<{len(ws)}I",*ws)
        labels={} if role=="keygen" else {k:int(v,16) for k,v in re.findall(r"def "+tag+r"_PC_(\w+) : BitVec 64 := 0x([a-fA-F0-9]+)#64",layout)}
        ims[role]=(raw,b"" if role=="keygen" else data,labels)
    assert sum(len(code)+len(d) for code,d,_ in ims.values())==pin["claim"]["A"]==20320
    return ims,pin
