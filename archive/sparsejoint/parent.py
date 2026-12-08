"""Read and authenticate #270's original images, including its promoted 79-word keygen."""
import json,re,struct,tarfile
from hashlib import sha256
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent
A=ROOT/'sources/golf-6394262.tar.gz';PIN='1bc5685d100c9f9efb95a38160bed445052c119912ee56a4807161e00f74fd74'
REV='6394262f4cd9908f0afb84242d07cefb11f222b9'
def sha(b):return sha256(b).hexdigest()
def source(t,name):return t.extractfile(next(m for m in t if m.name.endswith('/'+name))).read().decode()
def get_images():
    assert sha(A.read_bytes())==PIN
    with tarfile.open(A) as t:
        old=source(t,'Sparse2928/Proof/Sparse2928Images.lean');new=source(t,'CompactKeygen2928/Compact.lean')
    def words(s,pat):
        hits=re.findall(pat,s,flags=re.S)
        return [int(v,16) for h in hits for v in re.findall(r'0x([0-9a-fA-F]+)',h)]
    res={}
    for role,size in [('keygen',316),('sign',8496),('verify',6432)]:
        if role=='keygen':
            w=words(new,r'def keygenCode : List \(BitVec 32\) := \[(.*?)\]');d=b''
        else:
            w=words(old,rf'def {role}Code_part\d+ : List \(BitVec 32\) := \[(.*?)\]')
            d=bytes(words(old,rf'def {role}Data_part\d+ : List \(Byte\) := \[(.*?)\]'))
        b=struct.pack('<%dI'%len(w),*w);assert len(b)+len(d)==size
        res[role]=b,d
    return res
def save(d,ims):
    d.mkdir(exist_ok=True,parents=True)
    for r,(b,c) in ims.items():
        (d/(r+'.code')).write_bytes(b);(d/(r+'.data')).write_bytes(c)
    return d
