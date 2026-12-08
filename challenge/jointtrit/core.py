"""Build the expanded-wire cryptographic core from the exact promoted #269 image."""
import hashlib
import json
from pathlib import Path
import re
import struct
import tarfile

from wire import L, TARGET, W

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PARENT_W = (55, 43, 66, 46)
PARENT_SUM = (670, 507, 764, 591)
PROFILES = {
    'sign': ((738, 742, 753, 764), (772, 776, 787, 798), 834),
    'verify': ((721, 722, 733, 744), (752, 755, 766, 777), 811),
}
def imm(rd, rs, v):
    assert -2048 <= v < 2048
    return ((v & 4095) << 20) | (rs << 15) | (rd << 7) | 0x13

def const(rd, v):
    """Fixed eleven-word signed-base-4096 expansion, as used in the pinned image."""
    ds = []
    for _ in range(5):
        lo = (v + 2048) % 4096 - 2048
        v = (v - lo) // 4096
        ds.append(lo)
    out = [imm(rd, 0, v)]
    for lo in reversed(ds):
        out.extend([(12 << 20) | (rd << 15) | (1 << 12) | (rd << 7) | 0x13,
                    imm(rd, rd, lo)])
    return out

def make(d):
    lock = json.loads((ROOT/'sources/PROMOTION-2935-269.json').read_text())
    ar = ROOT/'sources'/lock['archive']
    assert hashlib.sha256(ar.read_bytes()).hexdigest() == lock['archive_sha256']
    with tarfile.open(ar) as t:
        src = t.extractfile(next(m for m in t if m.name.endswith('/V3/Images.lean'))).read().decode()
    d.mkdir(parents=True, exist_ok=True)
    for role, count in [('keygen',91), ('sign',1255), ('verify',1074)]:
        s = src.split(f'def {role}Code : List (BitVec 32) := [',1)[1].split(']',1)[0]
        a = [int(w,16) for w in re.findall(r'0x([0-9a-f]{8})#32',s)]
        assert len(a) == count
        def replace(pos, old, new):
            assert len(old) == len(new) and a[pos:pos+len(old)] == old, (role, pos)
            a[pos:pos+len(old)] = new
        if role in PROFILES:
            layer1, layer2, last = PROFILES[role]
            for i,(base, lo, hi, target) in enumerate((layer1, layer2), start=1):
                replace(base, [imm(19,0,PARENT_W[i])], [imm(19,0,W[i])])
                for rd, at, n in [(23,lo,L[i]//2), (24,hi,L[i]-L[i]//2)]:
                    replace(at, const(rd,PARENT_W[i]**n), const(rd,W[i]**n))
                replace(target,[imm(25,0,PARENT_SUM[i])],[imm(25,0,TARGET[i])])
            replace(last,[imm(25,0,PARENT_SUM[3])],[imm(25,0,TARGET[3])])
        (d/(role+'.code')).write_bytes(struct.pack('<'+'I'*len(a),*a))
        (d/(role+'.data')).write_bytes(b'')
    return d

if __name__ == '__main__':
    make(ROOT/'.cache/jointtrit-core/images')
