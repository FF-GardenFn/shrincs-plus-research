"""Find deterministic test messages whose first gate hit exercises the two physical sides."""
from hashlib import sha256
from struct import unpack
from tree15 import carry370
def find(sk,children,need):
    out={};wanted=set(need)
    for j in range(128):
        m=sha256(f"Match15 synthetic message {j}".encode()).digest()
        r=int.from_bytes(sha256((2).to_bytes(8,"little")+sk[:16]+m+bytes(8)).digest(),"little")%2**94
        for k in range(1<<20):
            frame=(3).to_bytes(8,"little")+((r+k)%2**94).to_bytes(16,"little")+m+bytes(8)
            w0,w1,w2,w3=unpack("<4Q",sha256(frame).digest())
            x=(w0>>28)|((w1>>51)<<36)
            if x>=416*82014*16500000 or max(w2,w3)>=18446699773109219328:continue
            c,i=divmod(x//16500000,416)
            if c!=carry370(children[0 if i>=224 else 1]):continue
            name="crossed" if 224<=i<256 else "left" if i<224 else "right"
            if name in wanted:
                out[name]=(j,m.hex(),i,k);wanted.remove(name)
            break
        if not wanted:return out
    raise ValueError("synthetic message coverage")
