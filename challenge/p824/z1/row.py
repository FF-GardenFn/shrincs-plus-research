"""Build switch and rank alphabet. Lists/tuples and all external byte fields are little endian."""
from dataclasses import dataclass
from functools import lru_cache

H, N, W, L = (10,10,9,9), (992,992,512,416), (43,43,53,43), (22,22,21,22)
OFF = (0,10,20,29)
M, TMSG, HIT, TRIALS = 136 << 120, 128500, 123361, 32768
U64, U128 = 2**64-1, 2**128-1

@lru_cache(None)
def count(w, k, s, c):
    """Exactly c occurrences of w-2, sum s. Sliding-window digit recurrence."""
    if c < 0 or s < 0 or s > k*(w-1): return 0
    if k == 0: return int(s == c == 0)
    b = w-2
    return (sum(count(w,k-1,s-d,c) for d in range(min(w,s+1)) if d != b)
            + count(w,k-1,s-b,c-1))

def cumulative(w, length, v):
    """C[2s], C[2s+1], C[2s+2]: split masses for c_left=0,1."""
    h = length//2
    a = [0]
    for s in range(v+1):
        r0,r1 = (count(w,length-h,v-s,c) for c in (0,1))
        a.append(a[-1]+count(w,h,s,0)*(r0+r1))
        a.append(a[-1]+count(w,h,s,1)*r0)
    return a

@dataclass(frozen=True)
class Row:
    fallback: bool = False
    @property
    def searched(self): return (0,3) if self.fallback else (0,1,3)
    @property
    def v(self): return (418,418,471,418)
    @property
    def ranks(self): return tuple(rank_count(w,l,v) for w,l,v in zip(W,L,self.v))
    @property
    def carry(self): return tuple(M//n for n in self.ranks)
    @property
    def caps(self): return (680443,680443,733984,2721772)
    @property
    def rad(self):
        return (*self.caps,111,*((M-1)//(t<<104)+1 for t in self.carry),64,
                *((146,)*5),*((136,)*166))
    @property
    def holes(self): return tuple({0:2190,1:2325,3:2565}[i] for i in self.searched)
    @property
    def size(self): return 2825-len(self.holes)

@lru_cache(None)
def rank_count(w,l,v):
    return sum(count(w,l,v,c) for c in (0,1))

MAIN, FALLBACK = Row(), Row(True)
