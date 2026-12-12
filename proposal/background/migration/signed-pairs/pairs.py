"""Public, deterministic research fixtures. Never use these keys or nonces for money."""
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256, new
from struct import pack

from model import (CS, VERSION, LOCK, SEQUENCE, CUTOFF, DEPTH_MARGIN, SLOTS,
                   SIGN_RATE, ceil4, shape, v)
import offline_migration_bip143_check as ref

SEED = b'migration-pairs/v1'
def h(x): return sha256(x).digest()
def h2(x): return h(h(x))
def u32(n): return pack('<I', n)
def var(x): return CS(len(x)) + x
def stream(label, i, j=0): return h(SEED + var(label) + u32(i) + u32(j))
def draw(label, i, bound):
    lim = (1 << 256) // bound * bound
    j = 0
    while True:
        x = int.from_bytes(stream(label, i, j), 'big')
        if x < lim: return x % bound
        j += 1

# secp256k1. A fixed-generator byte table keeps an offline cohort inexpensive.
P = (1 << 256) - (1 << 32) - 977
ORDER = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
G = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
     0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)
def add(a, b):
    if a is None: return b
    if b is None: return a
    x,y = a; xx,yy = b
    if x == xx:
        if (y + yy) % P == 0: return None
        slope = 3*x*x * pow(2*y, -1, P) % P
    else:
        slope = (yy-y) * pow((xx-x) % P, -1, P) % P
    z = (slope*slope - x - xx) % P
    return z, (slope*(x-z)-y) % P

@lru_cache(maxsize=1)
def table():
    out = []
    base = G
    for _ in range(32):
        row = [None]
        for _ in range(255): row.append(add(row[-1], base))
        out.append(row)
        base = add(row[-1], base)
    return out

def fixed(k):
    # Mixed Jacobian-affine additions, one inversion when returning affine.
    z = 0; x = y = 0
    for row, digit in zip(table(), k.to_bytes(32, 'little')):
        if not digit: continue
        xx, yy = row[digit]
        if not z:
            x,y,z = xx,yy,1
            continue
        zz = z*z % P
        t = (xx*zz - x) % P
        r = (yy*zz*z - y) % P
        assert t  # partial sum < the next nonzero table addend and sum < ORDER
        tt = t*t % P; ttt = tt*t % P; w = x*tt % P
        nx = (r*r - ttt - 2*w) % P
        y = (r*(w-nx)-y*ttt) % P
        x,z = nx,z*t % P
    assert z
    inv = pow(z,-1,P)
    return x*inv**2 % P, y*inv**3 % P

def scalar(i): return 1 + draw(b'public-fixture-secret', i, ORDER-1)

def sign(i, digest, flag):
    # Deterministic nonce from this public fixture secret and the actual message.
    d = scalar(i)
    k = 1 + int.from_bytes(h(b'fixture-nonce' + d.to_bytes(32,'big') + digest),'big') % (ORDER-1)
    r = fixed(k)[0] % ORDER
    s = ((int.from_bytes(digest,'big') + r*d) * pow(k,-1,ORDER)) % ORDER
    assert r and s
    def integer(z):
        b = z.to_bytes((z.bit_length()+7)//8,'big')
        return b'\x02' + var((b'\0' if b[0] >= 128 else b'') + b)
    items = integer(r) + integer(min(s, ORDER-s))
    return b'\x30' + var(items) + bytes([flag])

def verify_sig(pub, digest, sig):
    # Separate double-and-add verifier, used on selected fixtures.
    yy = pow((pub[0]**3 + 7) % P, (P+1)//4, P)
    assert pub[1] in (yy, P-yy) and sig[0] == 48 and sig[1] == len(sig)-3
    lr = sig[3]; r = int.from_bytes(sig[4:4+lr],'big')
    s = int.from_bytes(sig[6+lr:-1],'big'); z = int.from_bytes(digest,'big')
    def mult(k,b):
        acc = None
        while k:
            if k & 1: acc = add(acc,b)
            b=add(b,b); k >>= 1
        return acc
    si = pow(s,-1,ORDER)
    Q = add(mult(z*si % ORDER,G), mult(r*si % ORDER,pub))
    return Q is not None and Q[0] % ORDER == r

TERMS = (var(b'migration-pair/v1') + stream(b'synthetic-chain-id',0)
         + u32(CUTOFF) + u32(DEPTH_MARGIN) + var(b'early-ok/full-value/sponsor-only/PQ-leaf-v1'))
@dataclass(frozen=True)
class Pair:
    i: int
    value: int
    point: bytes
    pkh: bytes
    pub: bytes
    output: bytes
    sig: bytes
    @property
    def code(self): return v.p2pkh_spk(self.pkh)
    @property
    def inp(self): return self.point, self.code, self.value, SEQUENCE
    def digest(self): return ref.digest([self.inp],[self.output],0,VERSION,LOCK)
    def leaf(self):
        return h(b'leaf' + TERMS + self.point + pack('<Q',self.value)
                 + var(v.p2wpkh_spk(self.pkh)) + var(self.code)
                 + u32(VERSION) + u32(LOCK) + u32(SEQUENCE) + u32(0x83)
                 + self.output + var(self.sig) + var(self.pub))

def make_pair(i):
    value = 1_000_000 + draw(b'value-sats', i, 9_000_001)
    pt = fixed(scalar(i))
    pub = bytes([2 + pt[1]%2]) + pt[0].to_bytes(32,'big')
    pkh = new('ripemd160',h(pub)).digest()
    point = stream(b'funding', i) + u32(0)
    leaf = v.push_data(stream(b'PQ-key-size-proxy',i)) + b'\xac'
    out = v.TxOut(value,v.p2mr_single_leaf(leaf)[0]).serialize()
    msg = ref.digest([(point,v.p2pkh_spk(pkh),value,SEQUENCE)],[out],0,VERSION,LOCK)
    sig = sign(i,msg,0x83)
    if i in (0,41,127): assert verify_sig(pt,msg,sig)
    return Pair(i,value,point,pkh,pub,out,sig)

def fixed_messages(coins):
    n = len(coins)
    fee = SIGN_RATE * ceil4(shape(n,'direct')[0])
    each, remainder = divmod(fee,n)
    outs = [pack('<Q',p.value-each-int(j<remainder)) + p.output[8:] for j,p in enumerate(coins)]
    assert sum(p.value for p in coins) - sum(int.from_bytes(o[:8],'little') for o in outs) == fee
    pre = u32(VERSION) + h2(b''.join(p.point for p in coins)) + h2(u32(SEQUENCE)*n)
    suf = h2(b''.join(outs)) + u32(LOCK) + u32(1)
    return [h2(pre+p.point+var(p.code)+pack('<QI',p.value,SEQUENCE)+suf) for p in coins]

EMPTY = h(b'empty/v1')
def tree(leaves):
    assert 0 < len(leaves) <= SLOTS
    levels = [leaves + [EMPTY]*(SLOTS-len(leaves))]
    while len(levels[-1]) > 1:
        a = levels[-1]
        levels.append([h(b'node'+a[j]+a[j+1]) for j in range(0,len(a),2)])
    return levels

def branch(levels, slot):
    return [row[(slot >> level)^1] for level,row in enumerate(levels[:-1])]

def open_root(leaf, slot, proof):
    for sibling in proof:
        leaf = h(b'node' + (sibling+leaf if slot & 1 else leaf+sibling))
        slot >>= 1
    return leaf
