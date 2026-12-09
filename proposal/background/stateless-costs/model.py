"""SHA-256 compression ledger. Work units, not hash calls or wall time."""
from dataclasses import dataclass
from functools import lru_cache
from fractions import Fraction
from math import comb, expm1, exp, log1p, log2, ceil

N = 16
LIFE = 1 << 40
SEC = 128
BASE = 1707229
U = 1 << SEC


def divup(x, y):
    return (x+y-1)//y


def blocks(payload):
    return divup(payload+9, 64)


def bind(n):
    # Public-seed midstate already available, then a 22-byte address.
    return blocks(22+16*n)


# 32-byte input, plus foreign root and context header. Cached HMAC key pads.
MSG = 2 + 16 + 32
PR = blocks(16+MSG) + blocks(32)
HM = blocks(3*16+MSG) + blocks(2*16+32+4)


@lru_cache(None)
def digits(b):
    """Exact sum law for SHRINCS.base_2b, including the last zero-padded digit."""
    w = 1 << b
    n, r = divmod(128, b)
    dist = [1]
    for _ in range(n):
        high = len(dist)+w-1
        s, row = 0, []
        for j in range(high):
            s += (dist[j] if j < len(dist) else 0) - (dist[j-w] if j >= w else 0)
            row.append(s)
        dist = row
    if r:
        step = 1 << (b-r)
        row = [0]*(len(dist)+w-step)
        for d in range(0,w,step):
            for i,x in enumerate(dist):
                row[i+d] += x
        dist = row
    assert sum(dist) == U
    return dist


@dataclass(frozen=True)
class OTS:
    name: str
    w: int
    l: int
    vmin: int
    vmax: int
    vmean: float                 # chain steps only; the rest of the top reconstruction is separate
    gate_v: int = 0              # compression count at verify for one gate
    draws: float = 0.0           # compression count at sign for one gate
    counter: int = 0             # bytes
    carry: int = 0               # bits supplied by a successful search
    radix: int = 0               # exact counter cap if mixed-radix packed

    @property
    def leaf(self):
        return self.l*self.w + bind(self.l)  # one PRF and w-1 steps per chain


def tw(b):
    w = 1 << b
    m = divup(128,b)
    n = m + divup((m*(w-1)).bit_length(),b)
    rem, num = [], 0
    for s,cnt in enumerate(digits(b)):
        if not cnt:
            continue
        c = m*(w-1)-s
        dig = s
        while c:
            dig += c % w
            c //= w
        v = n*(w-1)-dig
        rem.append(v)
        num += cnt*v
    return OTS('T'+str(b),w,n,min(rem),max(rem),num/U)


def cplus(b,offset=0):
    w = 1 << b
    n = divup(128,b)
    dist = digits(b)
    target = len(dist)//2 + offset  # positive offsets reduce verifier work
    if target>=len(dist):
        return None
    v = n*(w-1)-target
    p = dist[target]/U
    # Two counter bytes as in the proposal. Exclude if lifetime failure > 2^-128
    # by the union bound, allowing even 10 gates/signature.
    if 65536*log1p(-p) + (128+40+log2(10))*0.6931471805599453 > 0:
        return None
    return OTS('C'+str(b)+(f'+{offset}' if offset else ''),w,n,v,v,v,1,1/p,2)


@lru_cache(None)
def count(l,w,v):
    """[x^v](1+...+x^(w-1))^l, exact inclusion-exclusion."""
    return sum((-1)**j*comb(l,j)*comb(v-w*j+l-1,l-1)
               for j in range(min(l,v//w)+1))


def ranks(l,w,j,packed):
    """Cheapest verify sum on the lower half with at least 2^j available ranks."""
    target = 1 << j
    hi = l*(w-1)//2
    if count(l,w,hi) < target:
        return None
    lo = 0
    while lo < hi:
        m = (lo+hi)//2
        if count(l,w,m) >= target:
            hi = m
        else:
            lo = m+1
    c = count(l,w,lo)
    if c >= U:
        return OTS(f'R{l}/{w}/{lo}',w,l,lo,lo,lo)
    carry = (U//c).bit_length()-1 if packed else 0
    # Gate on X < 2^carry*c, label X//c, rank X%c; one word/target/rank.
    # At most 10 gates x LIFE; conservative geometric tail via exp(-p*cap).
    cap_bits = (divup(120*U,c)-1).bit_length()  # 120 > ln(2)*(128+40+log2(10))
    ctr = max(2,divup(cap_bits,8))
    return OTS(f'G{l}/{w}/{lo}',w,l,lo,lo,lo,1,U/c,ctr,carry,
               divup(120*U,c) if packed else 0)


# SPHINCS+ (2019), FORS interleaved target-subset resilience (ITSR).
# R is the number of prior requests at the address of an independent target.
@lru_cache(None)
def moment(h,k):
    # E[R^k] <= sum_j S(k,j) (q/2^h)^j, since (q)_j <= q^j.
    row = [1]
    for _ in range(k):
        row = [0]+[row[i-1]+i*(row[i] if i<len(row) else 0)
                   for i in range(1,len(row)+1)]
    m = max(0,(h-40)*k)
    num = sum(s << (m+(40-h)*j) for j,s in enumerate(row) if s)
    return num, m


def gate_needed(h,a,k):
    num, shift = moment(h,k)
    # E[(1-(1-2^-a)^R)^k] <= E[R^k]/2^(a*k).
    return max(0, SEC+(num-1).bit_length()-shift-a*k)


def exact_itsr(h,a,k):
    """For calibration only. Tail bounded by next binomial mass/(1-next ratio)."""
    pm = exp(LIFE*log1p(-2.0**-h))
    p = 0
    for i in range(1,257):
        pm *= (LIFE-i+1)/(i*((1<<h)-1))
        p += pm*(-expm1(i*log1p(-2.0**-a)))**k
        if i>8 and pm<2**-240 and (LIFE-i)/((i+1)*((1<<h)-1)) < .5:
            return -log2(p), 2*pm
    raise ValueError('tail not negligible')


@dataclass(frozen=True)
class Forest:
    name: str
    count: int                   # transmitted 16-byte values
    verify: int                  # excluding H_msg
    build: int                   # including formation of the root
    trials: float = 1.0          # independent H_msg evaluations/signature


def fors(a,k,g=0):
    return Forest(f'{a}/{k}/{g}', k*(1+a), k*(1+a)+bind(k),
                  k*(3*(1<<a)-1)+bind(k), float(1<<g))


def treepart(o,d,hp):
    leaf, tips = o.leaf, bind(o.l)
    kg = (1<<hp)*(leaf+1)-1
    ctr_bits = (o.radix**d-1).bit_length() if o.radix else 8*d*o.counter
    sigbits = d*(128*(o.l+hp)-o.carry)+ctr_bits
    v = d*(o.vmax+tips+hp+o.gate_v)
    # Generate all sibling subtrees. Lower levels complete the selected chains;
    # the top does not. Candidate digest on each layer is retained on success.
    s = d*(kg+o.draws)-(o.vmean+tips+hp)
    return divup(sigbits,8), v, s, kg


def totals(o,d,hp,f):
    b,v,s,kg = treepart(o,d,hp)
    return 17+16*f.count+b, HM+f.verify+v, PR+HM*f.trials+f.build+s, kg


def calibration():
    from pathlib import Path
    import re
    spec=(Path(__file__).resolve().parents[2]/'spec/SHRINCS.md').read_text()
    def parameter(name):
        return int(re.search(r'CONST START '+name+r' -->(\d+)<!-- CONST END',spec)[1])
    d,hp,a,k=map(parameter,('SPHX_LAYER_COUNT','SPHX_XMSS_HEIGHT','SPHX_FORS_HEIGHT','SPHX_FORS_COUNT'))
    o = tw(parameter('WOTS_TW_CHAIN_BITS'))
    f = fors(a,k)
    size,v,s,kg = totals(o,d,hp,f)
    vmin = v-d*(o.vmax-o.vmin)
    bits,tail = exact_itsr(d*hp,a,k)
    num,sh = moment(d*hp,k)
    b0 = a*k+sh-log2(num)
    assert (size,vmin,v,round(s),kg)==(5777,467,2792,1707229,292351)
    assert kg+(32*(cplus(4).leaf+1)-1)==309054
    assert gate_needed(d*hp,a,k)==0 and min(128,bits)==128
    print(f'CHECKED baseline bytes={size}; V={vmin}..{v}; mean={s:.6f} -> {s:,.0f}; stateless KG={kg}')
    print(f'CHECKED V/B={v/size:.9f}; T={bind(o.l)}; T_k={bind(k)}; FORS build={f.build}; H_msg={HM}; PRF_msg={PR}')
    print(f'CHECKED WOTS chains={o.l}; suffix min/mean/max={o.vmin}/{o.vmean:.9f}/{o.vmax}; leaf={o.leaf}')
    print(f'CHECKED ITSR={bits:.6f} bits (omitted probability < {tail:.2e}); conservative screen={b0:.6f} bits')
    print('CHECKED work-factor target: min(128,ITSR) = 128 classical; category-1 target 64 quantum (specification, not a QROM bound).')


if __name__ == '__main__':
    calibration()
