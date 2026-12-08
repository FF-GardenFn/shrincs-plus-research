"""2,822/2,823 ideal programs. Wire regions are emitted and parsed at native widths;
no live words, assembler symbols, or machine splice are used. SHA-256 is a test oracle."""
from dataclasses import dataclass, field
from . import codes, wire
from .codes import H, L, OFFSET, W, T_MSG, M, decode_hmsg, step1_index, unrank_wots
from .trees import (top_heap, public_root, ht_leaf, lower, SearchExhausted, ht_chain,
                    ordered, climb)
from .forest import sign_fts, verify_fts

le = lambda x,n: x.to_bytes(n,"little")
num = lambda b: int.from_bytes(b,"little")


@dataclass(frozen=True)
class Format:
    size: int = 2822

    def __post_init__(self):
        if self.size not in (2822,2823):
            raise ValueError(self.size)

    def searched(self, ly):
        return ly in ((0,1) if self.size==2822 else (0,))

    def rank_params(self, ly):
        if self.size==2823 and ly==3:
            return 419,4286127012070756289282200381174720,42176,2689581
        return codes.V[ly],codes.N[ly],codes.T[ly],codes.MAX_CTR[ly]

    def radices(self):
        return ([self.rank_params(ly)[-1] for ly in range(4)]+[111,209,209,253,
                209 if self.size==2822 else 212,64]+[146]*5+[136]*166)

    def drop_byte(self, merkle_index):
        return any(self.searched(ly) and merkle_index==slot for ly,slot in enumerate((12,21)))


@dataclass
class Parsed:
    r: int
    top: int                     # native quotient q', never the Wide placeholder
    rHt: list = field(default_factory=list)
    auth0: list = field(default_factory=list)
    step1: list = field(default_factory=list)
    chains: list = field(default_factory=list)
    merkle: list = field(default_factory=list)


def encode(f,p):
    c = p.step1+p.chains
    mid = sum((v>>120 & 1)<<i for i,v in enumerate(c))
    ds = p.rHt + [p.top>>96] + [v>>104 for v in p.auth0] + [mid>>128]
    ds += [v>>121 for v in c] + [v>>120 for v in p.merkle]
    small = 0
    for d,b in reversed(list(zip(ds,f.radices(),strict=True))):
        assert 0<=d<b
        small = d+b*small
    mask = (1<<120)-1
    r0 = b''.join(le(v&mask,15) for v in c)
    r0 += b''.join(le(v&mask,15)[int(f.drop_byte(i)):] for i,v in enumerate(p.merkle))
    r1 = le(p.top%(1<<96),12)+b''.join(le(v%(1<<104),13) for v in p.auth0)
    ans = r0+r1+le(p.r,12)+le(mid%(1<<128),16)+le(small,167)
    assert len(ans)==f.size
    return ans


def decode(f,raw):
    if len(raw)!=f.size:
        return None
    n=num(raw[-167:]); ds=[]
    for b in f.radices():
        n,d=divmod(n,b); ds.append(d)
    if n:
        return None
    pos=0
    def get(width):
        nonlocal pos
        v=num(raw[pos:pos+width]); pos+=width
        return v
    c=[get(15) for _ in range(134)]
    m=[]
    for i in range(37):
        hole=int(f.drop_byte(i))
        m.append((get(15-hole)<<(8*hole)) + (ds[144+i]<<120))
    top=get(12)+(ds[4]<<96)
    auth0=[get(13)+(d<<104) for d in ds[5:9]]
    r,mid=get(12),get(16)+(ds[9]<<128)
    assert pos==f.size-167
    c=[v+((mid>>i & 1)<<120)+(ds[10+i]<<121) for i,v in enumerate(c)]
    return Parsed(r,top,ds[:4],auth0,c[:5],c[5:],m)


def rank(f,ly,ans):
    v,n,t,cap=f.rank_params(ly)
    q,r=divmod(ans % (1<<144), n)
    return (r,q%t) if q<123361*t else None


def sign_attempt(f,h,seed,levels,r,gd,tr,counters):
    pair,sg,edges,bgs_path=sign_fts(h,seed,gd)
    y=levels[8][(gd.ht[3]>>8)^1]
    p=Parsed(r,y//T_MSG//161,step1=[sg],chains=edges,merkle=bgs_path)
    for ly,lf in enumerate(gd.ht):
        tree=gd.pos>>(H[ly]+OFFSET[ly])
        v,_,t,cap=f.rank_params(ly)
        sib=levels[0][lf^1] if ly==3 else ht_leaf(h,seed,ly,tree,lf^1)[0]
        q,res=divmod(sib,t)
        for ctr in range(cap):
            rc=rank(f,ly,h(wire.hwots(ly,tree,lf,ctr,*pair)))
            if rc is not None and rc[1]==res:
                break
        else:
            counters.append(cap)
            return None,ly
        counters.append(ctr+1)
        ds=unrank_wots(ly,rc[0],v)
        if ly==3:
            _,mids=ht_leaf(h,seed,ly,tree,lf,ds,skip=True)
            path=[levels[k][(lf>>k)^1] for k in range(1,8)]
        else:
            pair,path,mids,win=lower(h,seed,ly,tree,lf,ds,sib,f.searched(ly))
            tr.append((ly,lf,win))
            path=path[1:]
        p.rHt.append(ctr); p.auth0.append(q); p.step1.append(mids.pop(step1_index(ly,ds)))
        p.chains.extend(mids); p.merkle.extend(path)
    return encode(f,p),None


def sign(f,sk,msg,h,trace):
    seed=num(sk[16:])
    try:
        levels,trace["top"]=top_heap(h,seed)
        targets=tuple(y%T_MSG for y in reversed(levels[8]))
        salt=h(wire.message_frame(2,num(sk[:16]),msg)) % (1<<96)
        bad3,bad2=set(),set(); fails=0
        for draw in range(1<<26):
            r=(salt+draw)%(1<<96)
            gd=decode_hmsg(h(wire.message_frame(3,r,msg)),targets)
            if gd is None or gd.ht[3] in bad3 or tuple(gd.ht[2:]) in bad2:
                continue
            tr=[]; counters=[]
            sig,fail=sign_attempt(f,h,seed,levels,r,gd,tr,counters)
            trace.setdefault("counter_draws",[]).append(counters)
            trace.setdefault("attempts",[]).append((draw,gd.ht,tr,fail))
            if sig is not None:
                return sig
            if fail==3: bad3.add(gd.ht[3])
            if fail==2: bad2.add(tuple(gd.ht[2:]))
            fails+=1
            if fails==20: break
    except SearchExhausted:
        pass
    return None


def verify(f,pk,msg,sig,h):
    p=decode(f,sig)
    if p is None: return False
    gd=decode_hmsg(h(wire.message_frame(3,p.r,msg)))
    if gd is None: return False
    pair=verify_fts(h,gd,p)
    for ly,lf in enumerate(gd.ht):
        addr=gd.pos>>(H[ly]+OFFSET[ly])
        rc=rank(f,ly,h(wire.hwots(ly,addr,lf,p.rHt[ly],*pair)))
        if rc is None: return False
        v,_,t,_=f.rank_params(ly)
        a0=t*p.auth0[ly]+rc[1]
        if a0>=M: return False
        ds=unrank_wots(ly,rc[0],v)
        off=(46,67,88,108)[ly]
        mids=p.chains[off:off+L[ly]-1]
        mids.insert(step1_index(ly,ds),p.step1[ly+1])
        ends=[ht_chain(h,ly,addr,lf,i,W[ly]-1-d,W[ly]-1,n) for i,(d,n) in enumerate(zip(ds,mids))]
        leaf=wire.merkle(h(wire.wots_leaf(ly,addr,lf,ends)))
        k,off=H[ly]-1,(4,13,22,30)[ly]
        x=climb(h,ly,addr,lf,leaf,[a0]+p.merkle[off:off+k-1])
        if ly==3:
            y=(161*p.top+22*(x-gd.carry)%161)*T_MSG+gd.carry
            if y>=M: return False
        else:
            y=p.merkle[off+k-1]
            if f.searched(ly): y+=x%256
        pair=ordered(lf>>k,x,y)
    return public_root(h,pair)==pk
