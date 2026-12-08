"""z1 reference. H takes frame bytes, returns 32 bytes. No hash caching; every call counts.
keygen(H, sk) -> bytes | None; sign(H, sk, msg) -> bytes | None; verify(H, pk, msg, sig) -> bool.
Run python3 work/reference.py for a deterministic end-to-end vector and boundary tests.
"""
from bisect import bisect_right
from functools import lru_cache
from hashlib import sha256
from itertools import product
if __package__:
    from .row import H as HEIGHT, N, W, L, OFF, M, TMSG, HIT, TRIALS, U64, U128, MAIN, FALLBACK, cumulative, count
else:
    from row import H as HEIGHT, N, W, L, OFF, M, TMSG, HIT, TRIALS, U64, U128, MAIN, FALLBACK, cumulative, count

def le(x,n): return x.to_bytes(n,'little')
def num(b): return int.from_bytes(b,'little')
def mask(k): return (1<<k)-1

def call(h,b):
    v=h(b)
    if not isinstance(v,bytes) or len(v)!=32: raise ValueError('H must return 32 bytes')
    return num(v)
def circuit(h,k,ly,addr,i,j,st,ns):
    hdr=k<<8 | ly<<12 | i<<16 | j<<28 | st<<33 | sum((x>>128)<<p for p,x in enumerate(ns))<<40
    b=le(hdr,8)+le(addr,8)+b''.join(le(x&U128,16) for x in ns)
    return call(h,b.ljust(384 if k==1 else 64,b'\0'))
def prf(h,seed,bgs,ly,addr,i,j):
    return call(h,le(1 | bgs<<8 | ly<<12 | i<<16 | j<<28,8)+le(addr,8)+seed+bytes(32))
def msgq(h,tag,r,msg):
    return call(h,le(tag,8)+r.ljust(16,b'\0')+msg+bytes(8))
def wotsq(h,ly,tr,lf,ctr,pair):
    x,y=pair
    hdr=4 | ly<<8 | lf<<12 | ctr<<24 | (x>>128)<<48 | (y>>128)<<49
    return call(h,le(hdr,8)+le(tr,8)+le(x&U128,16)+le(y&U128,16)+bytes(16))
def red(a,lo=121,hi=136): return (a&mask(lo))+(((a>>128)&U64)%hi<<lo)
def join(h,ly,tr,k,i,x,y): return red(circuit(h,2,ly,tr,i,k,0,(x,y)),120)
def order(i,x,y): return (y,x) if i&1 else (x,y)

def message(a):
    w0,w1,w2,w3=((a>>(64*i))&U64 for i in range(4))
    v=w1>>10; base=31*31*13*402*171; nm=212**5; q2=2**64//nm
    g=(v//base)*q2+w2//nm
    if v>=2**54//base*base or max(w2,w3)>=q2*nm or g>=((2**54//base)*q2//TMSG)*TMSG: return None
    hi=v%12493; rk=v%base//12493
    lf=[32*(hi%31)+(w0&31),32*(hi//31%31)+(w0>>5&31),w0>>10&511,32*(hi//961)+(w0>>19&31)]
    pos=sum(x<<s for x,s in zip(lf,OFF))
    leaves=[w0>>(28+4*i)&15 for i in range(9)]+[w1&15,w1>>4&15,w1>>8&3]
    owners=[w0>>24&15]
    for i in leaves[:-1]: owners.append((owners[-1]%16)*16+i)
    ranks=[rk%402]+[wi//212**j%212 for wi in (w2,w3) for j in range(5)]+[rk//402]
    return pos,lf,owners,leaves,ranks,g%TMSG

@lru_cache(None)
def bgswords(ri):
    caps,total=shape(ri)
    return [d for d in product(*(range(v+1) for v in caps)) if sum(d)==total]
def shape(i): return ((7,9,10,10),12) if i==0 else ((10,16,20),21) if i==11 else ((7,8,8,4),10)

def bgs(h,gd,seed=None,opening=None):
    """Build all owner roots, or follow just the opened path in verifier mode."""
    pos,_,ow,lf,rks,_=gd
    signing=opening is None; child=0; roots=[]; edges=[None]*12; guard=0
    if not signing: guard,flat,auth=opening
    for i in reversed(range(12)):
        ds=bgswords(i)[rks[i]]; caps,_=shape(i); depth=2 if i==11 else 4
        new=[]
        for o in range(16 if i==0 else 256) if signing else (ow[i],):
            a=pos+(o<<48); idx=lf[i]; save=[0]*depth
            def chain(x,d,j,start,end):
                for st in range(start,end):
                    x=red(circuit(h,3,i,a,j,d,st,(x,)),hi=146 if (i,d,st)==(11,2,0) else 136)
                return x
            if i==11:
                cur=[]
                if signing:
                    for p in range(2):
                        v=prf(h,seed,1,i,a,p,0)
                        for j,x in enumerate((v&U128,v>>128),2*p):
                            s=caps[2]-ds[2] if (o,j)==(ow[i],idx) else 0
                            x=chain(x,2,j,0,s)
                            if (o,j)==(ow[i],idx): guard=x
                            cur.append(chain(x,2,j,s,caps[2]))
                else: child=chain(guard,2,idx,caps[2]-ds[2],caps[2])
            elif signing: cur=[red(circuit(h,4,i,a,j,0,0,(0,roots[o%16*16+j]))) for j in range(16)]
            else: child=red(circuit(h,4,i,a,idx,0,0,(0,child)))
            for d in reversed(range(depth)):
                def merge(j,p): return red(circuit(h,5,i,a,j,d,0,p),120 if (i,d)==(0,0) else 121)
                if signing:
                    for j,x in enumerate(cur):
                        s=caps[d]-ds[d] if (o,j)==(ow[i],idx^1) else 0
                        x=chain(x,d,j,0,s)
                        if (o,j)==(ow[i],idx^1): save[d]=x
                        cur[j]=chain(x,d,j,s,caps[d])
                    cur=[merge(j//2,cur[j:j+2]) for j in range(0,len(cur),2)]
                else:
                    child=chain(child,d,idx,0,caps[d])
                    sib=chain(flat[4*i+d],d,idx^1,caps[d]-ds[d],caps[d])
                    child=merge(idx//2,order(idx,child,sib))
                idx//=2
            if signing:
                new.append(cur[0])
                if o==ow[i]: edges[i]=save
        roots=new
    idx=ow[0]
    if signing: auth=[]
    for k in range(3):
        def merge(j,p): return red(circuit(h,6,0,pos,j,k,0,p),120)
        if signing:
            auth.append(roots[idx^1]); roots=[merge(j//2,roots[j:j+2]) for j in range(0,len(roots),2)]
        else: child=merge(idx//2,order(idx,child,auth[k]))
        idx//=2
    if signing: return tuple(roots),guard,sum(edges,[]),auth+[roots[idx^1]]
    return order(idx,child,auth[3])

@lru_cache(None)
def split_table(w,l,v): return cumulative(w,l,v)
def digits(row,i,r):
    w,l,v=W[i],L[i],row.v[i]; tab=split_table(w,l,v)
    k=bisect_right(tab,r)-1; s,c=divmod(k,2); b=w-2
    def ways(n,t,quota,exact):
        return count(w,n,t,quota)+(count(w,n,t,0) if quota==1 and not exact else 0)
    def half(n,t,quota,exact,ix):
        out=[]
        while n:
            n-=1
            for d in range(min(t,w-1)+1):
                q=quota-int(d==b); size=ways(n,t-d,q,exact) if q>=0 else 0
                if ix<size: break
                ix-=size
            else: raise AssertionError('rank outside half')
            out.append(d); t-=d; quota=q
        return out
    n=l//2; left,right=divmod(r-tab[k],ways(l-n,v-s,1-c,False))
    return half(n,s,c,True,left)+half(l-n,v-s,1-c,False,right)
def carry(row,i,a):
    n=row.ranks[i]; t=row.carry[i]; x=a&mask(144)
    return (x%n,x//n%t) if x<HIT*t*n else (None,None)
def chain(h,ly,tr,lf,c,x,start,end):
    for st in range(start,end): x=red(circuit(h,0,ly,tr,lf,c,st,(x,)),hi=146 if st==0 else 136)
    return x
def leaf(h,seed,i,tr,lf,ds=None,skip=False):
    ends=[]; mids=[]
    for p in range(1 if lf>=N[i] else (L[i]+1)//2):
        a=prf(h,seed,0,i,tr,lf,p)
        for c,x in enumerate((a&U128,a>>128),2*p):
            if lf>=N[i]: ends.append(x); continue
            if c>=L[i]: break
            pre=W[i]-1-ds[c] if ds is not None else 0
            x=chain(h,i,tr,lf,c,x,0,pre)
            if ds is not None: mids.append(x)
            if not skip: ends.append(chain(h,i,tr,lf,c,x,pre,W[i]-1))
    return (None if skip else red(circuit(h,1,i,tr,lf,0,0,ends),120)),mids

class PadMiss(Exception): pass
def freeze(h,row,i,tr,nodes):
    """nodes[k,j] is a height/index lookup. Mutate precisely the stopped spine."""
    if i not in row.searched: return None
    k0,m=(6,161) if i==3 else (5,256); last=HEIGHT[i]-1
    j=(1<<(HEIGHT[i]-k0))-1; d=nodes[k0,j]; left=nodes[last,0]
    if nodes[last,1]%m==left%m: return 0
    for t in range(1,TRIALS):
        ix=j; x=d^t; patch={(k0,ix):x}
        for k in range(k0,last):
            x=join(h,i,tr,k,ix//2,nodes[k,ix-1],x); ix//=2; patch[k+1,ix]=x
        if x%m==left%m: nodes.update(patch); return t
    raise PadMiss

def top(h,sk,row,log=None):
    ns={(0,j):leaf(h,sk[16:],3,0,j)[0] for j in range(512)}
    for k in range(8):
        for j in range(256>>k): ns[k+1,j]=join(h,3,0,k,j,ns[k,2*j],ns[k,2*j+1])
    t=freeze(h,row,3,0,ns)
    if log is not None: log.append((3,0,t))
    return ns

def keygen(h,sk,row=MAIN):
    if len(sk)!=32: raise ValueError('secret key length')
    try: ns=top(h,sk,row)
    except PadMiss: return None
    return le(circuit(h,2,3,0,0,8,0,(ns[8,0],ns[8,1]))&U128,16)

def encode_normalized(row,s):
    r,ct,qp,ar,cl,me=s
    mid=sum((x>>120&1)<<i for i,x in enumerate(cl))
    ds=[*ct,qp>>96,*(a>>104 for a in ar),mid>>128,*(x>>121 for x in cl),*(x>>120 for x in me)]
    z=0
    for d,b in reversed(list(zip(ds,row.rad))):
        assert 0<=d<b
        z=d+b*z
    wide=(b''.join(le(x&mask(120),15) for x in cl+me)+le((qp&mask(96))<<8,13)+
          b''.join(le(a&mask(104),13) for a in ar)+le(r,12)+le(mid&U128,16)+le(z,167))
    return bytes(x for i,x in enumerate(wide) if i not in row.holes)

def strip_encode(row,s):
    r,ct,q,ar,cl,me=s
    return encode_normalized(row,(r,ct,q//161,ar,cl,me))

def decode(row,bs):
    if len(bs)!=row.size: return None
    a=iter(bs); wide=bytes(0 if i in row.holes else next(a) for i in range(2825))
    rd=lambda o,n:num(wide[o:o+n])
    z=rd(2658,167); ds=[]
    for b in row.rad: z,d=divmod(z,b); ds.append(d)
    if z: return None
    mid=rd(2642,16)+(ds[9]<<128)
    cl=[rd(15*i,15)+((mid>>i&1)<<120)+(ds[10+i]<<121) for i in range(134)]
    me=[rd(15*(134+j),15)+(ds[144+j]<<120) for j in range(37)]
    return (rd(2630,12),ds[:4],rd(2566,12)+(ds[4]<<96),
            [rd(2578+13*i,13)+(ds[5+i]<<104) for i in range(4)],cl,me)

def sign(h,sk,msg,row=MAIN,opening=None):
    if len(sk)!=32 or len(msg)!=32: raise ValueError('input length')
    log=[] if opening is not None else None
    try: ns=top(h,sk,row,log)
    except PadMiss: return None
    seed=sk[16:]; r0=msgq(h,2,sk[:16],msg)&mask(96); b3=set(); b2=set(); rejected=0
    for trial in range(2**26):
        r=(r0+trial)&mask(96); gd=message(msgq(h,3,le(r,12),msg))
        if gd is None: continue
        pos,ls,*_=gd; opp=ns[8,(ls[3]>>8)^1]; q,rem=divmod(opp,TMSG)
        if gd[-1]!=rem or ls[3] in b3 or (ls[3],ls[2]) in b2: continue
        pair,g,chs,mer=bgs(h,gd,seed); step=[g]; ct=[]; ar=[]
        for i,lf in enumerate(ls):
            tr=pos>>(OFF[i]+HEIGHT[i]); kmax=HEIGHT[i]-1; sib=lf^1
            a0=ns[0,sib] if i==3 else leaf(h,seed,i,tr,sib)[0]
            aq,tgt=divmod(a0,row.carry[i])
            for ctr in range(row.caps[i]):
                rank,c=carry(row,i,wotsq(h,i,tr,lf,ctr,pair))
                if c==tgt: break
            else:
                if i==3: b3.add(lf)
                if i==2: b2.add((ls[3],ls[2]))
                rejected+=1
                if rejected>19: return None
                break
            ds=digits(row,i,rank); ct.append(ctr); ar.append(aq)
            if i==3:
                _,mids=leaf(h,seed,i,tr,lf,ds,True); nodes=ns
            else:
                nodes={}; mids=[]
                def subtree(k,j):
                    if k: x=join(h,i,tr,k-1,j,subtree(k-1,2*j),subtree(k-1,2*j+1))
                    elif j==sib: x=a0
                    else:
                        x,m=leaf(h,seed,i,tr,j,ds if j==lf else None)
                        if j==lf: mids.extend(m)
                    nodes[k,j]=x; return x
                subtree(kmax,0); subtree(kmax,1)
                try: tw=freeze(h,row,i,tr,nodes)
                except PadMiss: return None
                if tw is not None and log is not None: log.append((i,tr,tw))
                pair=nodes[kmax,0],nodes[kmax,1]
            mer.extend(nodes[k,(lf>>k)^1] for k in range(1,kmax+(i!=3)))
            step.append(mids.pop(ds.index(W[i]-2) if W[i]-2 in ds else 0)); chs.extend(mids)
        else:
            s=(r,ct,q,ar,step+chs,mer)
            if opening is not None: opening.update(record=s,opposite=opp,trials=log,leaves=ls,salt_trial=trial)
            return strip_encode(row,s)
    return None

def restore_lower(y0,x): return y0 | (x&255)
def restore_top(qp,x,r):
    y=TMSG*(161*qp+(22*(x-r)%161))+r
    return y if y<M else None

def verify(h,pk,msg,sig,row=MAIN,restored=None):
    if len(pk)!=16 or len(msg)!=32: return False
    s=decode(row,sig)
    if s is None: return False
    r,ct,qp,ar,cl,me=s; gd=message(msgq(h,3,le(r,12),msg))
    if gd is None: return False
    pos,ls,*_=gd; pair=bgs(h,gd,opening=(cl[0],cl[5:51],me[:4]))
    off=51; j=4
    for i,lf in enumerate(ls):
        tr=pos>>(OFF[i]+HEIGHT[i]); kmax=HEIGHT[i]-1
        rank,c=carry(row,i,wotsq(h,i,tr,lf,ct[i],pair))
        if c is None or (a0:=ar[i]*row.carry[i]+c)>=M: return False
        ds=digits(row,i,rank); idx=ds.index(W[i]-2) if W[i]-2 in ds else 0
        mids=cl[off:off+L[i]-1]; off+=L[i]-1; mids.insert(idx,cl[1+i])
        ends=[chain(h,i,tr,lf,k,x,W[i]-1-d,W[i]-1) for k,(x,d) in enumerate(zip(mids,ds))]
        x=red(circuit(h,1,i,tr,lf,0,0,ends),120)
        for k,y in enumerate([a0]+me[j:j+kmax-1]): x=join(h,i,tr,k,lf>>(k+1),*order(lf>>k,x,y))
        j+=kmax-1
        if i==3:
            y=restore_top(qp,x,gd[-1])
            if y is None: return False
            if restored is not None: restored[i]=(x,y)
            return le(circuit(h,2,3,0,0,8,0,order(lf>>8,x,y))&U128,16)==pk
        y=me[j]; j+=1
        if i in row.searched:
            y=restore_lower(y,x)
            if restored is not None: restored[i]=(x,y)
        pair=order(lf>>kmax,x,y)

def selftest():
    from math import prod
    class Meter:
        def __init__(self,fn): self.fn=fn; self.blocks=self.calls=0
        def __call__(self,b):
            assert len(b) in (64,384)
            self.calls+=1; self.blocks+=len(b)//64
            return self.fn(b)
    sk=msg=bytes(32); h=Meter(lambda b:sha256(b).digest())
    pk=keygen(h,sk); kg=h.blocks; h.blocks=0; s={}
    sig=sign(h,sk,msg,opening=s); sg=h.blocks; h.blocks=0; ans={}
    assert sig is not None and len(sig)==2822 and verify(h,pk,msg,sig,restored=ans) and h.blocks==2314
    assert (kg,sg)==(392659,3859301) and encode_normalized(MAIN,decode(MAIN,sig))==sig
    r,ct,q,ar,cl,me=s['record']; _,_,qp,_,_,mz=decode(MAIN,sig)
    for i,j in [(0,12),(1,21)]:
        x,y=ans[i]; assert y==me[j] and y==restore_lower(mz[j],x) and mz[j]&255==0
    x,y=ans[3]; assert y==s['opposite'] and y//TMSG==q and qp==q//161
    assert strip_encode(MAIN,(r,ct,q,ar,cl,me))==sig
    assert pk.hex()=='a1e6d982b8b63fd228185be2b9b1d400' and sha256(sig).hexdigest()=='67a6d1beb7ea18712f974b60957f1e55eb3a86839123c5ece54ecba0c76e8f6b'
    assert not verify(h,bytes(a^1 for a in pk),msg,sig) and not verify(h,pk,msg,sig[:-1])
    assert decode(MAIN,sig[:-167]+le(prod(MAIN.rad),167)) is None
    for row in (MAIN,FALLBACK):
        # All mixed digits maximal; all 134 middle bits set; exercise both sides of every hole.
        ns=[(b<<121)-1 for b in (146,)*5+(136,)*129]
        for y in (0,159,160,128499,TMSG,TMSG*161-1,M-1,M):
            q,r=divmod(y,TMSG); x=y%161
            assert restore_top(q//161,x,r)==(y if y<M else None)
        y=M-1; q,r=divmod(y,TMSG); ar=[(M-1)//t for t in row.carry]
        mer=[M-1-j for j in range(37)]
        b=strip_encode(row,(mask(96),[c-1 for c in row.caps],q,ar,ns,mer))
        r0,c0,qp,a0,n0,m0=decode(row,b)
        assert encode_normalized(row,(r0,c0,qp,a0,n0,m0))==b
        assert (r0,c0,qp,a0,n0)==(mask(96),[c-1 for c in row.caps],q//161,ar,ns)
        for i,j in [(0,12),(1,21)]:
            if i in row.searched: m0[j]=restore_lower(m0[j],mer[j]%256)
        assert m0==mer and len(b)==row.size
    # At one site per height, force a last nonzero hit or exhaustion (no wrap); same full
    # frames with identical children get identical answers. Test patched paths on both sides.
    for i in MAIN.searched:
        k0,m=(6,161) if i==3 else (5,256); kmax=HEIGHT[i]-1; n=1<<HEIGHT[i]
        for hit in (TRIALS-1,None):
            calls=0
            def scripted(b):
                nonlocal calls
                calls+=1; k=num(b[:8])>>28&31; x=num(b[32:48])
                y=(7 if x==hit else 8) if k==kmax-1 else x
                return le(y,32)
            ns={(k,n//(1<<k)-j):0 for k in range(k0,kmax+1) for j in (1,2)}
            ns[kmax,0]=7; ns[kmax,1]=8
            try: t=freeze(scripted,MAIN,i,0,ns)
            except PadMiss: t=None
            assert t==hit and calls==(kmax-k0)*(TRIALS-1)
            if t is not None:
                for lf in range(N[i]):
                    ks=[k for k in range(k0,kmax+1) if ((lf>>k)^1)==(n>>k)-1]
                    assert len(ks)==1
                    k=ks[0]; assert ns[k,(lf>>k)^1]==(7 if k==kmax else hit)
        # Exercise the real ordered joins on BOTH sides of every interval.
        htoy=lambda b:sha256(b).digest()
        ns={(0,j):j for j in range(n)}
        for k in range(kmax):
            for j in range(n>>(k+1)): ns[k+1,j]=join(htoy,i,0,k,j,ns[k,2*j],ns[k,2*j+1])
        freeze(htoy,MAIN,i,0,ns)
        for lf in range(N[i]):
            x=ns[0,lf]
            for k in range(kmax):
                j=lf>>k; x=join(htoy,i,0,k,j//2,*order(j,x,ns[k,j^1]))
            bit=lf>>kmax; y=ns[kmax,bit^1]
            assert x==ns[kmax,bit]
            assert y==(restore_top(y//(TMSG*161),x,y%TMSG) if i==3 else restore_lower(y&~255,x))
    z=Meter(lambda b:bytes(32)); assert keygen(z,sk)==bytes(16) and z.blocks==392639
    z.blocks=0; assert sign(z,sk,msg)==bytes(2822) and z.blocks==3404129
    z.blocks=0; assert verify(z,bytes(16),msg,bytes(2822)) and z.blocks==2314
    # A frame-defined oracle: the specified tree's left half is 0, its right half
    # is 1 on EVERY input. Other searches, the salt and all WOTS gates hit at zero.
    def miss_layer(i):
        k=HEIGHT[i]-2
        return lambda b: le(int(num(b[:8])==(2<<8 | i<<12 | 1<<16 | k<<28)),32)
    f=Meter(miss_layer(3))
    assert keygen(f,sk) is None and (f.blocks,f.calls)==(458172,455612)
    f.blocks=f.calls=0
    assert sign(f,sk,msg) is None and (f.blocks,f.calls)==(458172,455612)
    for i in (0,1):
        f=Meter(miss_layer(i))
        assert sign(f,sk,msg) is None and f.blocks==392638+2+573214+(i+1)*(941+1+933777)+4*32767
    # A real fallback opening: its unshortened layer-1 travelling half ends in 01.
    hfb=miss_layer(1); pfb=keygen(hfb,sk,FALLBACK); bfb=sign(hfb,sk,msg,FALLBACK)
    assert len(bfb)==2823 and decode(FALLBACK,bfb)[-1][21]==1 and verify(hfb,pfb,msg,bfb,FALLBACK)
    print('SHA256(LE frame), zero key/message: pk',pk.hex(),'signature sha256',sha256(sig).hexdigest(),
          'blocks',kg,sg,2314,'top tweak',(kg-392639)//2,'counters',ct,'restorations',ans,'trees',s['trials'],'leaves',s['leaves'],'salt trial',s['salt_trial'])
if __name__=='__main__': selftest()
