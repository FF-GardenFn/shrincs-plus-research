"""Run boundary paths on real words with deterministic, frame-checked test oracles."""
from math import prod
import tempfile
from check import ref,build,Row,le,VM,library
from vm import MASK,CB
from costs import sign_blocks
import ctypes as C

M=ref.M
U128=(1<<128)-1
raw=lambda n: le(n%(1<<120),15)+b'\xff'+le(136+(n>>120),8)+bytes(8)
node=lambda n: le(n,24)


def top(vm,hit):
    h=vm.im.labels
    left=(61<<120)+(137<<64)+17
    pad=(33<<120)+(152<<64)+0x35a9
    a,b=(55<<120)+2,(59<<120)+4
    def p(t): return (88<<120)+(0x98<<64)+t
    def y(t): return (1<<110)*161+(left%161)+int(t<hit)
    ordinary={2:left,3:y(0),6:b,7:p(0),14:a,15:pad}
    for i,v in ordinary.items():
        vm.put(0x50000+32*i,node(v)+b'padding!')
    before=vm.get(0x50000,32768)
    def expected():
        for t in range(1,min(hit,32767)+1):
            yield ref.wire.two_nodes(2,3,0,3,6,a,pad^t),raw(p(t))
            yield ref.wire.two_nodes(2,3,0,1,7,b,p(t)),raw(y(t))
    it=expected()
    def oracle(frame):
        f,d=next(it); assert f==frame; return d
    vm.s.pc=h["top_search"]
    if hit<32768:
        vm.run(0x1008,oracle)
        want=bytearray(before)
        for i,v in [(15,pad^hit),(7,p(hit)),(3,y(hit))]:
            want[32*i:32*i+24]=node(v)
        assert vm.get(0x50000,32768)==want
        assert vm.s.cycles==(52 if not hit else 57+373*hit)
    else:
        vm.run(h=oracle,expect=1)
        assert vm.s.pc==0x12c4 and vm.get(0x50000,32768)==before
        assert vm.s.cycles==53+373*32767+4
    assert next(it,None) is None and vm.s.blocks==vm.s.calls==2*min(hit,32767)


def lower(vm,hit,lf,ly=1,enabled=True):
    """Four returned frames are the contract across 2f4c. Exercise the caller too."""
    x=vm.s.x; sp=x[2]-192
    x[2],x[8],x[9],x[18],x[20],x[21],x[22]=sp,10,9,512,ly,0x22121,lf
    x[27]=0xfffbf0+128*ly
    left=(85<<120)+(99<<64)+51
    siblings=[(k<<120)+((k+9)<<64)+k*13 for k in range(5,9)]
    pad=(44<<120)+(0x145<<64)+0x7999
    def spine(t):
        return [pad^t]+[(k<<120)+((t+3)<<64)+t for k in (6,7,8)]+[
                        (47<<120)+(t<<64)+51+int(t<hit)]
    x[10],x[11],x[12]=spine(0)[4]&MASK,spine(0)[4]>>64,0
    for i,sib in enumerate(siblings):
        vm.put(sp-256+i*64+32,le(sib,16))
    vm.put(sp-208,le(pad,16)); vm.put(sp+104,node(left))
    vm.put(sp,le(0x1234,8))   # actual ht_sign caller return PC on exhaustion
    auth=[(j<<120)+712 for j in range(10)]
    for j,v in enumerate(auth): vm.put(0x5c600+32*j,node(v)+b'padding!')
    def expected():
        if enabled:
            for t in range(1,min(hit,32767)+1):
                arr=spine(t)
                for i in range(4):
                    yield ref.wire.two_nodes(2,ly,x[21],(512>>(5+i))-1,5+i,siblings[i],arr[i]),raw(arr[i+1])
    it=expected()
    def oracle(frame):
        f,d=next(it); assert frame==f; return d
    vm.s.pc=vm.im.labels["lower_search"]
    if enabled and hit==32768:
        vm.run(0x30c8,oracle)
        assert vm.s.x[10]==MASK-1 and vm.s.cycles==8+754*32767+2
        vm.run(h=oracle,expect=1)
        assert vm.s.pc==0x12c4 and vm.s.x[2]==sp+192 and vm.get(0x60000,0x9000)==bytes(0x9000)
    else:
        vm.run(0x2f54,oracle)
        j=next((j for j,bound in enumerate((768,896,960,992)) if lf<bound),None)
        expect=4 if not enabled else 7 if not hit else (
            (8 if lf<512 else 20+6*j)+754*hit)
        assert vm.s.cycles==expect,(vm.s.cycles,expect)
        vm.run(0x2f98,oracle)
        t=hit if enabled else 0
        auth[-1]=spine(t)[4] if lf<512 else left
        if lf>=512 and t: auth[8-j]=spine(t)[3-j]
        assert vm.get(sp+104,24)==node(left) and vm.get(sp+128,24)==node(spine(t)[4])
        assert all(vm.get(0x5c600+32*j,32)==node(v)+b'padding!' for j,v in enumerate(auth))
    assert next(it,None) is None and vm.s.blocks==vm.s.calls==(4*min(hit,32767) if enabled else 0)


def splice(vm,row):
    live=bytes((i*47+91)%256 for i in range(2825))
    compact=bytes(b for i,b in enumerate(live) if i not in row.holes)
    vm.put(79,b'!');vm.put(80+2825,b'$'); x=vm.s.x
    if vm.im.name=='sign':
        vm.put(80,live); vm.s.pc=vm.im.labels["compact"]; vm.run(0x12cc)
        assert vm.get(80,row.size)==compact and vm.s.cycles==(2537 if row.mixed else 2534)
    else:
        vm.put(80,compact+b'?'*len(row.holes));x[1]=0x1004; vm.s.pc=vm.im.labels['expand']; vm.run(0x1ccc)
        assert vm.get(80,2825)==bytes(0 if i in row.holes else v for i,v in enumerate(live))
        assert x[1]==0x1004 and vm.s.cycles==(2540 if row.mixed else 2539)
    assert vm.s.calls==vm.s.blocks==0 and vm.get(79,1)==b'!' and vm.get(2905,1)==b'$'


def final_join(vm,qprime,r,own,side):
    x=vm.s.x
    for i,v in {8:3,18:0,20:own&MASK,21:own>>64,22:0,23:9,25:side,26:8}.items(): x[i]=v
    vm.put(0x1090,le(qprime<<8,16));vm.put(0x1108,le(r,8));vm.put(0x1340,b'?'*24)
    vm.s.pc=0x2760
    y=(161*qprime+22*(own-r)%161)*128500+r
    if y>=M:
        vm.run(0x2870); assert vm.get(0x1340,24)==b'?'*24 and vm.s.cycles==80
    else:
        vm.run(0x2788); assert vm.get(0x1340,24)==node(y) and vm.s.cycles==83
        pair=(y,own) if side else (own,y)
        vm.run(0x2804,lambda f: raw(0) if f==ref.wire.two_nodes(2,3,0,0,8,*pair) else b'')
        assert vm.s.blocks==1


def entry(new,row):
    fmt=ref.Format(row.size);zero=bytes(row.size);maximum=2315 if row.mixed else 2314
    # A canonical decoded object, then independent alterations causing each rejection.
    def case(w,pk,h,blocks,expect):
        v=new('verify');v.put(32,pk);v.put(80,w);v.run(h=h,expect=expect)
        oracle=ref.wire.Oracle(h if h else lambda _:bytes(32))
        assert ref.verify(fmt,pk,bytes(32),w,oracle)==(expect==0)
        assert v.s.blocks==oracle.blocks==blocks and v.s.calls==oracle.calls
        assert v.s.cycles<200*row.size
    case(zero,bytes(16),None,maximum,0)
    case(zero,le(1,16),None,maximum,1)
    case(zero[:-167]+le(prod(fmt.radices()),167),bytes(16),None,0,1)
    case(zero,bytes(16),lambda _:b'\xff'*32,1,1)
    case(zero,bytes(16),lambda b:b'\xff'*32 if b[0]==4 else bytes(32),527,1)
    p=ref.decode(fmt,zero);p.auth0[0]=(M+42680)//42681
    case(ref.encode(fmt,p),bytes(16),None,527,1)
    p=ref.decode(fmt,zero);p.top=(M+128500*161-1)//(128500*161)
    case(ref.encode(fmt,p),bytes(16),None,maximum-1,1)
    # Verify *all* rank bucket boundaries, not just the SHA cases' winning ranks.
    v=new('verify');v.run(0x1118,h=None)
    for split,(addr,total) in enumerate([(0x40000,419 if row.mixed else 418)]+
                                         ([(0xffc780,418)] if row.mixed else [])):
        n=0; i=0
        for left_sum in range(total+1):
            for c in range(2):
                assert v.get(addr+16*i,16)==le(n,16)
                a,b=ref.codes.split_counts(0,left_sum,c,total)
                n+=a*b; i+=1
        assert v.get(addr+16*i,16)==le(n,16)
    # Full signer with candidate-zero hits, fresh memory and no scripted machine state.
    s=new('sign');s.run(h=None,expect=0)
    h=ref.wire.Oracle(lambda _:bytes(32));tr={}
    assert ref.sign(fmt,bytes(32),bytes(32),h,tr)==s.get(80,row.size)==zero
    assert (s.s.blocks,s.s.calls)==(h.blocks,h.calls) and tr['top']==0


def retry_and_abort(so,new,row):
    fmt=ref.Format(row.size)
    for name in (("abort_lower1",) if row.mixed else ("abort_top","abort_lower","abort_lower1","retry_l2")):
        reject_join={"abort_top":0x70013200,"abort_lower":0x80010200,"abort_lower1":0x80011200}.get(name)
        def answer(frame):
            w=ref.num(frame[:8])
            if name=="retry_l2":
                if (w & 0xffffff)==0x204: return bytes([255])*32
                if w==3 and ref.num(frame[8:16])==2: return le(1024,32)
            elif w==reject_join:
                return le(1,32)
            return bytes(32)
        h=ref.wire.Oracle(answer); tr={}
        sig=ref.sign(fmt,bytes(32),bytes(32),h,tr)
        vm=new("sign"); backend=C.cast(getattr(so,name),CB)
        vm.run(h=backend,expect=int(sig is None))
        assert (vm.s.calls,vm.s.blocks)==(h.calls,h.blocks)
        if name=="abort_top":
            assert sig is None and vm.s.pc==0x12c4 and h.blocks==392638+2*32767
        elif name.startswith("abort_lower") and not row.mixed:
            assert sig is None and vm.s.pc==0x12c4
            layers=1 if name=="abort_lower" else 2
            assert h.blocks==392638+2+573214+layers*(941+1+933777)+4*32767
            assert vm.get(0x60000,0x9000)==bytes(0x9000)
        else:
            assert sig==vm.get(80,row.size) and h.blocks==sign_blocks(tr,row.mixed)
            if name=="retry_l2":
                assert [(d,why) for d,_,_,why in tr["attempts"]]==[(0,2),(2,None)]
                assert vm.get(0x61000,8)==le(1,8)
            else:
                assert row.mixed and len(tr["attempts"])==1
            v=new("verify");v.put(80,sig);v.run(h=backend,expect=0)
            assert v.s.blocks==2314+int(row.mixed) and ref.verify(fmt,bytes(16),bytes(32),sig,ref.wire.Oracle(answer))
        print(row.size,name,h.blocks,"blocks",flush=True)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        so=library(tmp)
        for row in (Row(),Row(2823)):
            ims={k:build.assemble(k,row) for k in build.PREFIX}
            def new(k): return VM(so,ims[k],build.rodata(row))
            for k in ims: splice(new(k),row)
            for t in (0,1,32767,32768): top(new('sign'),t)
            for lf in (0,511,512,767,768,895,896,959,960,991):
                lower(new('sign'),1,lf,ly=0)
            for t in (0,32767,32768): lower(new('sign'),t,991,ly=0)
            lower(new('sign'),2,960,ly=1,enabled=not row.mixed)
            for side in (0,1):
                for y in (M-1,M,M+1):
                    q,r=divmod(y,128500)
                    own=((1<<112)//161)*161+y%161
                    final_join(new('verify'),q//161,r,own,side)
                final_join(new('verify'),(1<<64)-1,128499,0,side)
                final_join(new('verify'),111*(1<<96)-1,0,1<<88,side)
                # Force carry into q.hi when adding the restoring digit.
                q0=(-pow(161,-1,1<<64))%(1<<64)
                final_join(new('verify'),q0,0,128500%161,side)
            entry(new,row)
            retry_and_abort(so,new,row)
            print(row.size,"edge and cost checks passed",flush=True)

if __name__=="__main__": main()
