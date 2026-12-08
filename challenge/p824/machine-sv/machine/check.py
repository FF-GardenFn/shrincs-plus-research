"""Execute both assembled programs against the independent ideal and exact native wire."""
import argparse
import ctypes as C
import hashlib
import json
import sys
import tempfile
from itertools import permutations

import build
from row import Row
from costs import sign_blocks, verify_bound, SIGN_BOUND
from vm import VM,library
sys.path.insert(0,str(build.HERE.parent))
from reference import ref

sha=lambda s:hashlib.sha256(s).digest()
keys=(bytes(32),bytes(range(32)),sha(b"MACH-SV key 2"),sha(b"MACH-SV key 3"))
le=ref.le
BINS=(0,512,768,896,960,992)
def bucket(i): return next(k for k in range(5) if BINS[k]<=i<BINS[k+1])


def discover(so,sk,levels):
    """Find a five-message matching of the two range partitions (unmodified SHA)."""
    rows={}
    r0,r1=[n%ref.T_MSG for n in reversed(levels[-1])]
    for m in range(1000):
        x,y=C.c_uint(),C.c_uint()
        d=so.first_draw(sk,le(m,32),r0,r1,C.byref(x),C.byref(y))
        assert d>=0
        rows.setdefault((bucket(x.value),bucket(y.value)),m)
        for perm in permutations(range(5)):
            if all((i,j) in rows for i,j in enumerate(perm)):
                return [rows[i,j] for i,j in enumerate(perm)]
    raise RuntimeError("no range matching")


def one(row,sk,m,pk,new):
    fmt=ref.Format(row.size)
    msg=le(m,32); trace={}; h=ref.wire.Oracle()
    sig=ref.sign(fmt,sk,msg,h,trace)
    assert sig is not None,trace
    s=new("sign"); s.put(0,sk); s.put(48,msg); s.run(expect=0)
    actual=s.get(80,row.size)
    if actual!=sig:
        off=next(i for i,(a,b) in enumerate(zip(actual,sig)) if a!=b)
        raise AssertionError(("signature",off,actual[off:off+16].hex(),sig[off:off+16].hex(),trace))
    assert (h.blocks,h.calls)==(s.s.blocks,s.s.calls),(h.counts(),s.s.blocks,s.s.calls)
    assert h.blocks==sign_blocks(trace,row.mixed) and s.s.cycles<=SIGN_BOUND
    assert ref.encode(fmt,ref.decode(fmt,sig))==sig
    v=new("verify"); v.put(32,pk); v.put(48,msg); v.put(80,sig)
    # Match every verifier frame in order as well as the final result.
    frames=[]; hv=ref.wire.Oracle(lambda frame: frames.append(frame) or sha(frame))
    assert ref.verify(fmt,pk,msg,sig,hv)
    it=iter(frames)
    def replay(frame):
        wanted=next(it)
        assert frame==wanted,(len(frames),frame.hex(),wanted.hex())
        return sha(frame)
    v.run(h=replay,expect=0)
    assert next(it,None) is None
    assert hv.blocks==v.s.blocks==(2315 if row.mixed else 2314) and hv.calls==v.s.calls
    assert v.s.cycles <= verify_bound(row.mixed)
    draw,lf,ls,_=trace["attempts"][-1]
    result=dict(message=m,leaves=lf,draw=draw,t=[trace["top"],*(w for _,_,w in ls if w is not None)],
                attempts=len(trace["attempts"]),counter_draws=trace["counter_draws"],wire_hex=sig.hex(),wire_sha256=sha(sig).hex(),sign_blocks=h.blocks,
                sign_calls=h.calls,sign_cycles=s.s.cycles,verify_blocks=hv.blocks,
                verify_calls=hv.calls,verify_cycles=v.s.cycles)
    print(row.size,sk.hex()[:8],m,lf[:2],result['t'],result['verify_cycles'],flush=True)
    return result


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--row",type=int,choices=(2822,2823),default=2822)
    ap.add_argument("--discover",action="store_true",help="find deterministic SHA messages and record new vectors")
    ap.add_argument("--record",action="store_true",help="refresh vectors at their existing message indices")
    ap.add_argument("--key",type=int,choices=range(4))
    ap.add_argument("--quick",action="store_true",help="first SHA case only")
    args=ap.parse_args()
    row=Row(args.row)
    with tempfile.TemporaryDirectory() as tmp:
        so=library(tmp); ims={p:build.assemble(p,row) for p in build.PREFIX}; data=build.rodata(row)
        def new(p): return VM(so,ims[p],data)
        for k,sk in enumerate(keys):
            if args.key is not None and args.key!=k: continue
            path=build.HERE/"vectors"/f"{row.size}-key{k}.json"
            levels,top=ref.top_heap(ref.wire.Oracle(),ref.num(sk[16:]))
            pk=ref.public_root(ref.wire.Oracle(),levels[-1])
            if args.discover:
                cases=discover(so,sk,levels) if not args.quick else [0]
            else:
                expected=json.loads(path.read_text())
                assert expected["key"]==sk.hex() and expected["public_key"]==pk.hex()
                cases=[r["message"] for r in expected["cases"]]
                if args.quick: cases=cases[:1]
            results=[one(row,sk,m,pk,new) for m in cases]
            if not args.quick:
                for j in (0,1): assert {bucket(r["leaves"][j]) for r in results}==set(range(5))
            record=dict(key=sk.hex(),public_key=pk.hex(),cases=results)
            if (args.discover or args.record) and not args.quick:
                path.parent.mkdir(exist_ok=True); path.write_text(json.dumps(record,indent=2)+"\n")
            elif not (args.discover or args.record):
                assert results==expected["cases"][:len(results)]
            if args.quick: break

if __name__=="__main__": main()
