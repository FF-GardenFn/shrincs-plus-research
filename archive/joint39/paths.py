"""Symbolically execute the raw verifier adapter for each possible rank.

A data bit is either a constant or the name of an arbitrary input bit. The
adapter only shifts, masks and joins disjoint fields. Fail closed if arithmetic,
a branch, a memory address or a nontrivial OR involves symbolic data. Thus
enumerating the 10-bit rank covers payloads without enumerating 2^238 inputs.
This independent small-step audit is not a proof in the organizer's semantics.
"""
import argparse, json, struct
from pathlib import Path
from codec import HERE, ALLOWED
from build import digest

M=(1<<64)-1
def bitvec(v):
    if isinstance(v,int):return tuple(-(v>>i&1) for i in range(64))
    return v
def norm(v):
    if any(x>0 for x in v):return tuple(v)
    return sum((x==-1)<<i for i,x in enumerate(v))
def shift(v,n,left):
    if isinstance(v,int):return (v<<n)&M if left else v>>n
    if n==0:return v
    return norm(([0]*n+list(v[:64-n])) if left else (list(v[n:])+[0]*n))
def mask(v,m):
    if isinstance(v,int):return v&m
    return norm([b if m>>i&1 else 0 for i,b in enumerate(v)])
def combine(a,b):
    if isinstance(a,int) and isinstance(b,int):return a|b
    def join(x,y):
        if x==-1 or y==-1:return -1
        if not x:return y
        if not y or x==y:return x
        raise AssertionError("OR of different data bits in same position")
    return norm([join(x,y) for x,y in zip(bitvec(a),bitvec(b),strict=True)])
def sext(v,n):return (v^(1<<(n-1)))-(1<<(n-1))
def bj(w):
    return sext((w>>31<<12)|((w>>7&1)<<11)|((w>>25&63)<<5)|(w>>8&15)<<1,13)
def jj(w):
    return sext((w>>31<<20)|(w&0xff000)|((w>>20&1)<<11)|((w>>21&1023)<<1),21)
def const(v):
    assert isinstance(v,int),"payload-dependent control, arithmetic or address"
    return v
def audit(raw,rank,grouped=False):
    ins=list(struct.unpack(f"<{len(raw)//4}I",raw))
    rpos=69 if grouped else 101
    all_bits=[-(rank>>(i-rpos)&1) if rpos<=i<rpos+10 else i+1 for i in range(256)]
    mem={5328+8*j:norm(all_bits[64*j:64*j+64]) for j in range(4)}
    state=[0]*32;state[2]=(1<<24)-928;sp=state[2]
    pc=0;cy=0;reads=[];writes=[];trace=[];verdict=None
    while True:
        if pc==1:break
        assert pc==0 or (543 if grouped else 468)<=pc<len(ins)
        assert len(trace)<300
        trace.append(pc);w=ins[pc];op=w&127;f=w>>12&7;dst=w>>7&31;ra=w>>15&31;rb=w>>20&31
        a,b=state[ra],state[rb];imm=sext(w>>20,12);nextpc=pc+1;v=None;cy+=1
        if op==0x6f:
            assert not dst;nextpc=pc+jj(w)//4
        elif op==0x37:v=sext(w&0xfffff000,32)&M
        elif op==0x03:
            addr=const(a)+imm;assert f==3 and addr in mem
            reads.append(addr);v=mem[addr]
        elif op==0x23:
            addr=const(a)+sext((w>>25)<<5|(w>>7&31),12);assert f==3 and addr in mem
            writes.append(addr);mem[addr]=b
        elif op==0x13:
            if f==0:v=((const(a)+imm)&M) if imm else a
            elif f in (1,5):
                assert w>>26==0;v=shift(a,(w>>20)&63,f==1)
            elif f==7:v=mask(a,imm&M)
            else:raise AssertionError("unmodeled immediate")
        elif op==0x33:
            if f==6 and w>>25==0:v=combine(a,b)
            elif f==0:
                a,b=const(a),const(b);ft=w>>25
                assert ft in (0,1,32);v=(a+b if ft==0 else a*b if ft==1 else a-b)&M
                if ft==1:cy+=3
            else:raise AssertionError("unmodeled ALU operation")
        elif op==0x63:
            a,b=const(a),const(b);assert f in (6,7)
            if (a<b if f==6 else a>=b):nextpc=pc+bj(w)//4
        elif op==0x73:
            assert w==0x73 and state[5]==1 and state[10]==1
            verdict=1;break
        else:raise AssertionError("unmodeled opcode")
        if v is not None and dst:state[dst]=v
        pc=nextpc
    addrs=[5328,5336,5344,5352]
    assert reads==addrs
    if rank>=979:
        assert verdict==1 and not writes
    else:
        assert verdict is None and writes==addrs
        bits=[0]*8+all_bits[:17] if grouped else all_bits[:25]
        first,width=(17,13) if grouped else (25,19)
        for i,hi in enumerate(ALLOWED[rank]):
            bits+=([0]*6 if grouped else [])+all_bits[first+i*width:first+(i+1)*width]+[-(hi>>j&1) for j in range(4)]
        bits+=all_bits[rpos+10:rpos+10+137]+[0,0]
        assert len(bits)==256
        assert [b for addr in addrs for b in bitvec(mem[addr])]==bits
        expected=[0]*32;expected[2]=sp;expected[9]=4096
        assert state==expected
    return cy,trace

def run():
    raw=(HERE/"images/verify.code").read_bytes()
    costs=[];rejects=set();traces=[]
    for rank in range(1024):
        cy,t=audit(raw,rank)
        if rank<979:costs.append(cy-1)  # original LUI at word 0 costs one cycle
        else:rejects.add(cy)
        traces.append(digest(struct.pack(f"<{len(t)}H",*t)))
    mx=max(costs)
    return dict(raw_verify_sha256=digest(raw),official_checker=False,
                method="plain Python symbolic bit routing and exact rank-conditioned control flow on emitted words; no assumed path",
                alphabet_ranks=len(costs),invalid_ranks=1024-len(costs),arbitrary_wire_payload_bits=238,
                input_byte_past_signature="8 extra unconstrained bits loaded but absent from every address, branch, register and output at handoff",
                valid_extra_cycles_min=min(costs),valid_extra_cycles_max=mx,largest_cost_rank=costs.index(mx),
                rejection_cycles_including_halt=sorted(rejects),added_compressions=0,
                parent_ceiling=660779,derived_ceiling=660779+mx,official_limit=200*3311,
                path_digest=digest(bytes.fromhex("".join(traces))),
                scope="All initial input payloads at ABI entry; exact four rewritten tail words and registers at word 1, no other store. Whole-program ceiling assumes parent core refinement carries across this entry hook.")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--receipt",type=Path);a=p.parse_args();r=run()
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps(r))
