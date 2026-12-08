"""Symbolic basic-block checks for all 53 real RV64I decoder instructions in both images.

The translator covers only this closed set of opcodes. It does not import or replace
the organizer's Lean machine semantics. Proof obligations use arbitrary RV words and
byte memory, explicit bounds/alignment, and path feasibility witnesses.
"""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,shutil,struct,subprocess
ROOT=Path(__file__).resolve().parents[1]; CACHE=ROOT/".cache";BASE=16620384;MEM=2**24
H=0x1564;HS=0x1754;LENGTH=0xd4
def bv(x,n=64):return f"(_ bv{x%(1<<n)} {n})"
def op(name,*xs):return "("+name+" "+" ".join(xs)+")"
def eq(a,b):return op("=",a,b)
def add(a,b):return op("bvadd",a,b)
def sub(a,b):return op("bvsub",a,b)
def ult(a,b):return op("bvult",a,b)
def ule(a,b):return op("bvule",a,b)
def land(*xs):return op("and",*xs) if len(xs)>1 else (xs[0] if xs else "true")
def neg(a):return op("not",a)
def iff(a,b):return eq(a,b)
def lo(v,n):return op(f"(_ extract {n-1} 0)",v)
def cat(a,b):return op("concat",a,b)
def ite(c,a,b):return op("ite",c,a,b)
def load(m,a,n):
    vals=[op("select",m,add(a,bv(i))) for i in range(n)]
    v=vals[-1]
    for b in reversed(vals[:-1]):v=cat(v,b)
    return v
def store(m,a,v,n):
    for i in range(n):m=op("store",m,add(a,bv(i)),op(f"(_ extract {8*i+7} {8*i})",v))
    return m
def access(a,n):
    return land(ule(a,bv(MEM-n)),eq(op("bvand",a,bv(n-1)),bv(0)))
def sx(x,n):return (x^(1<<(n-1)))-(1<<(n-1))
def names():return [bv(0)]+[f"x{i}" for i in range(1,32)]
def decode_path(code,pc,ends,r,m,cond=(),accesses=(),visited=(),fuel=60):
    if not fuel:raise ValueError("block escaped cuts")
    w=code[pc//4];o=w&127;f=w>>12&7;rd=w>>7&31;rs=w>>15&31;rt=w>>20&31
    a,b=r[rs],r[rt];im=bv(sx(w>>20,12));nexts=[(pc+4,None)];nr=r.copy();v=None
    if o==0x13 and f==0:v=add(a,im)
    elif o==0x13 and f==1 and w>>26==0:v=op("bvshl",a,bv(w>>20&63))
    elif o==0x37:v=bv(sx(w&0xfffff000,32))
    elif o==0x33 and (f,w>>25)==(0,0):v=add(a,b)
    elif o==0x33 and (f,w>>25)==(0,32):v=sub(a,b)
    elif o==0x33 and (f,w>>25)==(3,0):v=ite(ult(a,b),bv(1),bv(0))
    elif o==0x3b and (f,w>>25)==(0,32):v=op("(_ sign_extend 32)",lo(sub(a,b),32))
    elif o==0x03 and f==3:
        addr=add(a,im);accesses=(*accesses,access(addr,8));v=load(m,addr,8)
    elif o==0x23 and f in (0,3):
        k={0:1,3:8}[f];off=sx(((w>>25)<<5)|(w>>7&31),12);addr=add(a,bv(off))
        accesses=(*accesses,access(addr,k));m=store(m,addr,b,k)
    elif o==0x63 and f in (0,1,6,7):
        off=sx((w>>31<<12)|((w>>7&1)<<11)|((w>>25&63)<<5)|((w>>8&15)<<1),13)
        test={0:eq(a,b),1:neg(eq(a,b)),6:ult(a,b),7:neg(ult(a,b))}[f]
        nexts=[(pc+off,test),(pc+4,neg(test))]
    elif o==0x6f and rd==0:
        off=sx((w>>31<<20)|(w&0xff000)|((w>>20&1)<<11)|((w>>21&1023)<<1),21);nexts=[(pc+off,None)]
    elif w==0x00008067:nexts=[(-1,None)]
    else:raise ValueError(f"unhandled {pc:x}: {w:08x}")
    if v is not None and rd:nr[rd]=v
    for q,test in nexts:
        co=cond if test is None else (*cond,test);pcs=(*visited,pc)
        if q in ends:yield q,nr,m,co,accesses,pcs
        else:yield from decode_path(code,q,ends,nr,m,co,accesses,pcs,fuel-1)

ROW=0x5c;PROBE=0xac;SKIP=0x88;ACCEPT=0x40;ADV=0x4c;RET=0xc4
def rowptr(j):return add(bv(BASE),op("bvmul",sub(bv(28),j),bv(5408)))
def lim(rem):return add(ite(ult(rem,bv(24)),rem,bv(24)),bv(1))
def ptr(row,rem,d):return add(row,op("bvshl",sub(rem,d),bv(4)))
def starts(block):
    x=names();m="memory";j=x[13];rem=x[16];d=x[6]
    row=rowptr(j);p=ptr(row,rem,d)
    common=[ult(j,bv(29)),ule(rem,bv(337))]
    table=[*common,ule(d,rem),ule(d,bv(24)),eq(x[7],d),eq(x[29],add(p,bv(8))),eq(x[30],p)]
    if block=="entry":return 0,{ROW},[ule(bv(16),x[2]),ule(x[2],bv(BASE)),eq(op("bvand",x[2],bv(15)),bv(0))]
    if block=="outer":return ROW,{PROBE},[*common,eq(x[15],row),eq(x[14],add(row,bv(8)))]
    if block=="probe":return PROBE,{SKIP,ACCEPT},table
    if block=="skip":return SKIP,{PROBE,ADV},[*table,eq(x[28],lim(rem)),eq(x[8],load(m,p,8)),eq(x[31],load(m,add(p,bv(8)),8)),
         neg(ult(cat(x[11],x[10]),cat(x[31],x[8])))]
    if block=="accept":return ACCEPT,{ADV},[*table,ule(x[12],bv(BASE-29))]
    if block=="advance":return ADV,{ROW,RET},[*common,eq(x[5],bv(29)),eq(x[17],bv(-5408)),eq(x[15],row),eq(x[14],add(row,bv(8)))]
    if block=="return":return RET,{-1},[ule(x[2],bv(BASE-16)),eq(op("bvand",x[2],bv(15)),bv(0)),
                                         eq(op("bvand",x[1],bv(3)),bv(0))]
    raise ValueError(block)
def expected(block,q,v,m):
    x=names();old="memory";j=x[13];rem=x[16];d=x[6];row=rowptr(j);p=ptr(row,rem,d)
    required={};mem=old;extra=[];clobber=set()
    if block=="entry":
        a=sub(x[2],bv(16));mem=store(store(old,add(a,bv(8)),x[8],8),a,x[9],8)
        required={2:a,13:bv(0),14:bv(BASE+28*5408+8),15:bv(BASE+28*5408),16:bv(337),17:bv(-5408),5:bv(29)}
    elif block=="outer":
        required={6:bv(0),7:bv(0),28:lim(rem),29:add(ptr(row,rem,bv(0)),bv(8)),30:ptr(row,rem,bv(0))}
    elif block=="probe":
        n=cat(load(old,add(p,bv(8)),8),load(old,p,8));rank=cat(x[11],x[10])
        extra=[ult(rank,n) if q==ACCEPT else neg(ult(rank,n))]
        required={31:load(old,add(p,bv(8)),8)}
        if q==SKIP:required[8]=load(old,p,8)
        else:clobber.add(8)
    elif block=="skip":
        rank=cat(x[11],x[10]);n=cat(x[31],x[8])
        extra=[eq(cat(v[11],v[10]),sub(rank,n)),iff(eq(add(d,bv(1)),lim(rem)),"true" if q==ADV else "false")]
        required={6:add(d,bv(1)),7:add(d,bv(1)),29:sub(x[29],bv(16)),30:sub(x[30],bv(16)),
                  9:ite(ult(x[10],x[8]),bv(1),bv(0))}
        clobber.update([10,11])
    elif block=="accept":
        addr=add(x[12],j);mem=store(old,addr,d,1);required={28:addr,16:sub(rem,d)}
    elif block=="advance":
        jj=add(j,bv(1));required={13:jj,15:sub(row,bv(5408)),14:sub(add(row,bv(8)),bv(5408))}
        extra=[iff(eq(jj,bv(29)),"true" if q==RET else "false")]
    elif block=="return":
        required={8:load(old,add(x[2],bv(8)),8),9:load(old,x[2],8),2:add(x[2],bv(16))}
        extra=[eq(op("bvand",x[1],bv(-2)),x[1])]
    post=[eq(m,mem),*extra]
    for i in range(32):
        if i not in clobber:post.append(eq(v[i],required.get(i,x[i])))
    return land(*post)
def main(z3):
    streams=[]
    for mode,h in [("sign",HS),("verify",H)]:
        raw=(ROOT/"rv/images"/(mode+".code")).read_bytes()
        manifest=json.loads((ROOT/"rv/images/manifest.json").read_text())
        assert sha256(raw).hexdigest()==manifest["images"][mode]["code_sha256"]
        streams.append(raw[h-4096:h-4096+LENGTH])
    assert streams[0]==streams[1] and len(streams[0])==212
    code=struct.unpack("<53I",streams[0]);by={};allpc=set()
    scripts=["(set-logic QF_AUFBV)","(declare-const memory (Array (_ BitVec 64) (_ BitVec 8)))"]
    scripts += [f"(declare-const x{i} (_ BitVec 64))" for i in range(1,32)]
    expectation=[]
    for block in ["entry","outer","probe","skip","accept","advance","return"]:
        start,ends,pre=starts(block);paths=[]
        for q,v,m,cond,checks,pcs in decode_path(code,start,ends,names(),"memory"):
            allpc.update(pcs);path=land(*pre,*cond);post=land(*checks,expected(block,q,v,m))
            # Prove the implication and require a satisfying witness for every path being priced.
            scripts.extend(["(push)",f"(assert {path})","(check-sat)",f"(assert (not {post}))","(check-sat)","(pop)"])
            expectation+=["sat","unsat"];paths.append({"exit_offset":q,"instructions":len(pcs)})
        by[block]=paths
    assert allpc==set(range(0,LENGTH,4))
    CACHE.mkdir(exist_ok=True);generated=CACHE/"digit-blocks.smt2";generated.write_text("\n".join(scripts)+"\n")
    p=subprocess.run([z3,"-T:30",str(generated)],capture_output=True,text=True,timeout=35)
    verdicts=p.stdout.splitlines()
    if p.returncode or verdicts!=expectation or p.stderr:
        raise ValueError((p.returncode,verdicts,p.stderr))
    return {"official_checker":False,"scope":"symbolic blocks of decoder; separate RV semantic model, explicit ABI preconditions",
            "starts":{"sign":hex(HS),"verify":hex(H)},"identical_bytes_sha256":sha256(streams[0]).hexdigest(),
            "instructions":len(code),"all_instructions_covered":True,"blocks":by,"path_satisfiability_checks":len(expectation)//2,
            "postconditions_unsat":len(expectation)//2,"smt_sha256":sha256(generated.read_bytes()).hexdigest(),
            "solver":subprocess.check_output([z3,"--version"],text=True).strip()}
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--z3",default=os.getenv("SHRINCS_Z3",shutil.which("z3") or str(CACHE/"z3")))
    ap.add_argument("--receipt",type=Path);a=ap.parse_args();v=json.dumps(main(a.z3),indent=2)+"\n"
    if a.receipt:a.receipt.write_text(v)
    else:print(v,end="")
