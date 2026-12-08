"""Check every path of the emitted adapters against an independent bit-vector layout. Local Z3 only."""
import argparse,json,struct,subprocess,sys,tarfile
from pathlib import Path
from design import HERE,ROOT,REV,PIN,ARCHIVE,PREFIX,WIDTH,RAD,LOW,COUNT,sha
sys.path.insert(0,str(ROOT/"wct42"))
from adapter_solver import bv,ext,wide,op,cat,sx,jump,branch
sys.path.pop(0)
BASE=80+PREFIX

def model(sign,bad):
    mode="sign" if sign else "verify";raw=(HERE/"images"/(mode+".code")).read_bytes()
    ws=[w[0] for w in struct.iter_unpack("<I",raw)]
    start=1093 if sign else 0;offset=1094 if sign else 826;nbit=120 if sign else 112
    q=["(set-logic QF_BV)","(set-option :timeout 8500)",f"(declare-const input (_ BitVec {nbit}))"]
    def define(name,ty,expr):
        k=f"{name}{len(q)}";q.append(f"(define-fun {k} () {ty} {expr})");return k
    def word(name,expr):return define(name,"(_ BitVec 64)",expr)
    init=[bv(0)]
    for i in range(1,32):
        if sign and i in (5,10):init.append(bv(int(i==5)))
        else:q.append(f"(declare-const init{i} (_ BitVec 64))");init.append(f"init{i}")
    r=init.copy();known={0:0};mem={i:ext("input",i*8,8) for i in range(nbit//8)}
    if not sign:q.append("(declare-const spare (_ BitVec 8))");mem[14]="spare"
    before=mem.copy();cond=[];valid=[];reads=[];writes=[];pcs=[];cycles=0
    if sign:
        pos=0;lo=[];rank=bv(0)
        for w,rad in zip(WIDTH,RAD,strict=True):
            lo.append(ext("input",pos,LOW));h=wide(ext("input",pos+LOW,w-LOW),w-LOW);pos+=w
            rank=word("rank",op("bvadd",op("bvmul",rank,bv(rad)),h))
            valid.append(op("bvult",h,bv(rad)))
        want=cat(lo+[ext(rank,0,17)])
    else:
        z=wide(ext("input",95,17),17);valid.append(op("bvult",z,bv(COUNT)))
        dec=[None]*5
        for i in reversed(range(5)):
            h=op("bvurem",z,bv(RAD[i])) if i else z
            dec[i]=cat([ext("input",LOW*i,LOW),ext(h,0,WIDTH[i]-LOW)])
            if i:z=word("quot",op("bvudiv",z,bv(RAD[i])))
        want=cat(dec)
    pc=start;branches=0
    while True:
        assert pc not in pcs and (pc==start or offset<=pc<len(ws))
        pcs.append(pc);w=ws[pc];rd=w>>7&31;f=w>>12&7;a=w>>15&31;b=w>>20&31;oc=w&127
        t=None;const=None;nxt=pc+1;cycles+=1
        if oc==0x73:
            assert w==0x73;break
        if oc==0x6f:
            assert rd==0;nxt=pc+jump(w)//4
        elif oc==0x63:
            assert f==7;take=bad==branches
            g=op("bvuge",r[a],r[b]);cond.append(g if take else op("not",g))
            if take:nxt=pc+branch(w)//4
            branches+=1
        elif oc==0x37:
            const=sx(w&0xfffff000,32);t=bv(const)
        elif oc in (3,35):
            assert a==31 and known.get(31)==4096 and f==(4 if oc==3 else 0)
            j=4096+sx(w>>20 if oc==3 else ((w>>25)<<5)|(w>>7&31),12)-BASE
            assert 0<=j<15
            if oc==3:
                assert j<nbit//8;reads.append(j);t=wide(mem[j],8)
            else:
                writes.append(j);mem[j]=define("mem","(_ BitVec 8)",ext(r[b],0,8))
        elif oc==19:
            imm=sx(w>>20,12)
            if f==0:
                t=op("bvadd",r[a],bv(imm))
                if a in known:const=known[a]+imm
            elif f==7:t=op("bvand",r[a],bv(imm))
            elif f in (1,5):
                assert w>>26==0;t=op("bvshl" if f==1 else "bvlshr",r[a],bv(w>>20&63))
            else:raise ValueError(hex(w))
        elif oc==51:
            ft=w>>25;fun={(0,0):"bvadd",(0,6):"bvor",(1,0):"bvmul",(1,5):"bvudiv",(1,7):"bvurem"}
            t=op(fun[ft,f],r[a],r[b]);cycles+=3*(ft==1)
        else:raise ValueError(hex(w))
        if rd and t is not None:
            r[rd]=word("reg",t);known.pop(rd,None)
            if const is not None:known[rd]=const%(2**64)
        pc=nxt
        if not sign and pc==822:break
    miss=bad is not None
    assert branches==(bad+1 if miss else len(valid))
    # Identify the exact first failed range test, not merely that some field was out of bounds.
    chosen=valid if not miss else valid[:bad]+[op("not",valid[bad])]
    expected=chosen.copy()
    if miss:
        assert not writes and pc==len(ws)-1
        expected+=[op("=",r[5],bv(1)),op("=",r[10],bv(1))]
    else:
        assert writes==list(range(14 if sign else 15))
        expected.append(op("=",cat([mem[j] for j in writes]),want))
        if sign:
            assert ws[pc]==0x73
            expected+=[op("=",r[5],bv(1)),op("=",r[10],bv(0))]
        else:
            assert pc==822
            scratch={6,7,13,14,15,16,17,19,29,31}
            expected += [op("=",v,bv(0) if i in scratch else bv(4100) if i==1 else init[i]) for i,v in enumerate(r)]
    expected += [op("=",mem[j],v) for j,v in before.items() if j not in writes]
    q += ["(assert "+x+")" for x in cond]
    q += ["(check-sat)","(assert (not (and "+" ".join(expected)+")))","(check-sat)"]
    return "\n".join(q)+"\n",dict(mode=mode,failed_field=bad,steps_including_entry=len(pcs),cycles_including_entry=cycles,
        pc_words=pcs,terminal_word=pc,read_signature_offsets=sorted({PREFIX+j for j in reads}),
        written_signature_offsets=sorted({PREFIX+j for j in writes}),image_sha256=sha(raw))
def run(z):
    rows={}
    for sign,count in [(False,1),(True,5)]:
        for bad in [None,*range(count)]:
            smt,row=model(sign,bad);name=row["mode"]+("_accepted" if bad is None else f"_rejected_{bad}")
            p=subprocess.run([z,"-in","-smt2"],input=smt,text=True,capture_output=True,timeout=22)
            if p.returncode or p.stderr or p.stdout.split()!=["sat","unsat"]:raise RuntimeError(f"{name}: {p.stdout} {p.stderr}")
            rows[name]=dict(**row,path="sat",counterexample="unsat",smt_sha256=sha(smt.encode()))
    assert sha(ARCHIVE.read_bytes())==PIN
    with tarfile.open(ARCHIVE) as t:
        def src(k):return t.extractfile(f"shrincs.golf-{REV}/submission/ShrincsGolfCandidate/Bgs4/Machine/{k}.lean").read().decode()
        whole=src("VerifyProof");dp=src("CodebookHelpers");vt=src("VerTree");pin={k:sha(src(k).encode()) for k in ("VerifyProof","CodebookHelpers","VerTree")}
        assert "(1 + 142 + 1 + cDp + 1 + 119 + 25)" in whole and "cost.cycles ≤ 530300" in whole
        assert "k ≤ 6500 ∧ c ≤ 6500" in dp and "6 + 52 * L + 147 * sumV + (948 + 6 * L) + 186 * height + 5" in vt
    pre=1+142+1+6500+1+119+25;parent_valid=pre+130+530300+1
    extra=rows["verify_accepted"]["cycles_including_entry"]-1
    assert parent_valid==537220 and extra==156
    return dict(parent=REV,source_revision="5470c762372364f3b73fba6610f3fe28480e91d0",archive_sha256=PIN,
        official_checker=False,solver=subprocess.check_output([z,"--version"],text=True).strip(),solver_sha256=sha(Path(z).read_bytes()),
        command="python3 -B bgs37/compact190/adapters.py --receipt bgs37/compact190/adapters.json",paths=rows,
        source_regions_sha256=pin,derived_cycles=dict(core_good_padding=parent_valid,extra_prefix=extra,
        proposed_total=parent_valid+extra,short_wire_limit=596200,conditional=True),
        scope="All 120 input tail bits on sign and 112 on verify, arbitrary initial scratch values and verifier spare byte. "
        "Sign enters the original cleared-padding success HALT with x5=1 and x10=0; invalid fields return failure without stores. "
        "Verify's successful handoff zeroes its ten scratch registers, sets x1=4100 and preserves every other incoming register including SP. "
        "Hence it matches the full initial register file after JAL when the initial scratch registers are zero. Only the listed fixed bytes are accessed. "
        "The symbolic ordinary-instruction model is not a Lean execution proof. The aggregate cycle figure assumes re-instantiation of the parent "
        "routine bounds at V=577; it is not an official whole-program theorem.")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--z3",type=Path,default=ROOT/".cache/z3");p.add_argument("--receipt",type=Path)
    a=p.parse_args();r=run(str(a.z3.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps(dict(paths=len(r["paths"]),conditional_cycles=r["derived_cycles"]["proposed_total"],official_checker=False)))
