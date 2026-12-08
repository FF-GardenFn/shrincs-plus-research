"""Replay additional word slices of the same complete verifier as restore-kernel.json."""
import argparse, json, re, struct, tempfile, subprocess, tarfile
import framepath
from pathlib import Path
import rvproof as base
from wireproof import compile_unit, sha

HERE, ROOT, N = base.HERE, base.ROOT, base.N
RANGES = [(0x22e0,0x22f8),(0x2424,0x2434),(0x243c,0x24e0)]
# Never infer a control-flow path from a trace. The proof selects the next
# instruction from actual branch conditions or a proved return-address value.
SITES = [*range(0x22e0,0x22fc,4),*range(0x2424,0x2448,4),*range(0x2454,0x24e4,4)]
def decode(w):
    op=w%128; f=(w>>12)&7; rd=f".x{(w>>7)&31}"; a=f".x{(w>>15)&31}"; b=f".x{(w>>20)&31}"
    iv=w>>20
    if op==0x13 and f in (0,7):return f".{('ADDI' if f==0 else 'ANDI')} {rd} {a} {iv}#12"
    if op==0x13 and f in (1,5) and iv<64:return f".{('SLLI' if f==1 else 'SRLI')} {rd} {a} {iv}#6"
    if op==0x33 and f in (0,6) and w>>25==0:return f".{('ADD' if f==0 else 'OR')} {rd} {a} {b}"
    if op==0x37:return f".LUI {rd} {w>>12}#20"
    if op==0x03 and f==3:return f".LD {rd} {a} {iv}#12"
    if op==0x23 and f==3:return f".SD {a} {b} {((w>>25)<<5)|((w>>7)&31)}#12"
    if op==0x63 and f in (0,1):
        i=((w>>31)<<12)|(((w>>7)&1)<<11)|(((w>>25)&63)<<5)|(((w>>8)&15)<<1)
        return f".{('BEQ' if f==0 else 'BNE')} {a} {b} {i}#13"
    if op==0x6f:
        i=((w>>31)<<20)|(((w>>12)&255)<<12)|(((w>>20)&1)<<11)|(((w>>21)&1023)<<1)
        return f".JAL {rd} {i}#21"
    if op==0x67 and f==0:return f".JALR {rd} {a} {iv}#12"
    if w==0x73:return ".ECALL"
    raise ValueError(hex(w))

def fetch_unit(code):
    hdr=("import "+N+".Fetch\nimport Init.Data.List.Nat.TakeDrop\nnamespace "+N+
         "\nopen RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv\nset_option maxRecDepth 16384\n")
    idx=lambda pc:(pc-4096)//4
    words=struct.unpack(f"<{len(code)//4}I",code);ops={};units={}
    for lo,hi in RANGES:
        k=idx(lo);n=(hi-lo)//4+1;name=f"span{lo:x}"
        if lo==0x243c:
            body=hdr+"""private theorem span243c_get (i : Nat) (h : i<60) :
    (verifyImage []).code[1295+i]? = middle0[i]? := by
  have z : callWord.length=1 := rfl
  have m : i<middle0.length := h
  have ml : i<(middle0++(middle60++middle120)).length := by rw [List.length_append]; omega
  change (prefixWords++restoreWords)[1295+i]?=_
  rw [List.getElem?_append_left (by rw [prefix_length]; omega : 1295+i < prefixWords.length)]
  change (front++(callWord++middle))[1295+i]?=_
  rw [List.getElem?_append_right (by rw [front_length]; omega : front.length ≤ 1295+i), front_length]
  rw [show 1295+i-1294=1+i by omega, List.getElem?_append_right (by rw [z]; omega : callWord.length ≤ 1+i), z]
  rw [show 1+i-1=i by omega]
  unfold middle
  rw [List.getElem?_append_left ml, List.getElem?_append_left m]
"""
        else:
            body=hdr+base.literal(name,words[k:k+n])
            body+=(f"private theorem {name}_exact : (((verifyImage []).code.drop {k}).take {n})={name} := by decide +kernel\n"
                   f"private theorem {name}_get (i : Nat) (h : i<{n}) : (verifyImage []).code[{k}+i]?={name}[i]? := by\n"
                   "  rw [← List.getElem?_drop, ← List.getElem?_take_of_lt h, "+name+"_exact]\n")
        for pc in (x for x in SITES if lo<=x<=hi):
            j=idx(pc)-k;op=decode(words[idx(pc)]);ops[hex(pc)]=op
            body+=(f"theorem word{pc:x} (d : List Byte) (s : MachineState) (h : s.pc=0x{pc:x}#64) :\n"
                   f"    fetch (verifyImage d) s=some (.base ({op})) := by\n  unfold fetch\n  rw [h]\n"
                   f"  change (match (verifyImage []).code[{k}+{j}]? with | some w => decodeInstruction w | none => none)=_\n"
                   f"  rw [{name}_get {j} (by decide)];rfl\n")
        units[N+"."+name.title()]=body+"end "+N+"\n"
    units[N+".TerminalFetch"]="".join("import "+k+"\n" for k in units)
    return units,ops

def check(dev=False):
    lean=ROOT/".cache/lean-mini/bin/lean"
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    old=json.loads((HERE/"restore-kernel.json").read_bytes());assert old["compiler"]==version
    code=(HERE/"images/verify.code").read_bytes()
    assert sha(code)==old["code_sha256"]==base.CODE and sha((HERE/"images/verify.data").read_bytes())==old["data_sha256"]==base.DATA
    assert sha((HERE/"rvproof.py").read_bytes())==old["source_sha256"]["rvproof.py"]
    deps,steps,pins=base.pinned.trusted();assert pins==old["pinned_declarations_sha256"]
    oldunits=deps|{N+".Steps":steps.replace(base.pinned.N,N)}|base.word_units(code)|{N+".Restore":(HERE/"Restore.lean").read_text()}
    fetch,ops=fetch_unit(code)
    lock=json.loads((ROOT/"sources/PROMOTION-2888-370.json").read_bytes())
    arc=ROOT/"sources"/lock["archive"]
    assert sha(arc.read_bytes())==old["parent_archive_sha256"]==lock["archive_sha256"]
    with tarfile.open(arc) as tar:
        rs=base.pinned.get(tar,"ShrincsGolf/Riscv.lean")
        assert sha(rs)==old["official_sources_sha256"]["ShrincsGolf/Riscv.lean"]
        vf=base.pinned.decl(rs.decode(),"hashArgumentsValid")
    contract="import ShrincsGolf.Riscv\nnamespace ShrincsGolf.Riscv\nopen RiscvZkvm.Rv64\n"+vf+"end ShrincsGolf.Riscv\n"
    new={**fetch,N+".Reader":(HERE/"Reader.lean").read_text(),N+".HashContract":contract,
         N+".FrameBase":framepath.unit(N,"",["Reader","HashContract"],framepath.READY),
         N+".FrameLeft":framepath.branch(N,ops,False),N+".FrameRight":framepath.branch(N,ops,True),
         N+".FrameLink":framepath.unit(N,"",["FrameLeft","FrameRight"],framepath.LINK)}
    def build(d):
        hs,cs={},{}
        for k,b in (({} if dev else oldunits)|new).items():
            ns=N
            fallback=(str(d)+":"+str(ROOT/".cache/ss-digits-work")) if dev else str(d)
            obj=d/(k.replace(".","/")+".olean");stamp=d/(k+".dev.json")
            key=sha(json.dumps([version,b,[hs[x] for x in re.findall(r"^import ([.\w]+)",b,re.M) if x in hs],old["generated_modules_sha256"]]).encode())
            if dev and obj.is_file() and stamp.is_file() and (saved:=json.loads(stamp.read_bytes()))["key"]==key:
                dig,ax=saved["digest"],saved["axs"]
            else:
                dig,ax=compile_unit(lean,d,k,b,ns=ns,libpath=fallback)
                if dev:stamp.write_text(json.dumps(dict(key=key,digest=dig,axs=ax)))
            if k in oldunits:assert dig==old["generated_modules_sha256"][k]
            if k in new:cs.update(ax)
            hs[k]=dig
        return hs,cs
    if dev:
        d=ROOT/".cache/match15-rvdev";d.mkdir(exist_ok=True);hs,cs=build(d)
    else:
        with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:hs,cs=build(Path(tmp))
    return dict(command="python3 -B match15/terminalproof.py",compiler=version,native_arguments=old["native_arguments"],
                signed_image_revision=old["signed_image_revision"],parent_revision=old["parent_revision"],
                parent_archive_sha256=old["parent_archive_sha256"],restore_receipt_sha256=sha((HERE/"restore-kernel.json").read_bytes()),
                code_sha256=base.CODE,data_sha256=base.DATA,decoded=ops,
                source_sha256={k:sha((HERE/k).read_bytes()) for k in ("Reader.lean","terminalproof.py","framepath.py")},
                generated_modules_sha256=hs,checked_declarations=cs,
                scope="From PC 0x2424 to the ready HASH ECALL at 0x24e0 on either physical side: 54/53 ordinary cycles, all eight little-endian words in order, valid one-block syscall and reconstructed sibling. Applies to arbitrary words satisfying the stated register/array contract; this stops before the syscall executes. Unpacker, physical traversal, return to caller and whole certificate remain open.",official_checker=False,official_score=None)

if __name__=="__main__":
    p=argparse.ArgumentParser();g=p.add_mutually_exclusive_group();g.add_argument("--record",action="store_true");g.add_argument("--development",action="store_true");args=p.parse_args()
    r=check(args.development);dst=HERE/"terminal-kernel.json"
    if args.record:dst.write_text(json.dumps(r,indent=2)+"\n")
    elif not args.development:assert json.loads(dst.read_bytes())==r
    print(len(r["checked_declarations"]),"terminal path declarations checked")
