"""Replay all-rank WOTS proofs and 84 exact row certificates from the complete Gate16 RV images."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from gateparent import HERE,ROOT,REV,PIN,sha
from gateref import verify
from gatereplay import frames
E=HERE.parent
sys.path.insert(0,str(E))
from codec import PROFILES,NUM,rank
BASE="334eef7a430eefcc8ee875b48a5c6cdd01e98e90"
NS="ShrincsGolfCandidate.Enum15"
LANG=NS+".Language"
ALLOWED={"propext","Quot.sound","Classical.choice"}
CORE=("Fiber","Language","AlphabetCount","TableCertificate","VectorFiber","Profiles","Search")

def compile_unit(lean,d,name,src,ns,extra=()):
    names=re.findall(r"^(?:@\[simp\] )?theorem (\w+)",src,re.M)+list(extra)
    tail="\nset_option format.width 800\n"+"".join(f"#print axioms {ns}.{t}\n" for t in names)
    f=d/(name+".lean");body=(src+tail).encode();f.write_bytes(body)
    p=subprocess.run([lean,"-j1","-M540","-R",d,"-o",f.with_suffix(".olean"),f],
                     timeout=38,env=dict(os.environ,LEAN_PATH=str(d)),capture_output=True,text=True)
    if p.returncode or p.stderr or "warning:" in p.stdout:raise RuntimeError(name+": "+(p.stdout+p.stderr)[:2200])
    ax={}
    for t in names:
        m=re.findall(re.escape(f"'{ns}.{t}'")+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",p.stdout)
        assert len(m)==1,t
        ax[t]=[a.strip() for a in m[0].split(",") if a]
        assert set(ax[t])<=ALLOWED
    return sha(body),ax

def exact_nat(raw):
    # Balanced expression, each leaf contains at most 128 bytes of little-endian source data.
    limbs=[int.from_bytes(raw[i:i+128],"little") for i in range(0,len(raw),128)]
    def tree(cs):
        if len(cs)==1:return hex(cs[0])
        cut=len(cs)//2
        return f"({tree(cs[cut:])} * 2^{1024*cut} + {tree(cs[:cut])})"
    return tree(limbs)

def row_module(image,typ,m,start):
    L,w,s=PROFILES[typ];h=s+1
    ns=LANG+".Tables"
    head=f"import TableCertificate\nnamespace {ns}\nopen {LANG}\nset_option maxRecDepth 8192\nset_option exponentiation.threshold 85000\n"
    intervals=[]
    for a in (0,1):
        offset=start+(2*m+a)*16*h
        raw=image[offset:offset+16*h];assert len(raw)==16*h
        sym=f"row_{typ}_{m}_{a}"
        head+=f"""def {sym} : Nat := {exact_nat(raw)}
theorem {sym}_word : {sym}=prefixWord (2^128) {w} {m} {a} {h} := by decide +kernel
theorem {sym}_every (s : Nat) (hs : s<{h}) :
    digit (2^128) s {sym}=pref (fun k => count {w} {m} k {a}) (s+1) := by
  rw [{sym}_word]
  exact stored_cell _ _ _ _ _ _ (by decide) (by decide) (by decide) hs (by decide)
"""
        intervals.append(dict(offset=offset,bytes=len(raw),sha256=sha(raw),symbol=sym))
    return head+f"end {ns}\n",intervals

def verify_vectors():
    receipt=json.loads((HERE/"vectors/receipt.json").read_bytes())
    rows={}
    for name,case in receipt["vectors"].items():
        sig=(HERE/"vectors"/(name+".sig")).read_bytes()
        assert sha(sig)==case["signature_sha256"]
        tr=bytearray();assert verify(bytes.fromhex(case["public_key"]),bytes.fromhex(case["message"]),sig,tr)
        assert sha(tr)==case["verify"]["ordered_sha256"]
        qs=[b for b in frames(tr) if b[0]==4];assert len(qs)==4
        ranks=[]
        for i,(q,l) in enumerate(zip(qs,case["layers"],strict=True)):
            d=int.from_bytes(hashlib.sha256(q).digest(),"little");u,c=divmod(d%2**136,32768)
            r=(u-1)//489
            assert i==l["layer"] and c==l["carry"] and r==rank(PROFILES[i//2],l["digits"])
            ranks.append(dict(layer=i,rank=str(r),carry=c))
        rows[name]=dict(signature_sha256=sha(sig),trace_sha256=sha(tr),layers=ranks)
    return rows

def run():
    lean=ROOT/".cache/lean-mini/bin/lean";v=subprocess.check_output([lean,"--version"],text=True).strip();assert "819816b2" in v
    parent=ROOT/"sources/golf-1dd11c4.tar.gz";assert sha(parent.read_bytes())==PIN
    upstream={}
    with tarfile.open(parent) as t:
        for f in ("Params.lean","Codebook.lean","Ext2899/BlindProjO2SiteCost.lean"):
            b=t.extractfile(f"shrincs.golf-{REV}/submission/ShrincsGolfCandidate/Bgs4/{f}").read();upstream[f]=sha(b)
            if f=="Params.lean":assert b"def WOTS_HIT_K : Nat := 489" in b
            if f=="Codebook.lean":assert b"theorem card_validWotsX " in b and b"def wotsValidX " in b
    manifests=json.loads((HERE/"images/manifest.json").read_bytes())
    ims={};stores=[]
    for role in ("sign","verify"):
        code=(HERE/"images"/(role+".code")).read_bytes();data=(HERE/"images"/(role+".data")).read_bytes()
        assert sha(code)==manifests["images"][role]["code_sha256"] and sha(data)==manifests["images"][role]["data_sha256"]
        ims[role]={"code_sha256":sha(code),"data_sha256":sha(data),"data_base":2**24-len(data)}
        stores.append(data[:619712])
    image=stores[0];assert stores[1]==image and sha(image)==manifests["table_sha256"]
    hashes,axs,table_rows,core_src={},{},[],{}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as wd:
        d=Path(wd)
        for name in CORE:
            src=(E/(name+".lean")).read_text();core_src[name]=sha(src.encode())
            ns=NS if name=="Fiber" else NS+".Search" if name=="Search" else LANG
            extra={"VectorFiber":["vectorFiber"],"Profiles":["earlyVectorFiber","lateVectorFiber"]}.get(name,[])
            dig,checked=compile_unit(lean,d,name,src,ns,extra)
            hashes[name]=dig;axs.update({ns+"."+k:a for k,a in checked.items()})
        start=0
        for typ,(L,w,s) in enumerate(PROFILES):
            for m in range(L):
                name=f"Table{typ}At{m}";body,rows=row_module(image,typ,m,start)
                dig,checked=compile_unit(lean,d,name,body,LANG+".Tables")
                hashes[name]=dig;axs.update({LANG+".Tables."+k:a for k,a in checked.items()});table_rows.extend(rows)
                if (m+1)%5==0 or m==L-1:print(f"checked physical rows: radix {w}, suffix length 0..{m}",flush=True)
            start+=2*L*(s+1)*16
        assert start==len(image) and len(table_rows)==84 and sum(r["bytes"] for r in table_rows)==len(image)
    return dict(command="python3 -B enum15/gate16/langproof.py",signed_image_revision=BASE,compiler=v,
                native_arguments=["-j1","-M540","-R","<fresh-dir>","-o","<module>.olean","<module>.lean"],
                public_parent_revision=REV,parent_archive_sha256=PIN,parent_sources_sha256=upstream,images=ims,
                source_sha256=core_src,driver_sha256=sha(Path(__file__).read_bytes()),
                physical_table_sha256=sha(image),physical_table_entries=len(image)//16,physical_rows=table_rows,
                table_format="Each row literal is reconstructed from the actual contiguous 16-byte little-endian cells. The two complete images have identical table bytes at offset zero of their respective data sections.",
                module_sha256=hashes,checked_declarations=axs,numeric_profile_sizes=[str(n) for n in NUM],
                signed_vector_checks=verify_vectors(),official_checker=False,official_score=None,
                scope="Exact legal-language counts and two-sided ranks; fixed-target per-vector 256-bit fibers; six-probe lower-bound search on monotone cumulative counts; every cumulative cell of all 84 physical rows. Does not establish the entire emitted unranking loop, caller contracts, whole-program bounds, adaptive game or an official result.")

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");a=p.parse_args()
    r=run();dest=HERE/"language-kernel.json"
    if a.record:dest.write_text(json.dumps(r,indent=2)+"\n")
    else:assert json.loads(dest.read_text())==r
    print(r["physical_table_entries"],"128-bit cells and",len(r["checked_declarations"]),"declarations verified")
