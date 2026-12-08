"""Check the #356/Enum15 wire composition and the actual gate mismatch on both prior signatures."""
import argparse
import json
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"full"))
from reference import CARRY_SLOTS,fields,raw_width
from wireproof import ROOT,NS,BASE,compile_unit,sha
from hashlib import sha256

def run():
    pin=json.loads((ROOT/"sources/PROMOTION-2890-356.json").read_text());pr=pin["promoted"]
    ar=ROOT/"sources"/pin["archive"];assert sha(ar.read_bytes())==pin["archive_sha256"]
    comp={}
    with tarfile.open(ar) as t,tarfile.open(ROOT/"sources/golf-658f5ff.tar.gz") as old:
        def src(a,k):return a.extractfile(next(m for m in a if m.isfile() and m.name.endswith("/"+k))).read()
        p=src(t,"Bgs4/Params.lean").decode();co=src(t,"Bgs4/SchemeCodec.lean").decode();g=src(t,"Bgs4/GateCarry.lean").decode()
        assert 'def GC_SLOT : Nat := 39' in p and 'def MERKLE_GC_LO : Nat := 105' in p and 'def GC_BITS : Nat := 16' in p
        assert 'def gcStripSig' in co and 'def gcSpliceSig' in co and 'gate40 a / 2 ^ 24' in g
        for f in ("Bgs4/Codebook.lean","Bgs4/Ext2899/D180/Codebook.lean","Bgs4/D180Sel.lean",
                  "ShrincsGolf/Parameters.lean","ShrincsGolf/Statements.lean","ShrincsGolf/Riscv.lean"):
            v=src(t,f);assert v==src(old,f);comp[f]=sha(v)
        for f in ("Bgs4/Params.lean","Bgs4/SchemeCodec.lean","Bgs4/GateCarry.lean"):
            comp[f]=sha(src(t,f))
    off=1184+sum(raw_width(i) for i in range(180))
    assert 141+39==180 and 180 not in CARRY_SLOTS and off==23005 and raw_width(180)==121
    prior=json.loads((HERE.parent/"full/vectors/receipt.json").read_text())
    trials={}
    for name,row in prior["vectors"].items():
        sig=(HERE.parent/"full/vectors"/(name+".sig")).read_bytes()
        assert sha(sig)==row["signature_sha256"]
        w=int.from_bytes(sig,"little");_,nodes=fields(sig)
        _,low=divmod(w,2**off);c=(w>>off)%65536;upper=w>>(off+16)
        cut=upper*2**off+low
        assert c==nodes[180]%65536 and ((cut>>off)*2**(off+16)+c*2**off+cut%2**off)==w
        assert nodes[180]>>121==(nodes[180]>>16)>>105
        p=(3).to_bytes(8,"little")+nodes[12].to_bytes(16,"little")+bytes.fromhex(row["message"])+bytes(8)
        h=int.from_bytes(sha256(p).digest(),"little");gate=(h%(1<<27)) | (((h>>115)&8191)<<27)
        assert gate<15441834 and gate>>24==0 and c!=0
        trials[name]=dict(original_signature_sha256=sha(sig),projection_bytes=2889,
            projection_sha256=sha(cut.to_bytes(2889,"little")),omitted_node_fragment=c,
            hash_gate_fragment=gate>>24,gate_matches=False)
    lean=ROOT/".cache/lean-mini/bin/lean";v=subprocess.check_output([lean,"--version"],text=True).strip();assert "819816b2" in v
    source=(HERE/"GateWire.lean").read_text();module=NS+".Gate16.GateWire"
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:
        digest,checked=compile_unit(lean,Path(td),module,source,ns=NS+".Gate16")
    return dict(command="python3 -B enum15/gate16/screen.py",compiler=v,signed_image_revision=BASE,
                public_parent_revision=pr,source_archive_sha256=pin["archive_sha256"],upstream_sources_sha256=comp,
                sources_sha256={f:sha((HERE/f).read_bytes()) for f in ("GateWire.lean","screen.py")},
                kernel_driver_sha256=sha((HERE.parent/"full/wireproof.py").read_bytes()),
                checked_module_sha256=digest,checked_declarations=checked,projected_fixture_checks=trials,
                proposed_bytes=2889,verification_cycle_ceiling=577800,verification_compression_ceiling=2369,
                scope="Wire projection and its inverse given the missing fragment only. The two projected old vectors fail the new required gate; neither is a 2,889-byte signature. No combined signer, verifier, adaptive game or official result is inferred.",
                official_checker=False,official_score=None)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");a=p.parse_args()
    r=run();target=HERE/"screen.json"
    if a.record:target.write_text(json.dumps(r,indent=2)+"\n")
    else:assert json.loads(target.read_text())==r
    print(len(r["checked_declarations"]),"wire theorems; projected gate checks:",[(k,x["omitted_node_fragment"],x["hash_gate_fragment"]) for k,x in r["projected_fixture_checks"].items()])
