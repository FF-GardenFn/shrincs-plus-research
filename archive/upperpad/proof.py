"""Offline kernel check for the exact UpperPad7 wire and finite retry arithmetic."""
import argparse,json,sys,tarfile,tempfile,subprocess
from pathlib import Path
from parent import HERE,ROOT,sh
sys.path.insert(0,str(ROOT/"enum15/full"))
from wireproof import compile_unit,NS
U=NS+".UpperPad";R=NS+".Root20"
def check():
    lean=ROOT/".cache/lean-mini/bin/lean";ver=subprocess.check_output([lean,"--version"],text=True).strip()
    assert "819816b2" in ver
    src=ROOT/"root20";old=json.loads((src/"kernel.json").read_bytes());pin=json.loads((ROOT/"sources/PROMOTION-2888-370.json").read_bytes())
    arc=ROOT/"sources"/pin["archive"];assert sh(arc.read_bytes())==pin["archive_sha256"]
    with tarfile.open(arc) as a:
        base="shrincs.golf-"+pin["promoted"]+"/submission/ShrincsGolfCandidate/Bgs4/"
        sections={f:a.extractfile(base+f+".lean").read() for f in ("Params","Scheme","Wire")}
    params=sections["Params"].decode()
    for clause in ("BIT_PAD        : Nat := 23103","HMSG_CARRY_RAW_BITS : Nat := 106","HMSG_CARRY_SLOT     : Nat := 39","HMSG_CARRY_T        : Nat := 82014","VERIFY_MAX_BLOCKS : Nat := 2367"):
        assert clause in params
    signed=json.loads((HERE/"vectors/receipt.json").read_bytes())
    assert signed["parent_revision"]==pin["promoted"] and len(signed["vectors"])==4
    compiled={};decls={};sources={}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:
        d=Path(td)
        for f in ("Language","AlphabetCount","Fiber","RootDigits","RootMoment","PadWire","PadRetry"):
            gen= f in ("Language","AlphabetCount","Fiber");last=f.startswith("Pad")
            name=f if gen else (U if last else R)+"."+f
            file=(ROOT/"enum15" if gen else HERE if last else src)/(f+".lean");body=file.read_text()
            h,cs=compile_unit(lean,d,name,body,ns=U if last else R)
            compiled[f]=h;sources[f]=sh(body.encode())
            if last:decls.update(cs)
            else:assert h==old["modules_sha256"][f]
    return dict(command="python3 -B upperpad/proof.py",native_arguments=["-j1","-M540","38s per module"],compiler=ver,image_revision="52842c56397ba1985a0b5eebcc494213bd05642a",parent_revision=pin["promoted"],archive_sha256=pin["archive_sha256"],upstream_source_sha256={k:sh(v) for k,v in sections.items()},source_sha256={**sources,"proof.py":sh(Path(__file__).read_bytes())},component_receipt_sha256=sh((src/"kernel.json").read_bytes()),image_manifest_sha256=sh((HERE/"images/manifest.json").read_bytes()),vector_receipt_sha256=sh((HERE/"vectors/receipt.json").read_bytes()),module_sha256=compiled,declarations=decls,scope="Mathematical wire bijection, logical/physical indices, exact known-bit fibre, deterministic charge arithmetic, rational upper bound on finite exhaustion and coefficients of the keygen exponential moment under the specified per-history hazard. No full oracle/cost refinement, SUF security theorem, executable all-input bound or official score.",official_checker=False,official_score=None)
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--record",action="store_true");args=a.parse_args();r=check();dest=HERE/"kernel.json"
    if args.record:dest.write_text(json.dumps(r,indent=2)+"\n")
    else:assert json.loads(dest.read_bytes())==r
    print(len(r["declarations"]),"UpperPad7 component declarations")
