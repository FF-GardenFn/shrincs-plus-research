"""Kernel-check the stopped oracle transcript law and the concrete Match15 reader."""
import argparse, json, subprocess, sys, tarfile, tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent
sys.path.insert(0,str(ROOT/"enum15/full"));from wireproof import compile_unit,sha
sys.path.insert(0,str(ROOT/"wct"));from source import get,decl
N="ShrincsGolfCandidate.Enum15.Full.Match15"
def run():
    lean=ROOT/".cache/lean-mini/bin/lean";ver=subprocess.check_output([lean,"--version"],text=True).strip();assert "819816b2" in ver
    p=json.loads((ROOT/"sources/PROMOTION-2888-370.json").read_bytes());a=ROOT/"sources"/p["archive"]
    assert sha(a.read_bytes())==p["archive_sha256"]
    with tarfile.open(a) as tar:
        param=get(tar,"ShrincsGolf/Parameters.lean").decode();oracle=get(tar,"ShrincsGolf/Oracle.lean").decode()
        core="import Init\nnamespace ShrincsGolf\n"+decl(param,"Bytes")+"\n"+decl(oracle,"Query")+"\nend ShrincsGolf\n"
        api={k:sha(decl(oracle,k).encode()) for k in ("Query","withRandomOracle","hashCost","countedOracle")}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:
        d=Path(td);h0,_=compile_unit(lean,d,"PinnedQuery",core)
        hb,checked=compile_unit(lean,d,N+".Stopped",(HERE/"Stopped.lean").read_text(),ns=N)
    return dict(command="python3 -B match15/stopproof.py",compiler=ver,signed_image_revision="7f61f422430422183babfc06ce4e3597ef71b849",
                native_arguments=["-j1","-M540","38s per module"],parent=p["promoted"],archive_sha256=p["archive_sha256"],contract_oracle_declaration_sha256=api,
                source_sha256={k:sha((HERE/k).read_bytes()) for k in ("Stopped.lean","stopproof.py","tree15.py","match.c","images/manifest.json")},
                modules_sha256={"PinnedQuery":h0,"Stopped":hb},checked_declarations=checked,
                scope="Two-sided equivalence between compatible full tables and the product of per-query raw cells for any projected stopped observation path. Instantiated with the actual Query type, concrete post-build Match15 frames, distinct-label search, both caps and paid replay. No VCVio probability bridge, full machine refinement, reduced-node binding or adaptive security theorem.",official_checker=False,official_score=None)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");args=p.parse_args();r=run();dst=HERE/"stopped-kernel.json"
    if args.record:dst.write_text(json.dumps(r,indent=2)+"\n")
    else:assert r==json.loads(dst.read_bytes())
    print(len(r["checked_declarations"]),"stopped-transcript declarations checked")
