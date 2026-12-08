"""Clean local Lean kernel check of the Root20 format and conditional query accounting."""
import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/"enum15/full"))
from wireproof import compile_unit,sha,NS
N=NS+".Root20"
def compare_tables():
    prev=ROOT/"enum15/gate16";receipt=prev/"language-kernel.json";rr=json.loads(receipt.read_bytes())
    manifest=json.loads((HERE/"images/manifest.json").read_bytes())
    tested={}
    for role in ("sign","verify"):
        a=(prev/"images"/(role+".data")).read_bytes();b=(HERE/"images"/(role+".data")).read_bytes()
        assert sha(a)==rr["images"][role]["data_sha256"] and sha(b)==manifest["images"][role]["data_sha256"]
        off=0
        for j,row in enumerate(rr["physical_rows"]):
            kind=int(j>=40);index=j-(40 if kind else 0);m,allow=divmod(index,2)
            assert row["symbol"]==f"row_{kind}_{m}_{allow}"
            n=(401 if kind else 522)*16;o=row["offset"];raw=a[o:o+row["bytes"]]
            assert len(raw)==(403 if kind else 525)*16 and sha(raw)==row["sha256"]
            assert b[off:off+n]==raw[:n]
            off+=n
        assert off==616384 and sha(b[:off])==manifest["table_sha256"]
        tested[role]=dict(cells=off//16,bytes=off,rows=len(rr["physical_rows"]),sha256=sha(b[:off]))
    return dict(previous_receipt_sha256=sha(receipt.read_bytes()),exact_row_prefixes=tested)

def run():
    lean=ROOT/".cache/lean-mini/bin/lean";ver=subprocess.check_output([lean,"--version"],text=True).strip()
    assert "819816b2" in ver
    ctl=ROOT/"enum15/full/Canonical.lean";old=json.loads((ROOT/"enum15/full/wire-kernel.json").read_bytes())
    pr=ROOT/"sources/PROMOTION-2890-356.json";r=json.loads((HERE/"vectors/receipt.json").read_bytes())
    assert len(r["vectors"])==4 and r["images"]["signature_bytes"]==2888
    inherited=ROOT/"enum15/gate16/language-kernel.json";lang=json.loads(inherited.read_bytes())
    grid=compare_tables()
    hashes={};checks={}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:
        d=Path(tmp);h,cs=compile_unit(lean,d,"Canonical",ctl.read_text())
        hashes["Canonical"]=h
        assert h in old["generated_modules_sha256"].values()
        for f in ("Language","AlphabetCount","Fiber"):
            body=(ROOT/("enum15/"+f+".lean")).read_text()
            assert lang["source_sha256"][f]==sha(body.encode())
            h,_=compile_unit(lean,d,f,body,ns=N);hashes[f]=h
        for f in ("RootWire","RootScan","RootDigits","RootCost","RootRelabel","RootMoment"):
            body=(HERE/(f+".lean")).read_text();h,cs=compile_unit(lean,d,N+"."+f,body,ns=N)
            hashes[f]=h;checks.update(cs)
    return dict(command="python3 -B root20/proof.py",compiler=ver,compiler_arguments=["-j1","-M540","38s per module"],
        image_revision="56a16f14dba18a92eb40f0aed659097cfb41fa7d",public_comparison_revision=json.loads(pr.read_bytes())["promoted"],
        vector_receipt_sha256=sha((HERE/"vectors/receipt.json").read_bytes()),image_manifest_sha256=sha((HERE/"images/manifest.json").read_bytes()),
        source_sha256={f:sha((HERE/f).read_bytes()) for f in ("RootWire.lean","RootScan.lean","RootDigits.lean","RootCost.lean","RootRelabel.lean","RootMoment.lean","proof.py")},
        imported_mixed_radix_source_sha256=sha(ctl.read_bytes()),compilation_driver_sha256=sha((ctl.parent/"wireproof.py").read_bytes()),modules_sha256=hashes,
        physical_table_transport=grid,declarations=checks,scope="Actual-width mathematical wire and partial-quotient guard; exact WOTS fixed-vector/label fibres, first-hit rank/index preservation under an accepted-label involution and disclosed-table agreement; fresh counter-miss tails and rational moment coefficients; structural compression schedule on decoded WOTS vectors, honest bounded terminal selection and conditional fixed-oracle transcript/charge transfer. All 38,524 records per RV image are exact row prefixes of the prior kernel-checked table. The keygen call-floor model and companion cost arithmetic are not machine or game refinement theorems. No official security, resource or checker result.",official_checker=False,official_score=None)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");a=p.parse_args()
    r=run();out=HERE/"kernel.json"
    if a.record:out.write_text(json.dumps(r,indent=2)+"\n")
    else:assert json.loads(out.read_bytes())==r
    print(len(r["declarations"]),"kernel-checked Root20 declarations")
