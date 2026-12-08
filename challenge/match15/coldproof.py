"""Native check of the finite cold-trial calculation on the pinned Match15 Reader."""
import argparse, json, subprocess, tarfile, tempfile
from pathlib import Path
from stopproof import ROOT,HERE,N,compile_unit,get,decl,sha

def run(dev=False):
    lean=ROOT/".cache/lean-mini/bin/lean"
    ver=subprocess.check_output([lean,"--version"],text=True).strip()
    old=json.loads((HERE/"stopped-kernel.json").read_bytes())
    assert ver==old["compiler"]
    p=json.loads((ROOT/"sources/PROMOTION-2888-370.json").read_bytes())
    a=ROOT/"sources"/p["archive"]
    assert sha(a.read_bytes())==old["archive_sha256"]
    with tarfile.open(a) as t:
        src="import Init\nnamespace ShrincsGolf\n"+decl(get(t,"ShrincsGolf/Parameters.lean").decode(),"Bytes")+"\n"+decl(get(t,"ShrincsGolf/Oracle.lean").decode(),"Query")+"\nend ShrincsGolf\n"
    def build(d):
        if not dev or not (d/"PinnedQuery.olean").exists():
            assert compile_unit(lean,d,"PinnedQuery",src)[0]==old["modules_sha256"]["PinnedQuery"]
            assert compile_unit(lean,d,N+".Stopped",(HERE/"Stopped.lean").read_text(),ns=N)[0]==old["modules_sha256"]["Stopped"]
        units={};checks={}
        for name in ("Cold","ColdHistory","ColdRectangle"):
            units[name],axs=compile_unit(lean,d,N+"."+name,(HERE/(name+".lean")).read_text(),ns=N)
            assert not checks.keys() & axs.keys()
            checks.update(axs)
        return units,checks
    if dev:
        d=ROOT/".cache/match15-colddev";d.mkdir(exist_ok=True);digest,checked=build(d)
    else:
        with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:digest,checked=build(Path(td))
    return dict(command="python3 -B match15/coldproof.py",compiler=ver,signed_image_revision=old["signed_image_revision"],parent=old["parent"],parent_archive_sha256=old["archive_sha256"],source_sha256={k:sha((HERE/k).read_bytes()) for k in ("Cold.lean","ColdHistory.lean","ColdRectangle.lean","coldproof.py","Stopped.lean","stopped-kernel.json","tree15.py","match.c")},module_sha256=digest,checked_declarations=checked,official_checker=False,official_score=None)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--dev",action="store_true");p.add_argument("--record",action="store_true");a=p.parse_args()
    assert not (a.dev and a.record)
    r=run(a.dev);dst=HERE/"cold-kernel.json"
    if a.record:dst.write_text(json.dumps(r,indent=2)+"\n")
    elif not a.dev:assert r==json.loads(dst.read_bytes())
    print(len(r["checked_declarations"]),"cold-trial declarations checked")
