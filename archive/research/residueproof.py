"""Local kernel check for the first-public-hit counting lemma; no VM or upstream transfer."""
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
def run():
    lean=ROOT/".cache/lean-mini/bin/lean";ver=subprocess.check_output([lean,"--version"],text=True).strip()
    assert "819816b2" in ver
    ns=NS+".Residue";s=(HERE/"Residue.lean").read_text()
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:
        mod,decls=compile_unit(lean,Path(tmp),ns,s,ns=ns)
    assert {"actual_count","partition","one_label_cap","probe_cap"}<=decls.keys()
    rule=json.loads((ROOT/"sources/PROMOTION-2889-365.json").read_bytes())
    return dict(command="python3 -B research/residueproof.py",compiler=ver,definitions_sha256=sha(s.encode()),
        audited_source_module_sha256=mod,driver_sha256=sha(Path(__file__).read_bytes()),
        compilation_helper_sha256=sha((ROOT/"enum15/full/wireproof.py").read_bytes()),
        comparison_revision=rule["promoted"],declarations=decls,
        scope="Finite independent answer tapes with a first-public-hit selector and equal target multiplicities. No adaptive oracle, machine or full challenge theorem.",official_checker=False)
if __name__=="__main__":
    arg=argparse.ArgumentParser();arg.add_argument("--record",action="store_true");a=arg.parse_args()
    res=run();p=HERE/"residue-kernel.json"
    if a.record:p.write_text(json.dumps(res,indent=2)+"\n")
    else:assert json.loads(p.read_bytes())==res
    print(len(res["declarations"]),"kernel-checked residue lemmas")
