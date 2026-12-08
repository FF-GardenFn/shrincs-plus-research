"""Kernel check the full-width wire round trips against the checked 979-letter alphabet."""
import argparse,json,os,re,subprocess,tempfile
from pathlib import Path
from design import ROOT,HERE,REV,PIN,sha
J="ShrincsGolfCandidate.Joint39";G="ShrincsGolfCandidate.Group39"
def compile_one(lean,build,module,source,names,namespace):
    f=build/(module.replace(".","/")+".lean");f.parent.mkdir(exist_ok=True,parents=True)
    f.write_text(source+"\nset_option format.width 600\n"+"".join(f"#print axioms {namespace}.{n}\n" for n in names))
    r=subprocess.run([lean,"-j1","-M540","-R",str(build),"-o",str(f.with_suffix(".olean")),str(f)],env=dict(os.environ,LEAN_PATH=str(build)),capture_output=True,text=True,timeout=38)
    if r.returncode or r.stderr or ("warning:" in r.stdout and not module.startswith("RiscvZkvm.")):
        raise RuntimeError(module+"\n"+(r.stdout+r.stderr).replace(str(build)+"/","")[:3500])
    ds={}
    for n in names:
        pat=re.escape("'"+namespace+"."+n+"'")+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        matches=list(re.finditer(pat,r.stdout));assert len(matches)==1,(n,r.stdout)
        text=matches[0].group(1);deps=[] if text is None else [s.strip() for s in text.split(",")]
        assert set(deps)<={"propext","Quot.sound","Classical.choice"},(n,deps)
        ds[n]=deps
    return ds
def check(lean):
    version=subprocess.check_output([lean,"--version"],text=True).strip();assert "819816b2" in version
    (ROOT/".cache").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:
        build=Path(td);a=(ROOT/"joint39/Wire.lean").read_text();g=(HERE/"Wire.lean").read_text()
        assert sha(a.encode())==json.loads((ROOT/"joint39/kernel.json").read_text())["source_sha256"][J+".Wire"]
        compile_one(lean,build,J+".Wire",a,[],J)
        names=re.findall(r"^theorem (\w+)",g,re.M)
        facts=compile_one(lean,build,G+".Wire",g,names,G)
    return dict(parent=REV,upstream_archive_sha256=PIN,official_checker=False,compiler=version,
        command="python3 -B group39/wire_check.py --receipt group39/wire.json",source_sha256={J+".Wire":sha(a.encode()),G+".Wire":sha(g.encode())},
        theorems=facts,scope="Full 3,312/3,307-byte wire: restoring original residues after honest compression, and re-encoding any representable expansion for arbitrary residues. No oracle correctness assumption in either byte identity.")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,default=ROOT/".cache/lean-mini/bin/lean");p.add_argument("--receipt",type=Path);a=p.parse_args()
    r=check(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps(dict(theorems=len(r["theorems"]),official_checker=False)))
