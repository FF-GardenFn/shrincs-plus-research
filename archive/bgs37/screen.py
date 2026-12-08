"""Check the BGS37 resource screen against the actual promoted parameters. No new signer is claimed."""
import argparse,hashlib,json,os,re,subprocess,tarfile,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent
def sha(b):return hashlib.sha256(b).hexdigest()
def run(lean):
    lock=json.loads((ROOT/"sources/PROMOTION-2997.json").read_bytes());rev=lock["promoted"]
    archive=ROOT/"sources"/lock["archive"];assert sha(archive.read_bytes())==lock["archive_sha256"]
    with tarfile.open(archive) as t:
        def src(name):
            return t.extractfile(f"shrincs.golf-{rev}/submission/ShrincsGolfCandidate/Bgs4/{name}.lean").read()
        pin={k:sha(src(k)) for k in ("Params","Wire","CompactWire","Certificate")}
        p=src("Params").decode();wire=src("Wire").decode();fmt=src("CompactWire").decode()
        assert re.search(r"^def VERIFY_MAX_BLOCKS : Nat := 2441$",p,re.M)
        assert re.search(r"^def OFF_CTR\s+: Nat := 2983 ",p,re.M)
        assert "abbrev Short := Bytes 2997" in fmt
        assert "abbrev compactT := BitVec 25 × BitVec 19 × BitVec 19 × BitVec 18 × BitVec 20 × BitVec 11" in fmt
        for n in ("wireHMsg","wireHWots"):
            assert re.search(r"^def "+n+r" [^\n]+ :=\s*mkQuery 1 ",wire,re.M)
    version=subprocess.check_output([lean,"--version"],text=True).strip();assert "819816b2" in version
    (ROOT/".cache").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT/".cache")as td:
        proof=(HERE/"Feasible.lean").read_text()
        names=re.findall(r"^theorem (\w+)",proof,re.M);ns="ShrincsGolfCandidate.Bgs37Screen."
        source=Path(td)/"Feasible.lean"
        source.write_text(proof+"\nset_option format.width 600\n"+"".join("#print axioms "+ns+n+"\n"for n in names))
        p=subprocess.run([lean,"-j1","-M540","-R",td,"-o",str(source.with_suffix(".olean")),str(source)],env=dict(os.environ,LEAN_PATH=td),capture_output=True,text=True,timeout=20)
        if p.returncode or p.stderr or "warning:" in p.stdout:raise RuntimeError((p.stdout+p.stderr)[:2000])
        facts={}
        for n in names:
            expr=re.escape("'"+ns+n+"'")+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
            hits=list(re.finditer(expr,p.stdout));assert len(hits)==1
            xs=hits[0].group(1);v=[] if xs is None else [a.strip() for a in xs.split(",")]
            assert set(v)<={"propext","Quot.sound","Classical.choice"};facts[n]=v
    return dict(parent=rev,archive_sha256=lock["archive_sha256"],source_sections_sha256=pin,compiler=version,
        command="python3 -B bgs37/screen.py --receipt bgs37/receipt.json",lean_source_sha256=sha(proof.encode()),
        theorems=facts,official_checker=False,new_image_built=False,new_signature_measured=False,
        current_bytes=2997,proposed_bytes=2996,parent_blocks=2441,window_widths=[4,4,4,2,2],
        maximum_extra_probes=11,proposed_block_ceiling=2452,block_limit=2457,
        scope="Arithmetic only under retention of the 2,983-byte BGS prefix and reuse of each winning probe. No signing/completeness, game transfer, execution bound, RV images or qualifying result for 2996.")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,default=ROOT/".cache/lean-mini/bin/lean");p.add_argument("--receipt",type=Path)
    a=p.parse_args();r=run(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps({k:r[k]for k in ("proposed_bytes","proposed_block_ceiling","block_limit","new_signature_measured")}))
