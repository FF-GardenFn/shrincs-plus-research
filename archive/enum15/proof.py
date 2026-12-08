"""Recheck the exact finite fibers, table-patch law and canonical sibling fields using native Lean."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import tarfile
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
NS = "ShrincsGolfCandidate.Enum15."
ALLOW = {"propext", "Classical.choice", "Quot.sound"}

def sha(buf):
    return hashlib.sha256(buf).hexdigest()

def run():
    lean = ROOT / ".cache/lean-mini/bin/lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "819816b2" in version
    pin = json.loads((ROOT / "sources/PROMOTION-2892-338.json").read_text())
    archive = ROOT / "sources" / pin["archive"]
    assert sha(archive.read_bytes()) == pin["archive_sha256"]
    source = {}
    with tarfile.open(archive) as arc:
        base = f"shrincs.golf-{pin['promoted']}/submission/ShrincsGolfCandidate/Bgs4/"
        for name in ("Params.lean", "Codebook.lean", "Ext2899/D180/Codebook.lean",
                     "Scheme.lean", "SchemeCodec.lean", "Machine/VerifyProof.lean",
                     "Ext2899/BlindProjO2SiteCost.lean"):
            raw = arc.extractfile(base + name).read()
            source[name] = sha(raw)
        lines = raw.decode().splitlines()
        line = next(i for i, ln in enumerate(lines, 1) if
                    "exact probEvent_uniform_decodeHWotsTarget_le" in ln and 1000 < i < 1050)
        assert any("auth0CarryOf sv.2 w" in l for l in lines[line-10:line])
    results, modules = {}, {}
    with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as wd:
        for name in ("Fiber", "Wire"):
            src = (HERE / (name + ".lean")).read_text()
            names = re.findall(r"^(?:@\[simp\] )?theorem (\w+)", src, re.M)
            if name == "Fiber":
                names.extend(["pairFiber", "targetFiber"])
            assert names
            modules[name] = sha(src.encode())
            tail = "\nset_option format.width 800\n" + "".join(
                "#print axioms " + NS + t + "\n" for t in names)
            f = Path(wd) / (name + ".lean")
            f.write_text(src + tail)
            p = subprocess.run([lean, "-j1", "-M540", "-R", wd, "-o", f.with_suffix(".olean"), f],
                               env=dict(os.environ, LEAN_PATH=wd), timeout=38, capture_output=True, text=True)
            if p.returncode or p.stderr or "warning:" in p.stdout:
                raise RuntimeError(name + ": " + (p.stdout + p.stderr)[:2200])
            for t in names:
                m = re.findall(re.escape("'" + NS + t + "'") +
                               r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", p.stdout)
                assert len(m) == 1, t
                ax = [x.strip() for x in m[0].split(",") if x]
                assert set(ax) <= ALLOW, (t, ax)
                results[t] = ax
    return dict(command="python3 -B enum15/proof.py", compiler=version,
                native_arguments=["-j1","-M540","-R","<fresh-dir>","-o","<module>.olean","<module>.lean"],
                parent_revision=pin["promoted"], parent_archive_sha256=pin["archive_sha256"],
                parent_sources_sha256=source, fixed_target_consumer={
                    "file":"Ext2899/BlindProjO2SiteCost.lean", "line":line,
                    "meaning":"The carry is fixed by sv before sampling the independent answer y."},
                source_sha256=modules, replay_sha256=sha(Path(__file__).read_bytes()),
                checked_declarations=results, official_checker=False, official_score=None,
                scope="Exact finite isomorphisms on 256-bit answers, fixed-target first hit on an addressed table, canonical siblings and integer layout; no unranker refinement, adaptive game or whole-machine theorem.")

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--record", action="store_true")
    args = ap.parse_args()
    r = run()
    path = HERE / "kernel.json"
    if args.record:
        path.write_text(json.dumps(r, indent=2) + "\n")
    else:
        assert json.loads(path.read_text()) == r
    print(len(r["checked_declarations"]), "checked declarations in", len(r["source_sha256"]), "fresh modules")
