"""Run bounded word-algebra SMT checks tied to the published image by word and digest."""
import argparse,hashlib,json,os,shutil,subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def run(solver):
    image=(ROOT/"rv/images/verify.code").read_bytes()
    assert hashlib.sha256(image).hexdigest()=="93627a9c495fa2531c608ac5bb5f9330c56015d32b79d34fe107dc3d86d284df"
    anchors={0x1574:0x00fda7b7,0x1578:0xb6078793,0x157c:0x00025737,0x1580:0xf8870813,
             0x1584:0xf8070893,0x1594:0xfffff8b7,0x1598:0xae088893,0x15dc:0x00481f13,
             0x15ec:0x008534b3,0x15f0:0x41f585b3,0x15f4:0x40850533,0x15f8:0x409585b3,
             0x1614:0xf9f5e8e3,0x161c:0xfdf598e3,0x1620:0xfc8576e3,0x16e4:0x40c78f33,
             0x16e8:0xfde864e3}
    for pc,word in anchors.items():
        assert int.from_bytes(image[pc-4096:pc-4092],"little")==word
    path=ROOT/"proofs/word-arithmetic.smt2"
    out=subprocess.run([solver,"-T:12",str(path)],check=True,capture_output=True,text=True,timeout=15)
    verdicts=out.stdout.splitlines()
    assert verdicts==["unsat"]*7+["sat"]*2 and not out.stderr, (verdicts,out.stderr)
    return dict(official_checker=False,role="finite word algebra; no semantic lifting or security claim",
                solver=subprocess.check_output([solver,"--version"],text=True).strip(),
                anchors=len(anchors),smt_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),results=verdicts)
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--z3",default=os.getenv("SHRINCS_Z3",shutil.which("z3") or
                                                     str(ROOT/".cache/z3")))
    print(json.dumps(run(ap.parse_args().z3),indent=2))
