"""Check the Match15 wire and conditional stopping-cost inequalities in a clean kernel."""
import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT/"enum15/full"))
from wireproof import NS, compile_unit, sha

M, U, R = (NS+"."+x for x in ("Match15", "UpperPad", "Root20"))
BASE = "7f61f422430422183babfc06ce4e3597ef71b849"


def check():
    lean = ROOT/".cache/lean-mini/bin/lean"
    version = subprocess.check_output([lean,"--version"],text=True).strip()
    assert "819816b2" in version and "4.33.1" in version
    parent = json.loads((ROOT/"upperpad/kernel.json").read_bytes())
    pin = json.loads((ROOT/"sources/PROMOTION-2888-370.json").read_bytes())
    assert pin["promoted"] == parent["parent_revision"]
    assert sha((ROOT/"sources"/pin["archive"]).read_bytes()) == pin["archive_sha256"] == parent["archive_sha256"]
    manifest = json.loads((HERE/"images/manifest.json").read_bytes())
    signed = json.loads((HERE/"vectors/receipt.json").read_bytes())
    assert signed["parent_revision"] == pin["promoted"] and signed["image_manifest_sha256"] == sha((HERE/"images/manifest.json").read_bytes())
    for role in ("keygen","sign","verify"):
        for ext in ("code","data"):
            assert sha((HERE/f"images/{role}.{ext}").read_bytes()) == manifest["images"][role][ext+"_sha256"]
    for name, v in signed["vectors"].items():
        sig = (HERE/"vectors"/(name+".sig")).read_bytes()
        assert len(sig) == v["signature_bytes"] == 2886 and sha(sig) == v["signature_sha256"]
    expected = parent["module_sha256"]
    hashes, checked = {}, {}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:
        d = Path(tmp)
        for f in ("Language","AlphabetCount","Fiber","RootDigits","RootMoment","PadWire","PadRetry","WireRetry"):
            folder, ns = (ROOT/"enum15",None) if f in ("Language","AlphabetCount","Fiber") else (
                (ROOT/"root20",R) if f.startswith("Root") else (ROOT/"upperpad",U) if f.startswith("Pad") else (HERE,M))
            name = ns+"."+f if ns else f
            body = (folder/(f+".lean")).read_text()
            h, decls = compile_unit(lean,d,name,body,ns=ns or R)
            hashes[f] = h
            if f == "WireRetry":
                checked.update(decls)
            else:
                assert h == expected[f]
    return dict(command="python3 -B match15/mathproof.py", compiler=version, signed_image_revision=BASE,
                native_arguments=["-j1","-M540","38s per module"], parent_revision=pin["promoted"],
                parent_archive_sha256=pin["archive_sha256"], wire_helper_receipt_sha256=sha((ROOT/"upperpad/kernel.json").read_bytes()),
                source_sha256={k:sha((HERE/k).read_bytes()) for k in ("WireRetry.lean","mathproof.py","tree15.py","match.c","images/manifest.json","vectors/receipt.json")},
                generated_modules_sha256=hashes, checked_declarations=checked,
                scope="Mathematical wire conditioned on the recovered public label, exact fresh-label fibre, cost and bounded retry coefficients. No probability law for the executable, adaptive security, whole-program bound or joint all-message certificate.",
                official_checker=False,official_score=None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    out = check()
    dest = HERE/"math-kernel.json"
    if args.record:
        dest.write_text(json.dumps(out,indent=2)+"\n")
    else:
        assert json.loads(dest.read_bytes()) == out
    print(len(out["checked_declarations"]), "Match15 wire and retry declarations checked")
