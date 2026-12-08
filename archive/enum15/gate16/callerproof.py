"""Kernel replay for Gate16 caller results. The final receipt always uses a fresh directory."""
import argparse
from contextlib import nullcontext
import json
import re
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

import callerblocks
import probeproof as old
from probeproof import HERE,ROOT,N,BASE,WORD_PIN,DATA_PIN,pinned,compile_unit,sha
FILES=["LimbMath.lean"]
POST=["RowSetup.lean","ReadMass.lean","GateRank.lean","TargetSearch.lean","SuffixCaller.lean","CallerDigit.lean"]

def run(dev=False):
    lean=ROOT/".cache/lean-mini/bin/lean"
    ver=subprocess.check_output([lean,"--version"],text=True).strip()
    proof_path=HERE/"probe-kernel.json";proof=json.loads(proof_path.read_bytes())
    assert proof["signed_image_revision"]==BASE and proof["compiler"]==ver and "819816b2" in ver
    assert all(sha((HERE/f).read_bytes())==v for f,v in proof["source_sha256"].items())
    code=(HERE/"images/verify.code").read_bytes();data=(HERE/"images/verify.data").read_bytes()
    assert sha(code)==WORD_PIN==proof["code_sha256"] and sha(data)==DATA_PIN==proof["data_sha256"]
    lock=json.loads((ROOT/"sources/PROMOTION-2890-356.json").read_bytes());archive=ROOT/"sources"/lock["archive"]
    assert sha(archive.read_bytes())==proof["parent_archive_sha256"]
    refs,steps,pins=pinned.trusted();assert pins==proof["pinned_declarations_sha256"]
    with tarfile.open(archive) as ar:
        for path,h in proof["official_sources_sha256"].items():assert sha(pinned.get(ar,path))==h
        assert sha(pinned.decl(pinned.get(ar,"Bgs4/Machine/Rv.lean").decode(),"Steps").encode())==pins["Bgs4/Machine/Rv:Steps"]
    upstream={**refs,N+".Steps":steps.replace(pinned.N,N),"Search":(HERE.parent/"Search.lean").read_text(),**old.word_modules(code)}
    for f in ("ProbeMachine","ProbeIndex","ProbeEdges","ProbeIteration","ProbeLoop"):upstream[N+"."+f]=(HERE/(f+".lean")).read_text()
    fast_path=HERE/"fast-kernel.json";fast=json.loads(fast_path.read_bytes())
    assert fast["signed_image_revision"]==BASE and fast["compiler"]==ver
    new={}
    for mod in ("Language","AlphabetCount","Fast"):
        body=(HERE.parent/(mod+".lean")).read_text();assert sha(body.encode())==fast["source_sha256"][mod]
        new[mod]=body
    for f in FILES:new[N+"."+f.removesuffix(".lean")]=(HERE/f).read_text()
    paths,ops=callerblocks.units(code);new.update(paths)
    for f in POST:new[N+"."+f.removesuffix(".lean")]=(HERE/f).read_text()
    wd=ROOT/".cache/gate16-probe-dev"
    if dev:wd.mkdir(exist_ok=True)
    with (nullcontext(wd) if dev else tempfile.TemporaryDirectory(dir=ROOT/".cache")) as tmp:
        d=Path(tmp);hashes={};checks={}
        searchpath=":".join(map(str,[d,ROOT/".cache/ss-digits-work"])) if dev else str(d)
        for name,src in (({} if dev else upstream)|new).items():
            deps=[hashes[x] for x in re.findall(r"^import ([.\w]+)",src,re.M) if x in hashes]
            key=sha(json.dumps([ver,src,deps,sha(proof_path.read_bytes())]).encode())
            stamp=d/(name+".dev.json");obj=d/(name.replace(".","/")+".olean")
            if dev and obj.is_file() and stamp.is_file() and (m:=json.loads(stamp.read_bytes()))["key"]==key:
                digest,ax=m["module"],m["checks"]
            else:
                digest,ax=compile_unit(lean,d,name,src,ns=N,libpath=searchpath)
                if dev:stamp.write_text(json.dumps(dict(key=key,module=digest,checks=ax)))
            hashes[name]=digest
            if name in upstream:assert digest==proof["generated_modules_sha256"][name],name
            if name in new:checks.update({N+"."+k:v for k,v in ax.items()})
    return dict(command="python3 -B enum15/gate16/callerproof.py",compiler=ver,native_arguments=proof["native_arguments"],
        signed_image_revision=BASE,parent_revision=lock["promoted"],prior_machine_receipt_sha256=sha(proof_path.read_bytes()),
        code_sha256=sha(code),data_sha256=sha(data),arithmetic_receipt_sha256=sha(fast_path.read_bytes()),source_sha256={f:sha((HERE/f).read_bytes()) for f in [*FILES,*POST,"callerproof.py","callerblocks.py"]},
        caller_fetch_words={hex(j):f"{int.from_bytes(code[j-4096:j-4096+4],'little'):08x}" for j in sorted(ops)},
        generated_modules_sha256=hashes,checked_declarations=checks,
        scope="Actual verifier from suffix-body PC 0x275c: selects the row and saturating interval, reads both prefix values, and branches iff rank is below the ordinary-bucket mass in at most 28 ordinary cycles. For live ordinary ranks the result at PC 0x270c is the canonical WOTS digit index within 145 cycles, including the singleton bypass; memory is unchanged. Assumes the pair pointer, profile registers, valid runtime row, and initial rank. No whole-program certificate.",
        official_checker=False,official_score=None)

if __name__=="__main__":
    p=argparse.ArgumentParser();g=p.add_mutually_exclusive_group();g.add_argument("--development",action="store_true");g.add_argument("--record",action="store_true");a=p.parse_args()
    ans=run(a.development);dest=HERE/"caller-kernel.json"
    if a.record:dest.write_text(json.dumps(ans,indent=2)+"\n")
    elif not a.development:assert json.loads(dest.read_bytes())==ans
    print(len(ans["checked_declarations"]),"new audited caller declarations")
