"""Check the three-branch arithmetic unranker, its direct last digit, and its fixed-target fibers."""
import argparse
import json
import subprocess
import tempfile
from pathlib import Path
from langproof import BASE,E,HERE,LANG,NS,ROOT,compile_unit,sha

def run():
    lean=ROOT/".cache/lean-mini/bin/lean";version=subprocess.check_output([lean,"--version"],text=True).strip()
    receipt_path=HERE/"language-kernel.json";table=json.loads(receipt_path.read_bytes())
    assert table["signed_image_revision"]==BASE and table["compiler"]==version
    assert table["physical_table_entries"]==38732 and len(table["physical_rows"])==84
    for mod,h in table["source_sha256"].items():assert sha((E/(mod+".lean")).read_bytes())==h
    for role,im in table["images"].items():
        assert im["code_sha256"]==sha((HERE/"images"/(role+".code")).read_bytes())
        data=(HERE/"images"/(role+".data")).read_bytes()
        assert im["data_sha256"]==sha(data) and sha(data[:619712])==table["physical_table_sha256"]
    kernel_dir=ROOT/".cache";source={};units={};axs={}
    with tempfile.TemporaryDirectory(dir=kernel_dir) as td:
        d=Path(td)
        for mod in ("Fiber","Language","Search","AlphabetCount","VectorFiber","Profiles","Fast","CodeFiber"):
            src=(E/(mod+".lean")).read_text();source[mod]=sha(src.encode())
            ns=NS if mod=="Fiber" else NS+".Search" if mod=="Search" else LANG
            extra={"VectorFiber":["vectorFiber"],"Profiles":["earlyVectorFiber","lateVectorFiber"],
                   "CodeFiber":["earlyCodeFiber","lateCodeFiber"]}.get(mod,[])
            digest,proof=compile_unit(lean,d,mod,src,ns,extra)
            units[mod]=digest
            if mod in ("Fast","CodeFiber"):axs.update({ns+"."+k:a for k,a in proof.items()})
    return dict(command="python3 -B enum15/gate16/fastproof.py",compiler=version,signed_image_revision=BASE,
                public_parent_revision=table["public_parent_revision"],native_arguments=table["native_arguments"],
                source_sha256=source,kernel_driver_sha256=sha(Path(__file__).read_bytes()),
                helper_driver_sha256=sha((HERE/"langproof.py").read_bytes()),table_receipt_sha256=sha(receipt_path.read_bytes()),
                c_decoder_sha256=sha((E/"unrank.c").read_bytes()),machine_images=table["images"],
                generated_modules_sha256=units,checked_declarations=axs,official_checker=False,official_score=None,
                scope="Natural-number algorithm with the same ordinary, exceptional, last-bucket and direct final-digit cases as unrank.c. It agrees with lexicographic unranking at every admitted rank for both actual profiles. Each fixed target and legal vector has exactly 489 times 2^120 answers. The row receipt separately establishes the physical constants. This is not an instruction-semantics refinement or adaptive SUF theorem.")

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");a=p.parse_args()
    r=run();dest=HERE/"fast-kernel.json"
    if a.record:dest.write_text(json.dumps(r,indent=2)+"\n")
    else:assert json.loads(dest.read_text())==r
    print(len(r["checked_declarations"]),"new declarations; fast decoder and fixed-vector fibers checked on both profiles.")
