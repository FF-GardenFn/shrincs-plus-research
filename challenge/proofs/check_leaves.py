"""Replay lightweight Lean kernel proofs sequentially. This is not ShrincsGolf.Certificate."""
import argparse, hashlib, json, os, re, shutil, subprocess
from pathlib import Path
from stages import write_stages
from table_stages import write_table_stages
ROOT=Path(__file__).resolve().parents[1]
CACHE=ROOT/".cache"
EXPECTED={
    "Encoding":"antichain partition no_carries_needed capacity prior_weight capacity_bracket byte_saving resource_arithmetic",
    "FieldBits":"FixedSumFields.parse_assemble FixedSumFields.assemble_parse FixedSumFields.fixed_field_fiber FixedSumFields.fiber_parameter_unique",
    "Concentration":"FixedSumCoverage.threshold_cost FixedSumCoverage.large_bins FixedSumCoverage.small_bins FixedSumCoverage.tail_start FixedSumCoverage.tail_ratio FixedSumCoverage.clipped_mean_arithmetic FixedSumCoverage.density_exponents",
    "Components":"FixedSumComponents.whole_wots FixedSumComponents.address_path_correct FixedSumComponents.xmss_complete FixedSumComponents.fors_complete",
    "Scheme":"FixedSumScheme.xmss_public FixedSumScheme.layers_complete FixedSumScheme.forest_complete FixedSumScheme.all_messages",
    "Shape":"FixedSumScheme.xmss_size FixedSumScheme.layers_size FixedSumScheme.exact_signed_bytes",
    "Charges":"FixedSumCoverage.dose_mean FixedSumCoverage.dose_log_two FixedSumCoverage.dose_differences FixedSumCoverage.dose_bins FixedSumCoverage.dose_volume FixedSumCoverage.dose_union FixedSumCoverage.combined_charge",
    "Planted":"FixedSumPlanted.plant_extract FixedSumPlanted.extract_plant FixedSumPlanted.planted_answers FixedSumPlanted.identical_until",
    "Codec":"decode_total decode_injective fits_weight",
    "Paths":"honest_chain honest_path potential",
    "Counts":"row_coeff",
    "TableSpec":"takePad_width split_width",
    "Table":"physical_cell_correct",
    "TableCodec":"scan_spec table_scan image_decode_refines physical_codec",
    "Binding":"earlier_coordinate FixedSumPaths.chain_binding FixedSumPaths.path_binding FixedSumPaths.honest_forest",
    "Instance":"concrete_count all_roots_fit full_codec root_antichain",
}
ALLOWED={"propext","Classical.choice","Quot.sound"}
def digest(data):return hashlib.sha256(data).hexdigest()

def check(path):
    version=subprocess.check_output([path,"--version"],text=True).strip()
    if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("use the pinned Lean 4.33.1 release")
    CACHE.mkdir(exist_ok=True)
    stages=write_stages(CACHE/"lean-stages")
    sources=[(n,ROOT/"proofs"/(n+".lean")) for n in ("Encoding","Codec","Paths","Counts")]
    sources += [(n,CACHE/"lean-stages"/(n+".lean")) for n in stages]
    sources += [("Instance",ROOT/"proofs/Instance.lean")]
    sources += [("TableSpec",ROOT/"proofs/TableSpec.lean")]
    rows,table_sha=write_table_stages(CACHE/"lean-stages",ROOT/"rv/images")
    sources += [(n,CACHE/"lean-stages"/(n+".lean")) for n in rows]
    sources += [(n,ROOT/"proofs"/(n+".lean")) for n in ("Table","TableCodec","Binding","FieldBits","Concentration","Charges","Components","Scheme","Shape","Planted")]
    env=dict(os.environ,LEAN_PATH=str(CACHE))
    modules=[];properties=0
    for module,source in sources:
        name=str(source.relative_to(ROOT))
        p=subprocess.run([path,"-M","500","-o",str(CACHE/(module+".olean")),name],
                         cwd=ROOT,env=env,capture_output=True,text=True,timeout=90)
        if p.returncode or p.stderr or "warning:" in p.stdout:
            raise RuntimeError(module+"\n"+p.stderr+p.stdout)
        reports=re.findall(r"'(\w+\.\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",p.stdout)
        namespace="FixedSumPaths" if module=="Paths" else "FixedSum29"
        assert [name for name,_ in reports]==[v if "." in v else namespace+"."+v for v in EXPECTED.get(module,"").split()]
        deps={n:(sorted(x.split(", ")) if x else []) for n,x in reports}
        assert all(set(d)<=ALLOWED for d in deps.values())
        entry={"module":module,"source_sha256":digest(source.read_bytes()),"exit":0}
        if reports:entry["axioms"]=deps;properties+=len(reports)
        modules.append(entry)
    return {"official_checker":False,"scope":"algebraic all-message correctness and size, physical decoder, binding, finite oracle bijections and conditional charge arithmetic; no official machine refinement or SUF",
            "compiler":version,"memory_limit_mb_per_module":500,"generated_stage_source":"proofs/stages.py",
            "stage_generator_sha256":digest((ROOT/"proofs/stages.py").read_bytes()),
            "physical_data_sha256":table_sha,"physical_words_checked":29*338,
            "table_generator_sha256":digest((ROOT/"proofs/table_stages.py").read_bytes()),
            "module_count":len(modules),"reported_theorems":properties,"modules":modules}
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--lean",default=os.getenv("SHRINCS_LEAN",shutil.which("lean") or
                              str(CACHE/"lean-mini/bin/lean")))
    ap.add_argument("--receipt",type=Path)
    a=ap.parse_args();result=json.dumps(check(a.lean),indent=2)+"\n"
    if a.receipt:a.receipt.write_text(result)
    else:print(result,end="")
