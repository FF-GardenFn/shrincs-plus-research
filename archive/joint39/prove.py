"""Replay the Lean kernel on arithmetic and codec modules, from clean sources, -j1."""
import argparse, hashlib, json, os, re, subprocess, tempfile
from pathlib import Path
from codec import HERE,ROOT,REV
from bounds import report
from build import ARCHIVE,ARCHIVE_SHA
import tarfile

N="ShrincsGolfCandidate.Joint39"
TAIL="ShrincsGolfCandidate.CounterRank.Tail"
def sha(b):return hashlib.sha256(b).hexdigest()
def nums():
    data=report(); B=2**128; Q=2**200
    rows=["import "+N+".Bounds","namespace "+N,"open ShrincsGolfCandidate.CounterRank",
          "set_option maxRecDepth 8192","attribute [local irreducible] Upper"]
    for tag,x in zip(("lower","top"),data["rates"]):
        n=B-x["accepted_128bit_words"]; u=(n*Q+B-1)//B; e=x["at_most_inverse_power"]
        rows+= [f"theorem {tag}_block : {2**e} * {n}^524288 ≤ {B}^524288 := by",
                f"  have h1 : Upper {n} {B} {Q} 1 {u} := by unfold Upper; decide"]
        k=1
        for _ in range(19):
            v=(u*u+Q-1)//Q
            rows.append(f"  have h{2*k} : Upper {n} {B} {Q} {2*k} {v} := @upper_add {n} {B} {Q} {k} {k} {u} {u} {v} (by decide) h{k} h{k} (by decide)")
            k*=2;u=v
        assert u==x["upper_numerator"]
        rows.append(f"  exact @scaled_of_upper {n} {B} {Q} {k} {u} {2**e} (by decide) h{k} (by decide)")
    rows.append("end "+N)
    return "\n".join(rows)+"\n"
def check(lean, receipt):
    assert sha(ARCHIVE.read_bytes())==ARCHIVE_SHA
    with tarfile.open(ARCHIVE) as tf:
        base=f"shrincs.golf-{REV}/submission/ShrincsGolfCandidate/BigRung/"
        def get(name):return tf.extractfile(base+name+".lean").read()
        params=get("Spec/Params")
        for mode,num in zip(("LOWER","TOP"),report()["rates"]):
            assert f"def {mode}_CODEWORDS : ℕ := {num['accepted_128bit_words']}".encode() in params
        pins={k:sha(get(k)) for k in ("Spec/Params","Spec/Searches","Spec/Signature","Num/LayerCount",
               "Num/CompletenessNumeric","Grind/MomentTable","Skeleton/Moment","M/Main/VerifyCore")}
    modules={TAIL:((ROOT/"wct43/Tail.lean").read_text(),[]),
             N+".Wire":((HERE/"Wire.lean").read_text(),["eligible_mem","mem_eligible","alphabet_size","alphabet_nodup",
                 "decode_rank","rank_decode","rejected_rank","sizes","excluded_exponent"]),
             N+".Bounds":((HERE/"Bounds.lean").read_text(),["scaled_of_upper","combined_prefix","global_union"]),
             N+".Numbers":(nums(),["lower_block","top_block"])}
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    assert "4.33.1" in version and "819816b2" in version
    facts={};sources={}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as temp:
        for module,(source,checks) in modules.items():
            name=Path(temp)/(module.replace(".","/")+".lean")
            name.parent.mkdir(parents=True,exist_ok=True)
            src=source+"\nset_option format.width 800\n"+"".join("#print axioms "+N+"."+k+"\n" for k in checks)
            name.write_text(src);sources[module]=sha(source.encode())
            res=subprocess.run([lean,"-j1","-M540","-R",temp,"-o",str(name.with_suffix(".olean")),str(name)],
                               capture_output=True,text=True,env=dict(os.environ,LEAN_PATH=temp),timeout=38)
            if res.returncode or res.stderr or "warning:" in res.stdout:raise RuntimeError(module+"\n"+(res.stdout+res.stderr)[:2250])
            for k in checks:
                expr=re.escape("'"+N+"."+k+"'")+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
                matches=list(re.finditer(expr,res.stdout));assert len(matches)==1,(k,res.stdout)
                deps=matches[0].group(1);v=[] if deps is None else [s.strip() for s in deps.split(",")]
                assert set(v).issubset({"propext","Quot.sound","Classical.choice"}),(k,v)
                facts[k]=v
    out=dict(official_checker=False,source_revision=REV,archive_sha256=ARCHIVE_SHA,compiler=version,
        command="python3 -B joint39/prove.py --receipt joint39/kernel.json",source_sha256=sources,
        upstream_source_sha256=pins,theorems=facts,bounds=report(),
        scope="Exact rank inverse on its alphabet, alphabet/cardinality/exclusion, two 524288-trial rejection-rate enclosures over the pinned counts and the conditional joint-prefix and global numerical bounds. The VCVio probability instantiation and concrete RV refinement are not proved by this receipt.")
    if receipt:receipt.write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(dict(kernel_theorems=len(facts),official_checker=False)))
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,default=ROOT/".cache/lean-mini/bin/lean")
    p.add_argument("--receipt",type=Path);a=p.parse_args();check(str(a.lean.resolve()),a.receipt)
