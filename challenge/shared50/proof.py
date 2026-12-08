"""Fresh local native Lean checks, including every capacity used by the RV table."""
import argparse,hashlib,json,os,re,subprocess,tempfile
from pathlib import Path
from codec import BUDGET,RANGES,COUNTER_STATES,capacity
from build import HERE,ROOT,header,sha

NS="ShrincsGolfCandidate.Shared50"
def tables():
    src="import Init.Omega\nnamespace "+NS+"\nset_option maxRecDepth 8000\nset_option maxHeartbeats 1200000\n"
    for d in range(1,4):
        vals=[capacity(RANGES[-d:],b) if d<=b<=46+d else 0 for b in range(51)]
        src+=f"def d{d} : Array Nat := #["+",".join(map(str,vals))+"]\n"
    src+="""
def cap (d b : Nat) := match d with
  | 0 => 1
  | 1 => d1[b]?.getD 0
  | 2 => d2[b]?.getD 0
  | 3 => d3[b]?.getD 0
  | _ => 5623737805098915840

def coord : Nat → Nat | 1 => 1104943 | 2 => 1124211 | _ => 1021063

def coverage (d b m : Nat) := ((List.range (b-d+1)).map fun k => m / cap (d-1) (b-1-k)).sum

def validTable (d b : Nat) : Bool := decide (0 < cap d b ∧ cap d b < 2^64 ∧
  coverage d b (cap d b - 1) < coord d ∧ coord d ≤ coverage d b (cap d b))

end ShrincsGolfCandidate.Shared50
"""
    return src

def check():
    lean=str((ROOT/".cache/lean-mini/bin/lean").resolve())
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    assert "819816b2" in version
    modules={k:(HERE/(k+".lean")).read_text() for k in ("Probe","Numbers","Counts","Tables")}
    assert modules["Tables"]==tables()
    pin=json.loads((ROOT/"sources/PROMOTION-2897-330.json").read_text())
    manifest=json.loads((HERE/"images/manifest.json").read_text())
    assert manifest["table_sha256"]==sha(header().encode())
    # Divisors are the same exact capacity entries serialized by header(). Expand each
    # finite sum to avoid quadratic kernel reduction of array lookups under the memory cap.
    def subtotal(items):
        if len(items)==1:return items[0]
        k=len(items)//2
        return "("+subtotal(items[:k])+" + "+subtotal(items[k:])+")"
    def row_proof(d,b):
        rs=RANGES[-d:];m=capacity(rs,b);n=rs[0]
        ds=[capacity(rs[1:],b-k) for k in range(1,b-d+2)]
        expr=subtotal(["m/"+str(x) for x in ds])
        name=f"cover{d}_{b}"
        return (f"private def t{d}_{b} (m : Nat) := {expr}\n"
                f"theorem {name} : t{d}_{b} {m-1} < {n} ∧ {n} ≤ t{d}_{b} {m} ∧ "
                f"0 < ({m} : Nat) ∧ {m} < 2^64 := by decide +kernel\n")
    boiler="import Init.Omega\nnamespace "+NS+"\nset_option maxRecDepth 7500\n"
    for d in range(1,4):
        for start in range(0,47,12):
            modules[f"Cover{d}From{start}"]=boiler+"".join(row_proof(d,d+i) for i in range(start,min(start+12,47)))+"end "+NS+"\n"
    modules["RootCover"]=boiler+row_proof(4,50)+"end "+NS+"\n"
    results={}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:
        for name,source in modules.items():
            ts=re.findall(r"^theorem (\w+)",source,re.M)
            tail="\nset_option format.width 600\n"+"".join("#print axioms "+NS+"."+t+"\n" for t in ts)
            path=Path(tmp)/(name+".lean");path.write_text(source+tail)
            proc=subprocess.run([lean,"-j1","-M540","-R",tmp,"-o",path.with_suffix(".olean"),path],
                env=dict(os.environ,LEAN_PATH=tmp),capture_output=True,text=True,timeout=38)
            if proc.returncode or proc.stderr or "warning:" in proc.stdout:
                raise RuntimeError(name+": "+(proc.stdout+proc.stderr)[:1800])
            for t in ts:
                found=re.findall(re.escape("'"+NS+"."+t+"'")+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",proc.stdout)
                assert len(found)==1,t
                ax=[x.strip() for x in found[0].split(",") if x];assert set(ax)<={"propext","Quot.sound","Classical.choice"}
                results[t]=ax
    return dict(command="python3 -B shared50/proof.py --receipt shared50/kernel.json",compiler=version,
        parent_revision=pin["promoted"],parent_archive_sha256=pin["archive_sha256"],
        modules_sha256={k:sha(v.encode()) for k,v in modules.items()},theorems=results,
        source_sha256={k:sha((HERE/k).read_bytes()) for k in ("codec.py","screen.py","search.c","build.py","proof.py")},
        parameters_sha256=sha((HERE/"parameters.json").read_bytes()),component_manifest_sha256=sha((HERE/"images/manifest.json").read_bytes()),
        test_receipt_sha256=sha((HERE/"vectors/receipt.json").read_bytes()),official_checker=False,official_score=None,
        scope="Generic first-hit recovery and accepted-state recoding for one stage, composition of its probe charge, concrete widths and table capacities, independent count equality and numerical security inequalities. Not a machine refinement or the complete security game.")

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--emit-table",action="store_true");p.add_argument("--receipt",type=Path);a=p.parse_args()
    if a.emit_table:(HERE/"Tables.lean").write_text(tables())
    else:
        r=check()
        if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+"\n")
        print(len(r["theorems"]),"kernel-checked theorems;",len(r["modules_sha256"]),"fresh modules")
