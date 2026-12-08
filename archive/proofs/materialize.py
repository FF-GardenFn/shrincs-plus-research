"""Create an incomplete official-format, image-matched overlay. It deliberately exports no certificate."""
from pathlib import Path
import hashlib,json,struct,sys
ROOT=Path(__file__).resolve().parents[1];IM=ROOT/"rv/images"
OUT=ROOT/".cache/submission"
NS="ShrincsGolfCandidate.FixedSumImages"


def grouped(words,per=8):
    return ",\n  ".join(", ".join(words[i:i+per]) for i in range(0,len(words),per))


def materialize():
    m=json.loads((IM/"manifest.json").read_text())
    images={}
    for mode,info in m["images"].items():
        words,bs=((IM/(mode+"."+ext)).read_bytes() for ext in ("code","data"))
        assert hashlib.sha256(words).hexdigest()==info["code_sha256"]
        assert hashlib.sha256(bs).hexdigest()==info["data_sha256"]
        images[mode]=(list(struct.unpack("<%dI"%(len(words)//4),words)),bs)
    assert images["keygen"][1]==b"" and images["sign"][1]==images["verify"][1]
    raw=images["verify"][1]
    assert len(raw)==29*338*16
    helper=["import ShrincsGolf\n\nnamespace "+NS+"\nopen ShrincsGolf\n"]
    for j in range(29):
        words=[str(int.from_bytes(raw[i:i+16],"little")) for i in range(j*338*16,(j+1)*338*16,16)]
        helper.append(f"private def row{j} : Array Nat := #[\n  "+grouped(words,12)+"]\n")
    helper.append("private def rows : Array (Array Nat) := #["+ ", ".join("row%d"%j for j in range(29))+"]\n")
    helper.append("""def table : List Byte := List.ofFn (n := 156832) fun i =>
  let word := (rows[i.val / (338*16)]!)[(i.val / 16) % 338]!
  BitVec.ofNat 8 (word / 2^(8*(i.val % 16)))
theorem table_size : table.length = 156832 := by simp [table]
""")
    for mode,(ws,bs) in images.items():
        helper.append("def "+mode+" : Riscv.Image where\n  data := "+("table" if bs else "[]")+"\n  code := [\n  "+
                      grouped(["0x%08x"%w for w in ws])+"]\n")
        helper.append(f"theorem {mode}_words : {mode}.code.length = {len(ws)} := by decide\n")
    helper.append("end "+NS+"\n")
    claim={"S":5232,"C":5232*200,"A":m["algorithm_bytes"],"layout":m["layout"]}
    sol="""import ShrincsGolf
import ShrincsGolfCandidate.FixedSumImages

/- Research overlay. The certificate is missing; source-policy success cannot score it. -/
namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.FixedSumImages

def submission : ShrincsGolf.Submission where
  sizes := ⟨5232⟩
  layout := { message := 512, secretKey := 544, publicKey := 576, signature := 640 }
  image
    | .keygen => keygen
    | .sign => sign
    | .verify => verify

theorem signature_bytes : submission.sizes.signature = 5232 := rfl
theorem layout_offsets : submission.layout =
    { message := 512, secretKey := 544, publicKey := 576, signature := 640 } := rfl
theorem algorithm_bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = A_PLACEHOLDER := by
  change (4 * keygen.code.length + 0) + (4 * sign.code.length + table.length) +
    (4 * verify.code.length + table.length) = A_PLACEHOLDER
  rw [keygen_words, sign_words, verify_words, table_size]
end ShrincsGolf.Challenge
""".replace("A_PLACEHOLDER",str(m["algorithm_bytes"]))
    files={"claim.json":json.dumps(claim,separators=(",",":"))+"\n","Solution.lean":sol,
           "ShrincsGolfCandidate/FixedSumImages.lean":"\n".join(helper)}
    OUT.mkdir(parents=True,exist_ok=True)
    prior={str(p.relative_to(OUT)) for p in OUT.rglob("*") if p.is_file()}
    if prior-set(files):raise RuntimeError("unexpected file in overlay; use a fresh scratch directory")
    for name,value in files.items():
        p=OUT/name;p.parent.mkdir(exist_ok=True);p.write_text(value)
    return {"official_checker":False,"exports_missing":["certificate"],"claim":claim,
            "files":{n:hashlib.sha256(v.encode()).hexdigest() for n,v in files.items()}}

if __name__=="__main__":print(json.dumps(materialize(),indent=2))
