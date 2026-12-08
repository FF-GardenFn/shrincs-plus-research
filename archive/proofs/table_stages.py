"""Emit kernel obligations from both byte-for-byte identical physical RV data images."""
from pathlib import Path
from hashlib import sha256
import json

def write_table_stages(dest,images):
    m=json.loads((images/"manifest.json").read_text())
    data=(images/"verify.data").read_bytes()
    assert data==(images/"sign.data").read_bytes()
    assert len(data)==29*338*16
    digest=sha256(data).hexdigest()
    for name in ("sign","verify"):
        assert m["images"][name]["data_sha256"]==digest
    dest.mkdir(parents=True,exist_ok=True)
    parts=["prelude\nimport TableSpec\nnamespace FixedSum29\n"]
    for j in range(29):
        raw=data[(j*338)*16:((j+1)*338)*16]
        v=int.from_bytes(raw,"little")
        assert v.to_bytes(338*16,"little")==raw
        parts.append(f"private def raw{j} : Nat := {v:#x}\n")
    parts.append("def imageRowNat : Nat → Nat\n"+"".join(f"  | {i} => raw{i}\n" for i in range(29))+"  | _ => 0\n")
    parts.append("def RowMatches (j : Nat) : Prop := splitCells 338 (imageRowNat j) = takePad 338 (polyRow 25 j)\nend FixedSum29\n")
    (dest/"FixedSumRawRows.lean").write_text("".join(parts))
    modules=["FixedSumRawRows"]
    for j in range(29):
        prev=modules[-1];mod=f"FixedSumDataRow{j}"
        s=f"prelude\nimport {prev}\nnamespace FixedSum29\nset_option maxRecDepth 8192\n"
        s+=f"private theorem link : RowMatches {j} :=\n  (rfl : splitCells 338 (imageRowNat {j}) = takePad 338 (fastRow {j})).trans\n    (congrArg (takePad 338) checkedRow{j}).symm\n"
        past="(fun k h => False.elim (Nat.not_lt_zero k h))" if j==0 else f"rowsThrough{j}"
        s+=f"theorem rowsThrough{j+1} : ∀ k, k<{j+1} → RowMatches k := extend {j} {past} link\nend FixedSum29\n"
        (dest/(mod+".lean")).write_text(s);modules.append(mod)
    return modules,digest
