"""Generate one bounded, kernel-reduced polynomial row per module."""
from pathlib import Path

def write_stages(dest):
    dest.mkdir(parents=True,exist_ok=True);last="Counts";names=[]
    for i in range(1,30):
        module=f"FixedSumStage{i}"
        s=f"prelude\nimport {last}\nnamespace FixedSum29\nset_option maxRecDepth 8192\n"
        if i==1:s+="theorem checkedRow0 : polyRow 25 0 = fastRow 0 := rfl\n"
        s+=f"private theorem step{i} : conv (fastRow {i-1}) 25 = fastRow {i} := rfl\n"
        s+=f"theorem checkedRow{i} : polyRow 25 {i} = fastRow {i} :=\n  (congrArg (fun xs => conv xs 25) checkedRow{i-1}).trans step{i}\n"
        s+="end FixedSum29\n"
        (dest/(module+".lean")).write_text(s);names.append(module);last=module
    return names
