#!/usr/bin/env python3
"""Port the Tail7 overlay (made against parent #375) onto a new parent tree, by three-way merge.

usage: python3 -I -B tools/port.py

BASE   = the pinned #375 parent's submission/ShrincsGolfCandidate
OURS   = tail7/lean/ShrincsGolfCandidate          (new modules under Tail7/, patched parent files elsewhere)
THEIRS = the new parent's submission/ShrincsGolfCandidate (.cache/master403/tree, organizer's master 8de4a048)
OUT    = tail8/lean/ShrincsGolfCandidate

A patched parent file is merged with `git merge-file --diff3` (ours, base, theirs); conflicts are left in the
file with markers and counted in the report. Files under Tail7/ are copied unchanged. Scratch files are skipped.
Standard library and git only; writes only under tail8/lean/.
"""
import json, shutil, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CH = HERE.parent.parent
BASE = CH / ".cache/parent375/shrincs.golf-c0bf98a5f72fe9f610186173735abe8e8094f608/submission/ShrincsGolfCandidate"
OURS = CH / "tail7/lean/ShrincsGolfCandidate"
THEIRS = CH / ".cache/master403/tree/submission/ShrincsGolfCandidate"
OUT = CH / "tail8/lean/ShrincsGolfCandidate"
SKIP = {"Tail7/Smoke.lean", "Tail7/Security/TailScratch.lean", "Tail7/Security/FrontProbe.lean"}

def main():
    if OUT.exists():
        raise SystemExit(f"{OUT} exists: the port is run once; remove it by hand to redo")
    report = {"copied_new": [], "ours_only_patch": [], "merged_clean": [], "merged_conflicts": {}, "missing_in_theirs": []}
    for src in sorted(OURS.rglob("*.lean")):
        rel = src.relative_to(OURS).as_posix()
        if rel in SKIP:
            continue
        dst = OUT / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        base, theirs = BASE / rel, THEIRS / rel
        if rel.startswith("Tail7/"):
            shutil.copyfile(src, dst); report["copied_new"].append(rel); continue
        if not theirs.is_file():
            shutil.copyfile(src, dst); report["missing_in_theirs"].append(rel); continue
        if base.read_bytes() == theirs.read_bytes():
            shutil.copyfile(src, dst); report["ours_only_patch"].append(rel); continue
        r = subprocess.run(["git", "merge-file", "-p", "--diff3", "-L", "tail7", "-L", "parent375", "-L", "parent403",
                            str(src), str(base), str(theirs)], capture_output=True)
        dst.write_bytes(r.stdout)
        if r.returncode == 0:
            report["merged_clean"].append(rel)
        else:
            report["merged_conflicts"][rel] = r.stdout.count(b"\n<<<<<<< ") + (1 if r.stdout.startswith(b"<<<<<<< ") else 0)
    sol = CH / "tail7/lean/Solution.lean"
    shutil.copyfile(sol, OUT.parent / "Solution.lean")
    print(json.dumps({k: (v if isinstance(v, dict) else v) for k, v in report.items()}, indent=1))
    print("new modules copied:", len(report["copied_new"]))

if __name__ == "__main__":
    main()
