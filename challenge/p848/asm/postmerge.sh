#!/bin/bash
# Step 1 of CH/p848/BUILD-PLAN.md, after the lead announces that 496 is merged.
#   asm/postmerge.sh <merged tree dir, e.g. CH/.cache/master849/tree>
# Re-points the toolchain at the merged tree, regenerates every word, the data and both Lean files into prep/, and
# diffs everything against the pre-merge outputs (saved first). Runs nothing of K: extraction, assembly and emission
# only. Last line POSTMERGE STEP 1 OK (then tell the lead, then run test_p848 / footprint / plants).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tree="$(cd "$1" && pwd)"
[ -f "$tree/submission/ShrincsGolfCandidate/F5_2871/Machine/Images.lean" ] || { echo "no merged tree at $tree"; exit 2; }
cd "$here"
save=./work/p848-asm/premerge
rm -rf "$save"; mkdir -p "$save"
cp -R images build src "$save/"
cp ../prep/ShrincsGolfCandidate/F5_2871/Machine/{Images,AutoLayout}.lean "$save/"
python3 - "$tree" <<'EOF'
import re, sys
from pathlib import Path
tree = sys.argv[1]
for f, pat, new in (("leanwords.py", r'^LEADER = .*$', f'LEADER = Path("{tree}")   # the merged tree (PR 496)'),
                    ("emit_lean.py", r'^LEADER_M = .*$', f'LEADER_M = Path("{tree}/submission/ShrincsGolfCandidate/F5_2871/Machine")   # the merged tree (PR 496)')):
    p = Path(f); t = p.read_text(); t2 = re.sub(pat, new, t, count=1, flags=re.M); assert t2 != t or new in t, f; p.write_text(t2)
EOF
python3 -B extract.py | tail -1
python3 -B disasm.py --force | tail -1
python3 -B build.py --check | tail -1
python3 -B params.py
python3 -B tables.py | tail -1
python3 -B mk_src.py | tail -1
python3 -B build_f5d.py | tail -1
python3 -B emit_lean.py | tail -1
python3 -B emit_lean.py --check | tail -1
for d in images build src; do diff -rq "$save/$d" "$d" || true; done
cmp "$save/Images.lean" ../prep/ShrincsGolfCandidate/F5_2871/Machine/Images.lean && cmp "$save/AutoLayout.lean" ../prep/ShrincsGolfCandidate/F5_2871/Machine/AutoLayout.lean && echo "Lean files identical to the prepared ones"
shasum -a 256 ../prep/ShrincsGolfCandidate/F5_2871/Machine/{Images,AutoLayout}.lean
echo "POSTMERGE STEP 1 OK"
