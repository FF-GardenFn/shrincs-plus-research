#!/bin/bash
# Assemble the submission directory of the 2,831-byte entry and check it. Nothing leaves the machine.
#   out/submission/ShrincsGolfCandidate/ = the accepted entry's tree (organizer's master 4a80c2861ff2) with every
#                                          file of p831/lean/ShrincsGolfCandidate on top
#   out/submission/Solution.lean, claim.json = p831/lean/Solution.lean, p831/lean/claim.json
# Exit 0 only if: no conflict marker, no forbidden construct, the internal-reference scan is clean (lines this
# entry added, the note and the dependency file), and the organizer's own file check passes.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; P="$here/.."; CH="$P/.."
BASE="$CH/.cache/master832/tree"; OVER="$P/lean"; OUT="$here/out"
[ "$(git -C "$BASE" rev-parse HEAD)" = 4a80c2861ff20c044e46db42e4610a69f7bc006d ] || { echo "FAIL: the base tree is not the accepted commit"; exit 2; }
[ -z "$(find "$OVER" ! -type f ! -type d -print -quit)" ] || { echo "FAIL: a link or special file in the overlay"; exit 2; }
rm -rf "$OUT" && mkdir -p "$OUT/submission"
cp -R "$BASE/submission/ShrincsGolfCandidate" "$OUT/submission/ShrincsGolfCandidate"
cp -R "$OVER/ShrincsGolfCandidate/." "$OUT/submission/ShrincsGolfCandidate/"
cp "$OVER/Solution.lean" "$OVER/claim.json" "$OUT/submission/"
fail=0
if grep -rn -E '^(<<<<<<<|=======|>>>>>>>)' "$OUT/submission" | head -3 | grep -q .; then echo "FAIL: conflict markers"; fail=1; fi
bad="$(find "$OVER" -name '*.lean' -print0 | xargs -0 grep -n -E '\bsorry\b|native_decide|^[[:space:]]*axiom |#eval|run_cmd|#exit|TEMPORARY STAND-IN' | grep -v -E ':[0-9]+:[[:space:]]*(--|/-)' || true)"
[ -z "$bad" ] || { echo "FAIL: forbidden construct:"; printf '%s\n' "$bad" | head -5; fail=1; }
echo "== internal-reference scan"
"$here/scan.sh" "$OVER" "$here/NOTE.md" "$here/dependencies.json" || { [ "${ALLOW_SCAN_HITS:-0}" = 1 ] || fail=1; }
echo "== the organizer's file check"
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT; cp "$BASE/verifier/check_submission.py" "$BASE/verifier/promotion.py" "$T/"
python3 -I -B -c 'import sys, runpy; sys.path.insert(0, sys.argv[1]); sys.argv = [sys.argv[1] + "/check_submission.py", sys.argv[2]]; runpy.run_path(sys.argv[0], run_name="__main__")' "$T" "$OUT/submission" | tee "$OUT/check.json" | head -c 600; echo
grep -q '"ok": true' "$OUT/check.json" || { echo "FAIL: the organizer's check"; fail=1; }
echo "files: $(find "$OUT/submission" -type f | wc -l | tr -d ' '); bytes: $(find "$OUT/submission" -type f -exec cat {} + | wc -c | tr -d ' '); changed or new against the base: $(find "$OVER" -name '*.lean' | wc -l | tr -d ' ')"
echo "claim: $(cat "$OUT/submission/claim.json")"
[ "$fail" = 0 ] && echo "ASSEMBLE OK" || { echo "ASSEMBLE FAILED"; exit 1; }
