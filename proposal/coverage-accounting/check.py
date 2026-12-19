"""One check for the whole folder.

    python3 -B check.py

Runs every folder's own check in --verify mode (each reruns its computation and compares its pages with the
run), then confirms that every figure the top-level pages quote from a folder appears on that folder's page.
Ends with "OK. Every folder's record and pages match its run." and exit code 0, or says what failed and exits 1.
Standard library only, Python 3.9 or later. About eight minutes.
"""
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent

FOLDERS = ["property", "property/reduction", "property/one-oracle", "property/quantum", "weights", "curves/fors",
           "curves/pors-fp", "curves/bpors-fp", "curves/guarded-sharing", "curves/chains-bfp", "workloads"]

# (page that quotes, folder page that states it, the strings both must contain)
TIES = [
    ("RESULTS.md", "property/reduction/README.md", ["130.23771820", "86.92143480"]),
    ("RESULTS.md", "property/one-oracle/README.md", ["1313/2048", "42.7070995100", "A<1+2^{-48}"]),
    ("RESULTS.md", "property/quantum/README.md", ["(103/100)(2q+1)^2", "\\sqrt{2Nq/L}"]),
    ("RESULTS.md", "property/quantum/PARAMETERS.md", ["1.85", "1.09", "1.00012", "1.012", "275", "226"]),
    ("RESULTS.md", "workloads/README.md", ["2,367", "263", "170", "52.5958"]),
    ("RESULTS.md", "weights/README.md", ["1.011755082730e-47", "3.04\\times10^{-56}", "3.01\\times10^{-9}"]),
    ("RESULTS.md", "curves/fors/README.md", ["18860", "2.34266e-8"]),
    ("RESULTS.md", "curves/pors-fp/README.md", ["[1.461875e-44, 1.642887e-44]"]),
    ("RESULTS.md", "curves/bpors-fp/README.md", ["1.838610e-41", "22.3%", "0.185010", "13,727", "6.9340e-9–7.0388e-9",
                                                 "6.9429009e-9–6.9543535e-9"]),
    ("RESULTS.md", "curves/pors-fp/README.md", ["1.52247411636823", "7.3786979%", "[2.9987313e-8, 4.1057446e-8]"]),
    ("RESULTS.md", "curves/guarded-sharing/README.md", ["0–57", "2.88453198e-7"]),
    ("curves/README.md", "curves/fors/README.md", ["2.34266e-8", "7.70110e-9", "2.37920e-7"]),
    ("curves/README.md", "curves/pors-fp/README.md", ["[1.2650e-8, 1.0493e-7]", "-9.8751e-11", "39,997,679,365",
                                                       "7.3786979%", "[2.9987313e-8, 4.1057446e-8]"]),
    ("curves/README.md", "curves/bpors-fp/README.md", ["6.9340e-9–7.0388e-9", "22.3%", "100.4%", "13,727", "0.185010",
                                                        "6.9429009e-9–6.9543535e-9"]),
    ("curves/README.md", "curves/guarded-sharing/README.md", ["8.42686862e-9", "2.88453198e-7"]),
    ("curves/README.md", "curves/chains-bfp/README.md", ["1.7551e-8", "1.8209e-7", "-4.9569e-11", "6.91%"]),
]

# further scripts and the line each must print: the second checks of the two weights statements (RESULTS.md
# quotes their counts) and the evaluation of the quantum bounds at other parameter sets
RECHECKS = [
    (HERE / "weights" / "recheck_law.py", [], "statement A holds exactly: 602 configurations, 784 orderings"),
    (HERE / "weights" / "recheck_bound.py", [], "statement B holds at 8704 visit counts with theta < 1; violations 0"),
    (HERE / "property" / "quantum" / "parameters.py", ["--verify"], "OK. The record and the page match the run."),
]

# statements of the top-level pages that restate a folder's words; each must be found on the folder's page
WORDS = [
    ("curves/pors-fp/README.md", "between 7% and 8%"),
    ("curves/pors-fp/README.md", "1.004927 parts per million"),
    ("curves/bpors-fp/README.md", "61730.30"),
    ("property/README.md", "conjectured"),
    ("../shared-certificate/second-difference/README.md", "BALANCING HOST"),
]

# figures of RESULTS.md that come from the second checks
for needed in ("602 configurations", "8704 visit counts"):
    assert needed in (HERE / "RESULTS.md").read_text(encoding="utf-8"), needed


def main():
    failed = []
    for folder in FOLDERS:
        start = time.time()
        run = subprocess.run([sys.executable, "-B", "check.py", "--verify"], cwd=HERE / folder,
                             capture_output=True, text=True)
        last = (run.stdout.strip().splitlines() or [""])[-1]
        ok = run.returncode == 0 and last.startswith("OK")
        print(f"{folder}: {'OK' if ok else 'FAILED'} ({time.time() - start:.0f} s) {last if not ok else ''}".rstrip())
        if not ok:
            failed.append(folder)
            sys.stdout.write(run.stdout[-2000:] + run.stderr[-2000:])
    for script, args, expect in RECHECKS:
        run = subprocess.run([sys.executable, "-B", script.name] + args, cwd=script.parent, capture_output=True,
                             text=True)
        ok = run.returncode == 0 and expect in run.stdout
        print(f"{script.relative_to(HERE)}: {'OK' if ok else 'FAILED'}")
        if not ok:
            failed.append(str(script.relative_to(HERE)))
    for top, source, strings in TIES:
        top_text = (HERE / top).read_text(encoding="utf-8")
        source_text = (HERE / source).read_text(encoding="utf-8")
        for s in strings:
            if s not in top_text:
                failed.append(f"{top} no longer states {s}")
            if s not in source_text:
                failed.append(f"{source} does not state {s}, quoted by {top}")
    for source, s in WORDS:
        if s not in (HERE / source).read_text(encoding="utf-8"):
            failed.append(f"{source} does not state {s}")
    print(f"top-level pages: {sum(len(t[2]) for t in TIES)} quoted figures and {len(WORDS)} restated facts compared")
    if failed:
        print("\n".join(str(f) for f in failed))
        print("FAILED")
        return 1
    print("OK. Every folder's record and pages match its run.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
