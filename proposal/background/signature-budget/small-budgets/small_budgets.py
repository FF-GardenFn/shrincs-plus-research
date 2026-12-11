"""Smallest stateless signature at budgets below 2^20, with the budget study's own solver.

    python3 -B small_budgets.py            recompute every cell and compare with results.tsv (exit 0 when equal)
    python3 -B small_budgets.py --write    rewrite results.tsv

Python standard library only. Every cell passes the checks the study applies to its own cells: the closed-form
reuse term, the lifetime bound on exhausting a counter or the filter, and the cost caps of its rule. The 2^20
cells must equal the study's published ones.
"""
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import model as M                                      # noqa: E402
import solver as E                                     # noqa: E402
from checks import closed, grid_checks, regression, reuse_check   # noqa: E402
from settings import FLOORS                            # noqa: E402

BUDGETS = (11, 12, 14, 16, 18, 20)
PUBLISHED_2_20 = {("stock", 1, "128"): 3937, ("stock", 1, "draft"): 4001, ("stock", 2, "128"): 3793,
                  ("stock", 2, "draft"): 3793, ("mixed", 1, "128"): 3527, ("mixed", 1, "draft"): 3607,
                  ("mixed", 2, "128"): 3397, ("mixed", 2, "draft"): 3397}
PAST = (1, 3, 5, 10)          # the key signs 2, 8, 32 and 1,024 times its budget
HEADER = ("log2_budget", "family", "rule", "reuse_floor", "sig_bytes", "layer_heights", "total_height",
          "fors_height", "fors_count", "filter_bits", "reuse_bits", "reuse_bits_at_2x", "reuse_bits_at_8x",
          "reuse_bits_at_32x", "reuse_bits_at_1024x", "verify_max", "sign_mean", "keygen")


def rows():
    regression()
    grid_checks(BUDGETS)
    for logq in BUDGETS:
        for family in ("stock", "mixed"):
            E.configure(logq, family)
            for rule in (1, 2):
                for floor, exponent in FLOORS.items():
                    seed = E.REC if family == "mixed" and floor == "128" else E.REVIEW11 if family == "mixed" else M.DRAFT
                    r = E.shortest(rule, exponent, E.winner(seed, logq))
                    reuse_check(r, logq)
                    assert r["abort"] >= 128 and r["reuse"] >= exponent
                    assert all(r[k] <= cap for k, cap in zip(E.KEYS, E.caps(rule)))
                    if logq == 20:
                        assert r["bytes"] == PUBLISHED_2_20[family, rule, floor], (family, rule, floor, r["bytes"])
                    heights = [layer[0] for layer in r["layers"]]
                    H = sum(heights)
                    past = [closed(logq + d, H, r["a"], r["k"], r["g"]) for d in PAST]
                    yield (logq, family, rule, floor, r["bytes"], "+".join(map(str, heights)), H, r["a"], r["k"],
                           r["g"], f"{r['reuse']:.3f}", *(f"{p:.3f}" for p in past), r["max"], round(r["mean"]), r["kg"])


def main():
    import contextlib
    import io
    with contextlib.redirect_stdout(io.StringIO()):     # the study's regression prints its own lines
        table = [HEADER, *rows()]
    text = "".join("\t".join(map(str, row)) + "\n" for row in table)
    target = HERE / "results.tsv"
    if "--write" in sys.argv:
        target.write_text(text)
        print(f"wrote {target.name}: {len(table) - 1} cells")
        return 0
    same = target.read_text() == text
    print(f"{len(table) - 1} cells recomputed;", "equal to results.tsv" if same else "DIFFERENT from results.tsv")
    return 0 if same else 1


if __name__ == "__main__":
    sys.exit(main())
