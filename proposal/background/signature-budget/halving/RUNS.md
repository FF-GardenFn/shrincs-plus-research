# Reproducing the half-size search

Run these commands from the repository root with CPython 3.15.2 and the [pinned draft](../../../spec/README.md) in `proposal/spec/SHRINCS.md`. The scripts use only the Python standard library. Use the same Python and libm to reproduce the last decimal places. Leave assertions enabled and use `-B` to avoid writing bytecode.

```sh
python3.15 -B proposal/background/signature-budget/halving/half.py --regression-only
python3.15 -B proposal/background/signature-budget/halving/half.py
python3.15 -B proposal/background/signature-budget/halving/verify.py
```

**Recorded runs (CHECKED).** CPython 3.15.2, Darwin arm64. The times were measured in this repository and exclude interpreter startup. The ledger reads the [recorded times](observations.json) so that a replay reproduces it.

| Command | Exit | Wall seconds |
| --- | --- | --- |
| `python3.15 -B proposal/background/signature-budget/halving/half.py --regression-only` | 0 | 6.418 |
| `python3.15 -B proposal/background/signature-budget/halving/half.py` | 0 | 17.616 |
| `python3.15 -B proposal/background/signature-budget/halving/verify.py` | 0 | 20.584 |

**Outputs (CHECKED).** The generator completes the regressions and search before writing the files as UTF-8 with LF endings. The verifier rebuilds both TSVs, the report and this ledger in memory and compares their bytes. It independently checks the stored exponents, margins, grids, costs and conversions.

| Product | SHA-256 |
| --- | --- |
| [half.tsv](half.tsv) | `cd3074b03f7fae3b382c9506a59d24d22a2f4f1ce3f1a3568844b2f426d45712` |
| [constraints.tsv](constraints.tsv) | `0220e3e33b5e8f7a613bc6b934cb3db89b30784a6b8d55d35fed630aae99cbf6` |
| [REPORT.md](REPORT.md) | `f5ec2b5dd1778e7d389fc3094dfec1296cd47bf6dedce91d40e116fd166927d7` |

**Sources and checks.**

1. [regress.py](regress.py) uses the local [model](model.py), [layer allocator](layers.py), [cost audit](audit.py) and [solver](solver.py). It checks the [published mixed-layer candidates](../../../mixed-layers/candidates.tsv), reproduces all 40 V0 rows from [the parent study](../results.tsv) and matches six witnesses from [the signing frontier](../../signing-frontier/frontier.tsv). For the two published byte ties it first excludes every smaller size.
2. [grid.py](grid.py) runs the rectangular grid (3 lifetimes × 2 families × 4 verification rules × 4 signing budgets × 2 floors = 192 rows). Verified feasible controls bound the wire; stock also has a low-radix control for block parity. [solver.py](solver.py) may prune with the cap at the target wire, but checks V1 and V2 at each candidate's actual wire. A feasible size is accepted only after excluding the entire shorter interval. VU takes both verification bounds to infinity.
3. [diagnose.py](diagnose.py) searches for shorter witnesses at the nearest cells after changing only named limits. It also maximizes reuse subject to the half-wire cap: binary threshold probes, then a final infeasibility probe at the next representable exponent. [width_bound.py](width_bound.py) checks the width edge at the half-size target: all affordable wider T radices; no counter bytes/work, maximum possible top suffix saving and unrestricted bottom placement. A dynamic program minimizes lower-tree work over height and number of wire elements with a flag marking wider radices. Even these optimistic necessary conditions leave no forest at the target. Wider C modes cannot pass the lifetime counter bound: three full 9-bit digits bound point mass by 3/(4·512); at greater widths one full digit bounds it by 1/1024 for the widths affordable here.
4. [verify.py](verify.py) checks the reuse exponents and margins with `sigma` from the [local copy of conduition's closed form](closed-form-check.py). It uses at least 110 Decimal digits and a comparison tolerance of 2×10^−9 bits for the nine-decimal fields. The search uses a separate positive-term binomial calculation. For every distinct primary witness, [audit.py](audit.py) also independently counts chain-sum coefficients, tree and forest work, and evaluates both sides of P99 by direct geometric convolution with a tail bound. Unit labels in the report and the TSV labels distinguish CHECKED work, DERIVED conversions, CITED inputs and ESTIMATED device times.
