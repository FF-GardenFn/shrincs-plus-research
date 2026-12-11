# Reproducing this study

Use CPython 3.15.2 for the recorded bytes. Earlier interpreters can round the floating-point signing tail differently. With the pinned [specification](../../spec/README.md) in `proposal/spec/SHRINCS.md`, run these commands from the repository root. The scripts use only the Python standard library; `-B` prevents bytecode writes.

```sh
python3 -B proposal/background/signature-budget/budget.py --regression-only
python3 -B proposal/background/signature-budget/budget.py
python3 -B proposal/background/signature-budget/verify.py
```

To inspect just one cell, for example, run `python3 -B proposal/background/signature-budget/budget.py --logq 20 --family mixed --rule 2 --floor draft`. This checks the reference regression first and prints the chosen cell to stdout. The certified exponent interval is 20 through 40 inclusive.

**Recorded runs (CHECKED).** Environment: CPython 3.15.2, Darwin arm64. Seconds are wall clock inside the foreground Python process (startup excluded); exit codes are the shell’s. Runtime on another machine will vary. The times below were measured in this repository. Clocks never enter the scientific outputs.

| Command | Exit | Wall seconds |
| --- | ---: | ---: |
| `python3 -B proposal/background/signature-budget/budget.py --regression-only` | 0 | 0.324 |
| `python3 -B proposal/background/signature-budget/budget.py --logq 20 --family mixed --rule 2 --floor draft` | 0 | 0.595 |
| `python3 -B proposal/background/signature-budget/budget.py` | 0 | 32.491 |
| `python3 -B proposal/background/signature-budget/verify.py` | 0 | 32.700 |

**Outputs (CHECKED).** The generator runs the regression first and stops on any mismatch, including a feasible mixed row below either published minimum. It then searches all lifetimes, the checksummed controls and the constraint-removal and half-size diagnostics. The verifier does this again without writing files, compares exact UTF-8/LF bytes, parses the stored numbers, checks every reuse exponent against the supplied Decimal closed form and independently recounts costs and quantiles. It checks the draft costs against the [stock table](../stateless-costs/TW.json) and the four common mixed sizes against the [signing frontier](../signing-frontier/frontier.tsv). The two actual-use scenarios that coincide for the larger budget are kept as separate labeled records.

| Deterministic product | SHA-256 |
| --- | --- |
| [results.tsv](results.tsv) | `f8f2517828d53edefd6482b788ec830944026e118c6f42a89f96b27706f1a994` |
| [beyond.tsv](beyond.tsv) | `855856f75e3241dc6a4ee26fb8863b85afafe297ea971b27cd4cf35a20dbccdc` |
| [sensitivity.tsv](sensitivity.tsv) | `e5a69435de24da22d986f111080c60627a1e9a7499202fc24ef3773173152478` |
| [half-wire.tsv](half-wire.tsv) | `455ed5b7064c3f1345fdf3249a159c346acd3fe1fd34599fd7553df48d26e9b7` |
| [stock-controls.tsv](stock-controls.tsv) | `9fdd11e9e69e355ab40d92e9c62f1106d721aed90cf2f7b702facb9a4328346c` |
| [stock-controls-beyond.tsv](stock-controls-beyond.tsv) | `c977b69cf67b1e92bff68113d0b0c165b247ea41b552bc6e541912f4d19d41fa` |
| [REPORT.md](REPORT.md) | `b14fefa6665bd471dc9462ac958ec57495fdf78edc5b0362f3b2721b56081c63` |

The observed times and environment are inputs to [this run ledger](observations.json); a replay does not pretend to recreate historical wall times. The generator and verifier both render this file from those observations and the product digests. To refresh only its presentation after recording a run, use `python3 -B proposal/background/signature-budget/budget.py --runs-only`. For byte identity use the supplied sources, the same Python/libm, and do not enable `-O` (the certification checks use assertions). No generated answer file seeds the optimization.

**CITED source map.** [model.py](model.py) adapts the [mixed-layer cost model](../../mixed-layers/model.py); [layers.py](layers.py) adapts the [height allocator and alphabet](../../mixed-layers/search.py); [solver.py](solver.py) adapts the [frontier solver](../signing-frontier/solve.py). [audit.py](audit.py) adapts the [independent cost recount](../../mixed-layers/audit.py). [checks.py](checks.py) reads the [published ledger](../../mixed-layers/candidates.tsv) and invokes the supplied [closed form](../../shared-certificate/adaptive-grouping/closed-form/check.py) in a local decimal context. The second tail check uses a direct convolution instead of transition-matrix powering.

**Numerical conventions (CHECKED).** Floor and cap comparisons use unrounded values. Binomial positive summation uses a tail allowance of 2^-340; dense mass uses mode-relative recurrences. A bound below 2^-345 on the uncovered probability permits zero raw bits to display precision. Decimal precision in the independent checker is at least 110 digits with a guard increasing with tree count. Exponents from the two methods must agree within 2×10^-9 bits before rounding. TSV averages, exponents and factors have fixed decimal precision, integer counts are exact, and `inf` means zero exhaustion probability. Bitcoin columns are DERIVED from the payment assumptions in [the signing study](../signing-frontier/README.md); they are not device or network measurements.

**Search certificate (CHECKED).** There is a scored witness at each primary wire and no feasible witness at any smaller wire. The cheap tests reject branches only by necessary conditions. Given total height and top format, minimize the sum of full-tree costs minus top height with integer height increments, and retry every eligible bottom if byte rounding requires it. Shifted counter probability is computed from exact integer digit counts; verification constrains the sum of offsets; lower-layer shifts beyond that need cannot improve signing. For each top shift use lower bounds for total mean work and lifetime failure, then test the discrete P99 and cost caps. Structural widths above the grid are excluded analytically and checked, not extrapolated. More on scope and limitations in [REPORT.md](REPORT.md).

**Tie handling and supplemental products (CHECKED).** Mixed rule (i) at the reference lifetime retains the published witnesses after size certification. Other size ties prefer minimum signing mean and then use deterministic enumeration. The literal equal-height, independent-radix and older unpadded checksummed grids are supplied separately. Diagnostic witnesses need only be shorter; negative raw exhaustion exponents there denote vacuous union bounds.
