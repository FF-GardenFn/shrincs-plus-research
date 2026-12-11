# Machine-checked: the closed form for any reuse law, and for fair groups

Two Lean 4 files that extend [conduition's formalization](https://github.com/conduition/sphincs-security-formula-note)
of the SPHINCS+ FORS closed form. His theorems fix the reuse count as binomial; these state the formula for any finite
law of the reuse count and prove the fair-group case of this study. They use Lean's core library only, as his do, and
change none of his statements or proofs.

| Theorem | What it says |
|---|---|
| `exp_poly_closed_of_law` ([Law.lean](Law.lean)) | For any finite law of the reuse count R, the expected exponential-polynomial forgery factor is the same double sum over the terms E[(R choose j) z^R]. His binomial formula is the instance `exp_poly_binomial_closed_of_law`. |
| `choose_mgf_eq_pgf_deriv` | E[(R choose j) z^R] = z^j / j! times the j-th derivative of the generating function G(z) = E[z^R]. |
| `fors_closed_of_law` | For FORS only G is needed: the expected factor is the sum over i ≤ k of (k choose i) (-1)^i G((1 - 2^-a)^i). |
| `pgf_conv` | The generating function of a sum of independent counts is the product. |
| `fors_grouped_closed_eq_naive` ([Grouped.lean](Grouped.lean)) | For n independent groups of c signatures sharing a b-bit prefix, the naive sum over the reuse law equals the (k+1)-term closed form with base 1 - 2^-b + 2^-b (1 - 2^-(h-b) (1 - (1 - 2^-a)^i))^c, raised to the power n. No hypothesis on the parameters. |
| `fors_grouped_closed_one`, `grouped_pmf_one` | Groups of one give back his closed form and the binomial law, for b ≤ h. |
| `fors_grouped_list_closed_eq_naive` | The same for any list of group sizes, which covers a partial last group. |

This is the fair-group law of the study: membership and capacity fixed before any prefix is seen. The adaptive host
models of [the report](../REPORT.md) are not formalized. Like the rest of this study it concerns one term of a
classical accounting.

## Checking it

With Lean 4.36.0 (`lean` and `lake` on the path) and his repository at commit
`03c10bab99755965c21e850f414f1e3efac3f5a4`:

```sh
git clone https://github.com/conduition/sphincs-security-formula-note note
git -C note checkout 03c10bab99755965c21e850f414f1e3efac3f5a4
cp Law.lean Grouped.lean note/lean/SphincsProof/
echo "import SphincsProof.Grouped" >> note/lean/SphincsProof.lean
(cd note/lean && lake build)
```

The build prints one line per theorem naming the axioms it depends on; [build.txt](build.txt) is that output from a
clean build. Every new theorem depends on no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, the same
three as his. Three `example`s check small parameter sets by evaluation (`native_decide`), among them the draft's
a = 13, k = 10, h = 45 with b = 9 and three groups of two.

His repository is released into the public domain (Unlicense) and is not copied here. The same two files are offered
to it as a contribution.
