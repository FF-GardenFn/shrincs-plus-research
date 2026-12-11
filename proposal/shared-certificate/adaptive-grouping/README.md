# How many signatures can share one top certificate?

**Question.** At $2^{40}$ signatures per key, how large can a group be before sharing the top nine route bits takes
the FORS reuse term below 128 bits? The answer depends on what the host can see when it decides to spend the next
slot. A fresh target is drawn independently after signing. The figures below assume independent private hash trials.
They concern one term of a classical accounting, not a proof for the complete scheme.

**CHECKED.** Largest group cap at or above 128 bits, including the mixed design's 11-bit filter once per raw target
query. Without that filter, even independent routes give the mixed design only 119.338979 bits.

| What the host can do | Draft (5,777 bytes) | Mixed layers (5,131 bytes) |
|---|---:|---:|
| Use fair groups: capacity fixed and charged before the prefix is revealed, no refunds | 2,853,309,960 | 1,185,463,513 |
| Pay for a starter, then append after seeing prefixes only; fresh target | 6 | 3 |
| Pay for a starter, then append after seeing full paid signatures; fresh target | 6 | 3 |
| Append under the same charges with the target prefix known beforehand | 1 | 1 |
| Retry prefix previews for free; fresh or known target prefix | None | None |

For example, fair groups of 20 give the draft 130.23771820 bits. At the same cap, letting the host size groups
after seeing prefixes gives about 123.9 bits (123.87102 to 123.87746). Even with full feedback, cap 6 gives
128.00597 to 128.02593 bits; at cap 7 a feasible policy already gives at most 127.61720. These intervals describe
a fresh target. With free previews, a uniform target still has to land in the chosen prefix (95.92143 bits for the
draft); a target known to be there does not (86.92143).

**Signing rule.** For fair groups, fix the capacity schedule in advance. For a group of 20, commit the ordered
messages and reserve all 20 slots before revealing any prefix. Keep trials private and release the signatures
together. Charge canceled and partial groups in full against one budget across all devices and restores of the key.
If the interface permits appends, charge each fresh starter before its preview and each follower before its draw.
For a fresh target, enforce cap 6 on the draft or 3 on the filtered
mixed design. To use the prefix-only figures, keep suffixes and FORS indices out of all subsequent allocation
decisions, including decisions about later groups.

## The reuse calculation

Let $R$ count earlier visits to the target address, and let $G(z)=E[z^R]$. Differentiating this finite polynomial
term by term gives the standard identity

$$
E\!\left[\binom{R}{j} z^R\right] = \frac{z^j}{j!}G^{(j)}(z).
$$

If a justified few-time bound $g(r)$ is an exponential polynomial, write it as a sum of terms
$c_{ij}\binom{r}{j}z_i^r$. The identity gives its expectation exactly from $G$ and its derivatives. For FORS,
$g(r)=(1-(1-2^{-a})^r)^k$, where each of the $k$ trees has $2^a$ possible indices. Expanding the outer power
requires just $k+1$ values of $G$. With independent routes, $G$ is binomial: this gives
[conduition's closed form](https://conduition.io/cryptography/sphincs-security-formula/)
([note and binomial proofs](https://github.com/conduition/sphincs-security-formula-note)).

Grouping changes the distribution of $R$. To use this framework we need the right $G$ for the signing rule, a
conditional bound that remains valid under what the host observes, and an evaluation with controlled error.

**PROVED in the model.** [The report](REPORT.md) gives exact generating functions for fair groups, including the
partial last group; for paid appends with a known target prefix, by a finite recursion; and for free prefix
previews, where putting every paid slot in one prefix is optimal. For both paid append rules with a fresh target it
gives generating functions that bound FORS coverage. They do not identify the optimal host's distribution.

**Machine-checked.** For fair groups the closed form is also proved in Lean 4, as an extension of conduition's
formalization: the formula for any finite law of the reuse count, the derivative identity above, and the fair-group
instance with its reduction to his formula for groups of one ([lean/](lean/)).

The prefix and the FORS indices occupy disjoint bits of an ideal digest. Conditioning on a prefix preview therefore
leaves those indices independent. A decision that reads revealed indices can change the answer: in the report's
three-slot example, conditioning on two visits selects two different marks, giving coverage 1 where the usual
conditional formula gives 3/4. The full-feedback bound allows for this selection.

## Reproducing

From the repository root, with Python 3 and the standard library:

```sh
d=proposal/shared-certificate/adaptive-grouping
python3 -B "$d/G.py" build
python3 -B "$d/verify.py"
python3 -B "$d/closed-form/check.py" > "$d/closed-form/check.out"
python3 -B "$d/closed-form/grouped.py" > "$d/closed-form/grouped.out"
```

[The closed-form check](closed-form/check.out) gives the draft's coverage as `6.230748874885931e-40`
(130.237718 bits), equal to conduition's reference in every printed digit. For 5,131 bytes it gives 130.338979 bits
with the filter, the same **+2.338979** margin as the [published calculation](../../mixed-layers/REPORT.md).
[The grouped check](closed-form/grouped.out) tests the derivative identity on a small binomial and evaluates fair
groups of 2, 20 and 1,000. At 20 the draft loses about $2.34\times10^{-8}$ bits relative to independent routes.

[The verifier](verify.py) checks all 15 published fair entries and containment in 21 earlier adaptive intervals.
It exhausts small games with exact fractions, compares against positive binomial sums, checks both sides of each
cap boundary and regenerates [all 264 rows](results.tsv) and the report byte for byte. The main calculation uses
directed decimal rounding; each printed TSV endpoint is within $10^{-80}$ bit of its mathematical value. The gap
between endpoints in the paid append games is uncertainty about the optimal policy. [RUNS.md](RUNS.md) gives the
checks and file digests.

**OPEN.** The exact optimal policies for both fresh paid append games remain unknown. A real signer still needs a
reduction to the assumed private trials and crash-safe reservation across uses of the key. Leakage, interoperability,
consensus validation, the other classical terms and the quantum analysis remain open.
