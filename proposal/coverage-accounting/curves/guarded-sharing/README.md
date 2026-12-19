# Coverage under guarded sharing

How likely is a fresh target encoding to pass the signer’s tests and have all its openings supplied by earlier signatures at the same address? How does the probability change when groups of signatures share an address prefix?

Each bottom address selects a few-time key. Each signature at that address counts as a visit. Two visits can supply different parts of a route even when neither supplies the whole route. Sharing a prefix changes how often signatures meet at a key while keeping the mean visit count fixed. At the draft routing, coverage increases for every published parameter set.

## Results

A route passes through one tree per layer. Write $r$ for the number of earlier signatures at the target key and $C(r)$ for the joint probability of acceptance and coverage. The second difference compares the gain from visit $r+2$ with the gain from visit $r+1$.

- **PROVED** With at least three layers, the second visit adds more coverage than the first for every legal parameter choice. Two layers can give the opposite sign. [Details §4](DETAILS.md#4-when-two-histories-are-needed)
- **CHECKED** For all ten published sets, the gain per visit grows strictly at indices $0$ through $57$ on all three curves. [Details §7](DETAILS.md#7-where-the-curves-bend)
- **PROVED** Every published curve eventually becomes strictly concave. In the paper’s plain example the second difference is positive through $3$ and negative from $4$ onward. [Details §7](DETAILS.md#7-where-the-curves-bend)
- **NUMERICAL** For 192f the first four terms in the weighted sum below account for about 1.76% of the increase. For each limited-use set the first term alone accounts for more than 95%. The calculations use 220 and 280 decimal digits. [Details §8](DETAILS.md#8-coverage-under-the-draft-routing)

## What a signature discloses

**CITED** In guarded sharing, a leaf in one tree selects the next tree on a route. Several leaves can share that tree’s root. Each such leaf binds the root to its own secret, called a guard. BGS-CC combines bucket thinning, guarded sharing, chain encoding and compression by rejection sampling. The encoding selects one bucket per coordinate and one route through that bucket’s trees. A signature gives a counter, authentication paths and points on the guard and sibling hash chains. A target needs all its openings, either disclosed directly or computable by forward hashing. “Each guard must be supplied by at least one history” (§3.5, PDF p. 12). The signer retries if an independent value fails a threshold test or a binary rank names no legal encoding. See [Ren and Yu](https://eprint.iacr.org/2026/2502.pdf#page=14), §1, PDF p. 3, §§4.2–4.4, PDF pp. 14–18, and §5.3, PDF p. 21. [Details §1](DETAILS.md#1-the-coverage-experiment) gives the paper’s rule.

## Three curves

The [fixed-count calculation](DETAILS.md#2-calculating-the-curves) separates the signer’s tests from the paper’s numerical upper bound.

**DESIGN** The **exact** curve follows Ren and Yu (§2.3, PDF p. 6). It draws each earlier signature, or history, independently from successful trials and draws the target independently before filtering. **Raw histories** draw every encoding uniformly from the legal space and ignore both tests. The **paper’s bound curve** uses the exact local test through $24$ visits to a tree ($28$ for 256f). Above the cutoff, one hit on the target slot suffices there. This is the upper bound used in §6, PDF p. 27. Its second differences need not bound those of the exact curve.

With no histories, the probability is zero because the target needs a guard. A positive second difference means that the gain per visit grows.

$$
\Delta^2 C(r)=C(r+2)-2C(r+1)+C(r).
$$

## Published sets at the draft routing

The table uses the exact curve. Group members share a uniform prefix and draw independent suffixes. Write $\sigma_i$ and $\sigma_g$ for coverage averaged over visits under independent and grouped routing, respectively.

**DESIGN** The [draft routing](../../weights/) uses $2^{40}$ signatures, $45$ address bits and a shared $9$-bit prefix in groups of $20$, with a final group of $16$.

**CITED** “Ours” is the component in §1, Table 1, PDF p. 3. The other names come from §6, Table 5, PDF p. 24. The last three rows are the limited-use sets. [Details §5](DETAILS.md#5-parameter-sets) gives the inputs.

**CHECKED** The probabilities and second differences are rounded from rational values. The convex range lists indices of strictly positive second differences.

**NUMERICAL** The last two columns give the log ratio in bits and the share of the increase carried by indices $0$ through $3$ in the [weighted sum of second differences](../../../shared-certificate/second-difference/). For Forest of Random Subsets (FORS) at the same routing, $\log_2(\sigma_g/\sigma_i)\approx2.34\times10^{-8}$ ([note §4](../../../shared-certificate/second-difference/#4-reproduction-checks)).

| Set | PDF page | $C(1)$ | $C(2)$ | $\Delta^2 C(0)$ | Convex at $r$ | $\log_2(\sigma_g/\sigma_i)$ | Share at $0$–$`3`$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Ours | 3 | 4.0178030e-41 | 4.9871323e-39 | 4.9067762e-39 | 0–57 | 8.42686862e-9 | 99.999990% |
| 128s | 24 | 4.0626024e-49 | 2.3970482e-44 | 2.3969669e-44 | 0–57 | 3.55657606e-8 | 99.707087% |
| 192s | 24 | 3.7671625e-69 | 7.1995588e-64 | 7.1994835e-64 | 0–57 | 3.58848887e-8 | 99.622013% |
| 256s | 24 | 2.6803650e-88 | 8.7292399e-83 | 8.7291863e-83 | 0–57 | 5.23310704e-8 | 97.781041% |
| 128f | 24 | 1.1693346e-51 | 1.4993087e-45 | 1.4993064e-45 | 0–57 | 1.46171213e-7 | 46.223841% |
| 192f | 24 | 5.6829036e-82 | 1.3274841e-72 | 1.3274841e-72 | 0–57 | 2.88453198e-7 | 1.763398% |
| 256f | 24 | 1.9655550e-92 | 6.7597479e-84 | 6.7597479e-84 | 0–57 | 2.43610046e-7 | 6.734080% |
| 128-24 | 24 | 2.2981295e-43 | 2.5076575e-40 | 2.5030612e-40 | 0–57 | 1.21109633e-8 | 99.999991% |
| 192-24 | 24 | 2.4688476e-64 | 1.9883023e-60 | 1.9878085e-60 | 0–57 | 1.27524821e-8 | 99.999988% |
| 256-24 | 24 | 8.3647811e-85 | 1.3622229e-79 | 1.3622062e-79 | 0–57 | 1.28111610e-8 | 99.999991% |

## What acceptance changes

**PROVED** The exact curve is the raw curve multiplied by the single-trial acceptance probability $\tau$. Forced pruning selects by proof size, while these fixed-length signatures use tests that leave all legal routes and chain choices equally likely. [Details §1](DETAILS.md#1-the-coverage-experiment)

**CHECKED** In the [small experiment in §3](DETAILS.md#3-exhaustive-experiments), raw coverage is $1549/11664$ after two visits and $3967/15552$ after three. At both counts the exact and bound curves coincide. They equal the raw values multiplied by $9/16$, $9/32$ or $9/64$ as the threshold is lowered.

## What remains open

**OPEN** The transition to concavity for the published sets is unknown. The experiment assumes a fresh target and the same conditional disclosure law under both routings. It gives no security reduction or guarantee for an adaptive policy.

## How to check

Use Python 3.9 or later with assertions enabled. Run `python3 -B check.py` here to print [the record](selfcheck.out). Run `python3 -B check.py --verify` to compare the run with that record, [summary.json](summary.json) and both pages. [Details §10](DETAILS.md#10-reproducing-the-calculation) describes the independent checks.
