# PORS coverage with forced pruning

How often do two signatures at the same key reveal everything a fresh message needs? The few-time signature scheme PORS opens a fixed number of distinct leaves in one binary hash tree. Forced pruning keeps only sets whose authentication data fit a budget. A new digest must both pass that test and ask for leaves the two signatures have already opened.

The signer can try another counter when a set fails. The fresh digest gets one trial. A target assembled from two signatures may lose much of the path sharing that made each signature short. Even so, a covered target can be far more likely to pass than an arbitrary one. This difference matters when averaging coverage over the number of signatures sent to a key.

With 65,536 leaves, 12 openings and a limit of 112 authentication nodes, the exact probability after two signatures rounds to $1.52247411636823\times10^{-44}$. Of the covered targets, 7.3786979% pass. The count avoids listing target shapes. Bounds for later visits also show how much coverage increases when groups of signatures share an address prefix.

## The experiment

**CITED** In [Abri and Katz, ePrint 2025/2069](https://eprint.iacr.org/2025/2069.pdf#page=9), §3.2, PDF p. 9, the signer maps the digest and a counter to “$`k`$ distinct indices” until Octopus returns “at most $m_{\max}$ authentication nodes”. Octopus combines the paths of the selected leaves. The counter and the selected secrets are separate from this node budget.

**DESIGN** The tree has $t$ leaves. A raw draw is a uniform set of $k$ leaves. The budget is $m=m_{\max}$. Of $T=\binom tk$ possible sets, $A>0$ pass. Write $\tau=A/T$ for the acceptance probability. Each signing slot uses its own independent raw trials until success. Call its accepted set a history. The target is one independent raw draw at the same key.

| Curve | Histories | What the target must do |
|---|---|---|
| $C(r)$ | $r$ accepted sets | Pass and lie in their union. |
| $U(r)$ | $r$ accepted sets | Lie in their union. |
| $C_{\rm raw}(r)$ | $r$ raw sets | Lie in their union. |
| $\alpha(r)$ | Cardinality ceiling | Fit inside a set of $\min(kr,t)$ leaves. |

**PROVED** Each history is uniform over the passing sets. Earlier openings supply the authentication nodes as well as the requested secrets. With no history a nonempty target cannot fit. With one, inclusion forces equality and the matching set passes. Thus $C(0)=0$ and $C(1)=1/T$ for every positive acceptance rate. [Details §2](DETAILS.md#2-the-one-key-experiment) gives the argument and the raw curve.

## Counting two histories

Call two targets the same shape if swaps of equal child subtrees turn one into the other. Shapes can vary greatly in the number of labelled sets they represent. A direct sum over shapes works for small trees.

**CHECKED** At $(65536,12,112)$, 39,997,679,365 of 40,526,414,786 target shapes pass. The fraction of labelled sets that pass is only 1.123439e-5.

**PROVED** Mark a subset of each history so that the union of the marks is the target. A target leaf available on both sides has two ways to be marked once and one way to be marked twice. Give that last choice weight $z$. The factor $2+z$ becomes one at $z=-1$, even if the histories coincide. Every successful triple of two ordered histories and a target then contributes exactly once.

On a perfect tree, descend one level at a time. Keep five counts of active nodes, one for each history, one for each set of marks and one for their union. The last three determine how many parents have marks on both sides. Once the marked children are placed, each history can fill its other positions independently. Three running sums test the budgets of the two histories and the target. [Details §3](DETAILS.md#3-the-exact-pair) proves the transfer and explains how the computation limits storage.

**CHECKED** The [exact fraction](tables.md#1-exact-pairs) lies inside the earlier assignment interval [1.461875e-44, 1.642887e-44]. This is between 7% and 8% of raw coverage. [Details §4](DETAILS.md#4-an-assignment-enclosure) gives the separate enclosure, which stops tracking common paths partway down the tree.

With two raw histories, coverage is 2.0633350322e-43. Selecting the histories raises it to 2.0633371057e-43 before the target test, an increase of about 1.004927 parts per million. The much larger change comes from rejecting covered targets. The conditional passing fraction is $C(2)/U(2)$.

## Other parameters

**CITED** [Ren, Zhang and Yu, ePrint 2026/1328](https://eprint.iacr.org/2026/1328.pdf#page=4), §1.1, Table 1, PDF p. 4, specify “For PORS+FP, $(t,k,m_{\max})=(65536,12,112)$.” Abri and Katz, §1.1, Table 1, PDF p. 4, use “$`k=2^4`$”, “$`T=t=6400`$” and “$`m_{\max}=107`$”. Their $T$ counts leaves.

**CHECKED** At $(131072,10,103)$ the exact pair probability rounds to 3.69436897e-41. At $(6400,16,107)$ it lies in [5.13558e-42, 1.18505e-39]. The [parameter tables](tables.md#3-parameter-rows) include 96 appendix rows under the tree-size reading in [Details §1](DETAILS.md#1-sources-and-parameters).

The basic bounds put $C(2)$ below raw coverage in 115 of 116 rows. Counting pairs of shared leaves and allowing for the smaller cost of a repeated leaf brings the last upper ratio down to 0.997880 for 128f1. Thus all 116 comparisons are strict under this reading. [Details §5](DETAILS.md#5-bounds-on-left-filled-trees) gives the proof for trees with unequal leaf depths as well.

## What grouping changes

**DESIGN** The [reference routing](../../#notation-and-the-reference-routing) sends $N=2^{40}$ signatures to addresses of $h=45$ bits. The chance of a visit to a given key is $p=2^{-h}$. Compare independent uniform addresses with fixed groups of 20 sharing a uniform 9-bit prefix, with a final group of 16. Groups are independent, suffixes are independent and uniform, and routing is independent of the encoding trials. Both policies give a mean of $1/32$ visits.

Let $R$ count visits to a fresh independent address. Write $\sigma_i$ and $\sigma_g$ for the expectations of $C(R)$ under independent and grouped routing. The [routing identity](../../../shared-certificate/second-difference/) expresses $\sigma_g-\sigma_i$ as a sum of second differences $D(r)=C(r+2)-2C(r+1)+C(r)$ with [weights](../../weights/) $w_r$. A positive difference means that the next visit adds more coverage than the preceding one. The signed share $s_r=w_rD(r)/(\sigma_g-\sigma_i)$ can exceed one when other terms are negative.

**CHECKED** At the larger example $C(3)$ lies in [1.686705e-42, 5.282499e-42]. The [cut calculation](DETAILS.md#6-three-or-more-histories) follows joint placements through depth 5 and bounds how much path sharing can occur below it. It handles up to 6 contributing histories for the later visits.

The earlier routing interval was [1.2650e-8, 1.0493e-7] bits. Sharing the same unknown first-completion coefficients across visits gives [2.9987313e-8, 4.1057446e-8] bits. The [routing comparison](tables.md#2-reference-routing) shows what changes when only the third visit is tightened. [Details §§7–9](DETAILS.md#7-first-completion) give the expansion, sign tests and rational endpoint checks.

**CHECKED** The local columns and convex ranges below use exact counts or rational bounds. “Convex” gives the initial indices with $D(r)>0$ as far as established. Brackets include rounding and both omitted expectation tails.

**NUMERICAL** Unbracketed routing changes and shares use 220 and 280 decimal digits. Each row substitutes its own curve. A pointwise ceiling on coverage need not bound its change under grouping.

| $(t,k,m)$ and curve | $C(1)$ | $C(2)$ | $D(0)$ | Convex $r$ | $\log_2(\sigma_g/\sigma_i)$ | $s_0,s_1,s_2,s_3$ |
|---|---:|---:|---:|---|---:|---|
| (65536,12,112) accepted | 7.63863e-50 | 1.522474e-44 | 1.522459e-44 | 0–2411 known | [2.9987e-8, 4.1058e-8] | [5.75e-2, 1.80e-1]<br>[3.48e-1, 8.19e-1]<br>[9.48e-2, 5.06e-1]<br>[7.36e-3, 7.89e-2] |
| (65536,12,112) raw histories | 7.63863e-50 | 2.063335e-43 | 2.063334e-43 | 0–13568 | 4.6755e-8 | 3.33e-2, 4.79e-1, 4.03e-1, 7.87e-2 |
| (65536,12,112) paper bound curve | 7.63863e-50 | 2.065603e-43 | 2.065602e-43 | 0–5459 | 4.6774e-8 | 3.32e-2, 4.79e-1, 4.03e-1, 7.88e-2 |
| (64,12,23) exact | 3.04487e-13 | 1.599434e-7 | 1.599428e-7 | 0–11 | 2.9969e-8 | 1.69e-1, 6.67e-1, 1.56e-1, 8.30e-3 |
| (64,12,17) exact | 3.04487e-13 | 2.831686e-8 | 2.831625e-8 | 0–10 | 2.4213e-8 | 2.99e-1, 6.02e-1, 9.43e-2, 3.86e-3 |
| (64,12,11) exact | 3.04487e-13 | 1.985034e-9 | 1.984425e-9 | 0–10 | 1.5904e-8 | 6.72e-1, 3.10e-1, 1.77e-2, 3.69e-4 |
| (4,2,2) exact | 1/6 | 19/36 | 7/36 | 0 | 2.1629e-10 | 1.02e+0, -2.21e-2, -2.71e-4, -1.59e-6 |
| (4,2,1) exact | 1/6 | 1/4 | -1/12 | none | -9.8751e-11 | 9.84e-1, 1.54e-2, 1.20e-4, 6.26e-7 |

**CHECKED** With four leaves and two openings, budget 1 admits only siblings. Selecting histories raises untested coverage from 19/36 to 7/12. Only 3/7 of those covered targets pass. The change under grouping is negative. Budget 2 accepts every pair and reverses the sign.

## Limits and reproduction

**OPEN** The exact third visit at the larger example and the first change of curvature of its accepted curve remain unknown. The routing endpoints allow combinations of coefficients that may be incompatible. These comparisons give no universal ordering for other parameters, security reduction or quantum bound. The reference workload differs from the papers’ workloads.

Run `python3 -B check.py --verify` with Python 3.9 or later and assertions enabled. It takes about two minutes and checks the pages, [record](selfcheck.out) and [curve data](summary.json). Without options it prints the record. With `--json` it prints the data. [Details §10](DETAILS.md#10-reproduction) lists the exhaustive checks.

The longer calculations use the same interpreter and standard library. Run each command separately and compare standard output with the corresponding file.

| Command | Saved result | Approximate time |
|---|---|---|
| `python3 -B pairs.py` | [pairs.out](pairs.out) | four minutes |
| `python3 -B bounds.py` | [bounds.out](bounds.out) | four minutes |
| `python3 -B contributors.py` | [contributors.out](contributors.out) | eleven minutes |
