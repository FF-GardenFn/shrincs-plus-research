# How does sharing an address prefix affect chain coverage?

How often does a fresh target pass pruning with every opening available from earlier signatures at its key? Sharing a prefix changes how often a key is reused while preserving the mean.

[Wang et al., §4.4, PDF pp. 21–26](https://eprint.iacr.org/2026/2374.pdf#page=21) give the exact block probability with acceptance on both sides. We implement their formula and check it on small trees by enumeration.

- **CITED** “The histories are conditioned on acceptance. The target is drawn before pruning, and its acceptance remains part of the event in (20).” (§4.4, PDF p. 21.)
- **CHECKED** The exact count reaches 18 earlier signatures for five standard settings, 21 for 256f and 2 for all three limited-use settings.
- **PROVED** One signature covers exactly one raw target at any feasible budget.
- **NUMERICAL** At the draft routing, sharing raises coverage in every published setting and lowers it in the four-leaf example. All three [limited-use change intervals](DETAILS.md#10-limited-use-intervals) are positive.

## What the signer discloses

**CITED** BPORS-C+BFP is a few-time signature with buckets, hash chains and blockwise forced pruning. Each coordinate selects a bucket and opens distinct chains at depths with a fixed sum. The signer retries until each block of coordinates meets its budget for child-tree authentication nodes. It discloses the counter, openings and authentication data. Different signatures can supply different target openings. Forward hashing supplies shallower openings on the same chain. See [§3.2, PDF pp. 10–11](https://eprint.iacr.org/2026/2374.pdf#page=10) and [§4.2, PDF pp. 16–17](https://eprint.iacr.org/2026/2374.pdf#page=16).

## Three coverage curves

For $r$ earlier signatures at the target key, $C(r)$ denotes the row’s probability or bound.

**DESIGN** The exact curve uses independent accepted histories and counts an independent raw target only if accepted and covered. **Raw** removes both tests. The **paper bound** counts repeated openings as distinct copies [§4.3, Eq. (19), PDF p. 20](https://eprint.iacr.org/2026/2374.pdf#page=20). It bounds both curves. The paper’s intermediate raw-target probability keeps accepted histories. [Sections 2–5](DETAILS.md#2-the-exact-block-formula) derive the counts.

**PROVED** Grouping changes average coverage by a weighted sum of second differences. A pointwise bound does not order them. Each paper bound row reports that curve’s own change.

$$
\Delta^2 C(r)=C(r+2)-2C(r+1)+C(r).
$$

## Published settings and a sign reversal

**DESIGN** The [draft routing](../../weights/) assigns $2^{40}$ signatures to uniform 45-bit addresses. Groups of 20 (last 16) share a fresh 9-bit prefix and draw independent suffixes. Both laws average $1/32$ visits.

Let $\sigma_i$ and $\sigma_g$ denote mean coverage under independent and grouped routing. The last column combines the [signed shares](tables.md) of $\sigma_g-\sigma_i$ at $r=0,1,2,3$ in the [second-difference identity](../../../shared-certificate/second-difference/). Their sum can exceed 100%.

**CHECKED** The first three values come from fractions. Convex ranges include both endpoints and indicate positive second differences. The four-leaf curve is strictly concave throughout. [Settings and printed bounds](DETAILS.md#7-published-parameters-and-printed-bounds) come from [§5.2, Table 1, PDF p. 28](https://eprint.iacr.org/2026/2374.pdf#page=28) and [§5.3, Table 3, PDF p. 30](https://eprint.iacr.org/2026/2374.pdf#page=30).

**NUMERICAL** The last two columns use 220 and 280 decimal digits. Brackets use the paper’s ceiling for missing terms and exclude arithmetic rounding.

| Setting (PDF p.) | Curve | $C(1)$ | $C(2)$ | $\Delta^2 C(0)$ | Convex $r$ | $\log_2(\sigma_g/\sigma_i)$ | Share (%) |
|---|---|---:|---:|---:|---:|---:|---:|
| Four leaves | Exact | 1/12 | 7/48 | -1/48 | none | -4.9569e-11 | 99.999999 |
| 128s (28) | Exact | 2.5678e-45 | 5.0710e-43 | 5.0196e-43 | 0–16 | 1.7551e-8 | 99.95 |
| 128s (28) | Raw | 2.5678e-45 | 3.5672e-42 | 3.5621e-42 | 0–57 | 2.8742e-8 | 99.83 |
| 128s (28) | Paper bound | 2.5678e-45 | 1.0640e-41 | 1.0635e-41 | 0–198 | 3.4403e-8 | 99.70 |
| 128f (28) | Exact | 1.7905e-53 | 1.0351e-45 | 1.0351e-45 | 0–16 | 1.3649e-7 | 54.49 |
| 128f (28) | Raw | 1.7905e-53 | 1.4973e-44 | 1.4973e-44 | 0–57 | 1.4761e-7 | 46.46 |
| 128f (28) | Paper bound | 1.7905e-53 | 5.2082e-44 | 5.2082e-44 | 0–67 | 1.7152e-7 | 30.85 |
| 192s (28) | Exact | 7.2325e-65 | 2.0466e-62 | 2.0321e-62 | 0–16 | 1.8912e-8 | 99.94 |
| 192s (28) | Raw | 7.2325e-65 | 7.9606e-62 | 7.9461e-62 | 0–57 | 2.9197e-8 | 99.73 |
| 192s (28) | Paper bound | 7.2325e-65 | 1.5739e-61 | 1.5724e-61 | 0–198 | 3.6094e-8 | 99.42 |
| 192f (28) | Exact | 1.5937e-72 | 1.0035e-65 | 1.0035e-65 | 0–16 | 1.5537e-7 | 40.52 |
| 192f (28) | Raw | 1.5937e-72 | 6.3486e-65 | 6.3486e-65 | 0–57 | 1.6633e-7 | 33.77 |
| 192f (28) | Paper bound | 1.5937e-72 | 2.8954e-64 | 2.8954e-64 | 0–198 | 1.8756e-7 | 22.72 |
| 256s (28) | Exact | 3.1431e-85 | 5.6766e-82 | 5.6703e-82 | 0–16 | 3.8439e-8 | 99.08 |
| 256s (28) | Raw | 3.1431e-85 | 3.2293e-81 | 3.2287e-81 | 0–57 | 5.4086e-8 | 97.19 |
| 256s (28) | Paper bound | 3.1431e-85 | 7.2702e-81 | 7.2696e-81 | 0–198 | 6.3438e-8 | 95.21 |
| 256f (28) | Exact | 1.2988e-88 | 8.6605e-82 | 8.6605e-82 | 0–19 | 1.8209e-7 | 25.32 |
| 256f (28) | Raw | 1.2988e-88 | 5.9425e-81 | 5.9425e-81 | 0–57 | 1.9846e-7 | 18.27 |
| 256f (28) | Paper bound | 1.2988e-88 | 3.3573e-80 | 3.3573e-80 | 0–198 | 2.2829e-7 | 9.44 |
| 128-24 (30) | Exact | 1.5720e-45 | 1.6065e-43 | 1.5751e-43 | 0 | [8.323e-10, 3.105e-7] | [99.87, 100.13] |
| 128-24 (30) | Raw | 1.5720e-45 | 1.7489e-41 | 1.7486e-41 | 0–57 | 1.4152e-8 | 99.999805 |
| 128-24 (30) | Paper bound | 1.5720e-45 | 2.1779e-41 | 2.1776e-41 | 0–198 | 1.4171e-8 | 99.999804 |
| 192-24 (30) | Exact | 7.7907e-69 | 8.4107e-66 | 8.3952e-66 | 0 | [2.139e-10, 2.112e-6] | [97.40, 102.60] |
| 192-24 (30) | Raw | 7.7907e-69 | 1.2090e-63 | 1.2090e-63 | 0–57 | 1.7988e-8 | 99.996772 |
| 192-24 (30) | Paper bound | 7.7907e-69 | 1.6704e-63 | 1.6704e-63 | 0–198 | 1.8020e-8 | 99.996748 |
| 256-24 (30) | Exact | 8.5329e-88 | 4.5924e-86 | 4.4218e-86 | 0 | [1.707e-9, 9.581e-8] | [98.62, 101.38] |
| 256-24 (30) | Raw | 8.5329e-88 | 2.5498e-85 | 2.5327e-85 | 0–57 | 1.7677e-8 | 99.97 |
| 256-24 (30) | Paper bound | 8.5329e-88 | 4.2228e-85 | 4.2057e-85 | 0–198 | 2.0310e-8 | 99.96 |

## What pruning changes

**CHECKED** On the [four-leaf tree](DETAILS.md#6-selection-and-depth-on-four-leaves), acceptance falls from $1$ to $1/3$ when only siblings pass. At two visits exact coverage falls from $43/144$ to $7/48$, a factor of $21/43$. At three visits the factor is $333/847$. The paper’s bound stays at $1/2$ and $1$, respectively.

For every published setting, exact coverage is below raw coverage at two visits and at three wherever computed. For 128f the exact values are 6.91% and 3.70% of the raw values.

## What remains open

**OPEN** Exact limited-use counts beyond two visits and the published exact curves’ turning points remain unknown here. The comparison assumes an unchanged disclosure law at fixed count. Primitive security, counter exhaustion and a full security reduction lie outside its scope.

## How to check

Run `python3 -B check.py --verify` with Python 3.9 or later and assertions enabled. It compares both pages, [tables](tables.md), [complete](summary.json) and [partial](partial.json) results and [the record](selfcheck.out). Omit `--verify` to print the record. The [separate block runs](DETAILS.md#11-reproducing-the-calculations) took about 76 minutes in total.
