# When do BPORS+FP signatures cover a fresh draw?

A bucket-thinned few-time signature with forced pruning (BPORS+FP) reveals a selection of secret leaves and enough tree nodes to authenticate them. The signer tries new encodings until the authentication data fit. After several signatures at the same key, how often does one fresh draw fit and need only secrets that have already appeared?

The distinction matters when estimating the few-time contribution to a signature scheme's security bound. Each earlier signature had to fit one common budget across several trees. A target can reuse a cheap opening from one signature and a costly opening from another. Whether the result fits depends on which leaves were disclosed together.

At all ten published settings, multiplying the probabilities of acceptance and coverage understates the joint probability after two signatures. Ignoring both tests overstates it. At one limited-use setting fewer than one in forty million raw draws pass, yet joint coverage retains more than half of unrestricted coverage. Selecting only the earlier signatures has a much smaller effect, which can have either sign.

## What counts as coverage

**DESIGN** Fix one bottom key. A raw encoding has $K$ independent coordinates. Each chooses a uniform $B$-bit bucket label, then a uniform subset of $k$ distinct leaves out of $t$ in that bucket. We take $K,B\ge1$ and $1\le k\le t$. A secret is identified by its coordinate, label and leaf position. Different signatures can supply different secrets. A target is covered when all the secrets it needs have appeared.

**CITED** Ren, Zhang and Yu give the budget in [*Shorter Hash-based Signatures via Bucket Thinning*, §3.3, PDF pp. 10–11](https://eprint.iacr.org/2026/1328.pdf#page=10). “It counts the $KB$ outer authentication nodes and all child Octopus authentication nodes across the $K$ selected children.” They specify the retry rule. “Signing hashes the digest with a counter until the selected $K$ child openings fit inside the global authentication budget.”

**DESIGN** Octopus authenticates the selected leaves together. At a branch with selected leaves on just one side, it supplies the root of the other side. A candidate passes if the total including the outer paths is at most $m_{\max}$. Write $\tau_{\rm glob}$ for its pass probability, assumed positive. Each visit uses fresh independent uniform trials up to the first success. The target gets one independent raw trial.

For $r$ earlier visits, called the history, use the following probabilities.

- $C(r)$ is the probability that the target passes and is covered by the accepted history.
- $H(r)$ drops only the target test. The earlier signatures still had to pass.
- $C_{\rm raw}(r)$ drops both tests. The earlier encodings are raw draws too.
- $U(r)$ is a ceiling that allows each matching bucket as many distinct disclosed leaves as its number of visits permits.

**CITED** The authors explain the first relaxation in [§4.2, PDF p. 14](https://eprint.iacr.org/2026/1328.pdf#page=14). “This step deliberately discards the acceptance event and does not use rejection sampling as an independent security gain.”

**PROVED** We have $C(r)\le H(r)\le U(r)$. All four curves vanish at zero and agree at one visit. One signature can cover only its own encoding. With an accepted signature that exact copy already passes. [Details §§1–4](DETAILS.md#1-the-fixed-key-experiment) derive the probabilities and the ceiling.

## Results after two visits

**CHECKED** Both tests are counted exactly through two visits in 9 rows and through three in 8 rows (intro, 128s, 128f, 192s, 192f, 256s, 256f, 128-24). The introductory row also has an exact fourth value. At 192-24 we have an interval for $C(2)$ and an exact $H(2)$. The [inventory](DETAILS.md#18-counts-and-reproduction) identifies which values use saved counts.

**DESIGN** The [parameter table](DETAILS.md#9-published-parameters-and-signs) gives $(K,B,t,k,m_{\max})$ and the source of each row. The suffixes s and f denote short signatures and fast signing. The rows ending in -24 are the limited-use sets. The first six numerical columns concern a single key. The last column averages over all visit counts under the reference routing below.

**CHECKED** The factor is $C/(\tau_{\rm glob}H)$. It compares the probability of passing among covered targets with the raw pass rate. Independence would give one. Values round to nearest from fractions and ranges round outward.

| Set | Pass rate | $C(2)$ | $C/C_{\rm raw}$ | $H/C_{\rm raw}$ | $C/U$ | Factor | Change in bits |
|---|---:|---:|---:|---:|---:|---:|---:|
| intro | 1.6199e-5 | 1.838610e-41 | 0.22326 | 1.0039797 | 0.185010 | 1.3727e+4 | 6.94290e-9–6.95436e-9 |
| 128s | 2.3685e-5 | 2.700469e-43 | 0.30875 | 1.0013623 | 0.277200 | 1.3018e+4 | 9.77900e-9–1.34989e-8 |
| 128f | 4.3884e-3 | 4.820065e-55 | 0.09658 | 1.0032993 | 0.043766 | 2.1935e+1 | 3.73300e-8–9.70589e-7 |
| 192s | 7.0974e-6 | 1.838039e-63 | 0.30892 | 1.0034437 | 0.255101 | 4.3376e+4 | 1.54816e-8–2.75538e-8 |
| 192f | 1.0090e-3 | 7.099966e-70 | 0.07137 | 1.0034119 | 0.027000 | 7.0499e+1 | 3.75721e-8–5.63798e-7 |
| 256s | 3.6619e-6 | 4.379958e-83 | 0.18533 | 1.0001353 | 0.158657 | 5.0603e+4 | 2.87713e-8–7.24790e-8 |
| 256f | 2.9320e-4 | 3.709308e-84 | 0.05852 | 1.0000667 | 0.036790 | 1.9957e+2 | 3.75753e-8–5.55578e-7 |
| 128-24 | 2.2030e-8 | 9.869043e-41 | 0.58268 | 1.0001373 | 0.576053 | 2.6445e+7 | 2.69419e-10–2.69423e-10 |
| 192-24 | 1.2016e-8 | 8.440231e-62–1.782883e-61 | 0.29557–0.62437 | 0.9999970 | 0.294624–0.622354 | 2.4599e+7–5.1964e+7 | 3.48929e-10–1.15749e-9 |
| 256-24 | 1.2913e-8 | 1.579565e-82 | 0.24230 | 0.9999957 | 0.239362 | 1.8765e+7 | 1.57268e-9–3.24804e-9 |

At the introductory tuple $(K,B,t,k,m_{\max})=(4, 7, 132, 5, 87)$ the joint probability is 1.838610e-41, or 22.3% of unrestricted coverage. It is 0.185010 of the paper’s bound, so the bound is about 5.4 times the joint value. A raw target passes about once in 61,730 draws. Among covered targets about 22% pass. This makes the joint probability about 13,727 times the product of the marginals. With one visit the factor is the reciprocal pass rate, 61730.30.

At 256f joint coverage retains 5.9% of unrestricted coverage. At 128-24 it retains 58.3%, even though the pass rate is only 2.2030e-8.

An exact copy of either earlier encoding already passes. [Counting those copies](DETAILS.md#112-an-initial-convex-range) explains 59.3% of joint two-visit coverage at 128-24 and 4.4% at intro. These shares use joint coverage as the denominator.

In decreasing order of pass rate, 128s, intro and 192s retain 30.9%, 22.3% and 30.9%. Several parameters change between rows, so this comparison cannot isolate the effect of changing a budget.

## What changes when only histories must pass

**CHECKED** Selecting histories alone changes two-visit coverage by less than one percent in each row. At the introductory parameters $H$ is 100.4% of unrestricted coverage. Only two rows show a decrease. The ratio is 0.99999696 at 192-24 and 0.99999568 at 256-24. A [separate count](DETAILS.md#151-an-independent-check-on-the-history-effect) using just the first two overlap corrections confirms the sign at 192-24.

In the [small controls](DETAILS.md#5-selection-in-small-experiments) the same tree gives ratios of 1.023471 and 0.988112 as the budget tightens. This comparison holds the tree and raw distribution fixed.

At two visits the smallest factor is 21.94 at 128f. The factors are below 200 on the fast-signing rows and above one million on the limited-use rows. In decreasing order of pass rate, 128-24, 256-24 and 192-24 give 26,445,197, 18,764,931 and at least 24,599,636 times the product.

Wherever the three-visit value is exact, the factor falls from the second visit to the third and remains above one. At three visits every joint probability is still below unrestricted coverage and above the product, even allowing for the two intervals.

The [full tables](tables.md) give the two test conventions, products and second differences. A positive forward second difference means that the gain from one more visit increases at the next step.

## Changing the routing

**DESIGN** The [reference routing](../../README.md#notation-and-the-reference-routing) places $N=2^{40}$ signatures at addresses of $h=45$ bits. Independent routing draws a fresh uniform address each time. Grouped routing fixes groups of 20 with a final group of 16. Each group draws an independent uniform 9-bit prefix. Each member draws an independent uniform suffix. Routing is independent of the openings.

For an independent uniform target address, let $R$ count earlier visits there. Each signature hits with probability $p=2^{-h}$ and the mean is $Np=1/32$ under either policy. Write $\sigma_i$ and $\sigma_g$ for the corresponding means of $C(R)$. The last column reports $\log_2(\sigma_g/\sigma_i)$.

**PROVED** A pointwise ceiling on coverage does not order changes in coverage. The [routing calculation](DETAILS.md#14-tighter-bounds-for-an-incomplete-curve) first removes visits that miss every target bucket. It counts some of the remaining match patterns exactly and bounds the rest. Each unknown probability has one value shared by both routed sums. Rational arithmetic encloses the visit laws, omitted tails and logarithm.

**CHECKED** Grouping raises joint coverage in all 10 rows. The introductory log ratio lies in 6.9429009e-9–6.9543535e-9 bits. The [tables](tables.md) also bound the independent mean and the change separately.

**NUMERICAL** The earlier introductory range of 6.9340e-9–7.0388e-9 bits uses the same first four joint counts with a coarser treatment of the missing terms. The [baseline comparison](DETAILS.md#16-the-original-introductory-comparison) retains that calculation.

**CHECKED** At the introductory parameters the five-visit and six-visit joint probabilities lie in 1.022334e-38–1.872882e-38 and 3.867322e-38–1.016274e-37, respectively. These bounds include histories that miss every target bucket.

**OPEN** At 192-24 the union sizes determine $H(2)$. The [positional bounds](DETAILS.md#15-counting-positional-choices-on-the-widest-tree) leave uncertainty in the total number of covered targets meeting the budget. Later visits also leave uncertainty, especially where coverage grows rapidly. The exact later values and the location and uniqueness of a change of sign for each joint curve remain open. The [sign bounds](DETAILS.md#11-signs-with-accepted-histories) cover specific ranges. This comparison gives no security reduction, result for an adaptive host, or estimate at the papers’ own routing budgets.

## How to check

**DESIGN** Run `python3 -B check.py --verify` with Python 3.9 or later and the standard library. It compares [the record](selfcheck.out), [the data](summary.json), [the tables](tables.md) and numerical statements on both pages with the run. Without an option it prints the record. The regular check recomputes part of each saved calculation. [Details §18](DETAILS.md#18-counts-and-reproduction) lists the separate commands and their costs.

**NUMERICAL** The regular check takes about two minutes. The reported times for the longer three-visit counts were 85 s at 192s, 12 min 2 s at 256s, 2 min 18 s at 128f, 4 min 31 s at 192f, 22 min 23 s at 256f and 2 min 41 s at 128-24. Two visits at 256-24 took 18 min 23 s. Four at intro took about 6 minutes. Run the commands one at a time.
