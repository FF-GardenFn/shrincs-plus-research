# What changes when signatures share an address prefix?

Research note · 16 December 2026

**Result.** In the fixed-group model, the change in the probability of covering a fresh target is a weighted sum of second differences of the few-time scheme's coverage curve. The routing policy determines the weights. The scheme determines the curve. A second term is needed when the policy changes what is disclosed at a given visit count.

This note is an elementary probability calculation. It makes no priority claim. The numerical results refer to one classical coverage experiment and do not certify the security of a signature scheme.

## 1. The experiment

Choose an independent uniform target address of $h$ bits and a fresh raw target encoding. Let $R$ be the number of earlier signatures that used this address out of $N$ signatures under one key. Put $p=2^{-h}$. Let $C(r)$ be the probability that the target passes its acceptance test and that the required openings are available from $r$ earlier accepted disclosures at that address. The signing histories use the accepted distribution. The fresh target is drawn before filtering.

For the pure routing calculation assume the conditional coverage curve is identical for the two policies. A sufficient condition is that, conditional on $R=r$, the disclosures have the same joint distribution under both policies and the target follows the same independent law. Disclosures within a single signature may be correlated. Each construction must justify its own model of what can be computed from pooled disclosures.

With $G(z)=\mathbb E[z^R]$ the coverage probability is $`\sigma=\sum_r [z^r]G(z)\,C(r)`$.

## 2. The smallest experiment

Consider two earlier signatures. Under independent routing both hit the target address with probability $p^2$. With a shared uniform $b$-bit prefix and independent uniform suffixes this probability is $2^bp^2$. Each still hits individually with probability $p$. Thus the change in the probabilities of zero, one and two visits is

$$
(d,-2d,d), \qquad d=p^2(2^b-1).
$$

Consequently the exact change is

```math
\sigma_{\rm shared}-\sigma_{\rm independent}
=d\,\big[C(2)-2C(1)+C(0)\big].
```

**Interpretation.** Use one common target, $r$ baseline disclosures, and two additional independent disclosures $X,Y$ drawn from the same accepted law. Require the target to be initially uncovered in both events below. A failed target acceptance is never counted as a success. For a monotone coverage rule,

$$
\Delta^2 C(r) =
\Pr[\text{both additions together cover, neither alone does}]
-\Pr[\text{each addition alone covers}].
$$

To prove this, take expectations of the coverage indicator after adding both, subtract the two indicators after adding one, and add the original indicator. A target already covered contributes zero. Otherwise, combining two necessary contributions gives $+1$, two separate sufficient contributions give $-1$, and all remaining cases give zero. This interpretation uses a common nested sampling experiment. The algebraic identity in §3 needs only a common curve.

In the plain guarded-sharing example in [Ren and Yu, §3.5, Eq. 7](https://eprint.iacr.org/2026/2502.pdf#page=12), fix route $(2,1,0,1)$. Out of $32^2=1024$ ordered pairs, 26 require both histories and one pair supplies the whole route twice. The difference is $25/1024$. With four addresses and a shared first bit, $d=1/16$, so coverage increases by $25/16384$. If a target requires just one of two equally likely values, the corresponding difference is $-1/4$ and coverage decreases by $1/64$. Identical routing changes can have opposite effects.

## 3. Fixed groups of arbitrary sizes

Partition $N$ in advance into groups of sizes $c_j$. Draw a fresh independent prefix for each group. Let $s=2^{-b}$ and $0\le b\le h$. The two PGFs are

$$
G_i(z)=(1-p+pz)^N,\qquad
G_g(z)=\prod_j \left[1-s+s(1-p/s+(p/s)z)^{c_j}\right].
$$

Both have value one and derivative $Np$ at one. Hence $G_g-G_i$ has a double zero at one. The same quotient works for every candidate curve.

$$
W(z)=\frac{G_g(z)-G_i(z)}{(1-z)^2}
=\sum_{r=0}^{N-2}w_r z^r.
$$

Multiplying back and pairing coefficients with $C$ gives

```math
\boxed{\sigma_g-\sigma_i=
\sum_{r=0}^{N-2} w_r\,[C(r+2)-2C(r+1)+C(r)].}
```

**Why the weights are nonnegative here.** Expanding $(1-z)^{-2}$ expresses each coefficient as a difference of expectations of $`(r+1-R)_+`$, with $`x_+=\max(x,0)`$. Equality of means also gives

$$
w_r=\mathbb E[(R_g-r-1)_+]-\mathbb E[(R_i-r-1)_+].
$$

For one group of size $c$, condition on all other groups contributing $u$ hits. Given whether the prefix matches, the group contributes a binomial count with parameter $\theta=p/s$ with probability $s$ and $\theta=0$ otherwise. Its mean parameter is $p$. For any function $f$ with nonnegative second differences, $B(\theta)=\mathbb E[f(u+\operatorname{Bin}(c,\theta))]$ is convex. For $c\ge2$, differentiating the binomial polynomial twice gives

$$
B''(\theta)=c(c-1)\mathbb E[\Delta^2 f(u+\operatorname{Bin}(c-2,\theta))]\ge0.
$$

For smaller groups the polynomial is affine. Jensen's inequality applied to one group at a time with $f(x)=(x-r-1)_+$ proves the claim. Equal means alone guarantee divisibility but do not guarantee nonnegative weights.

**Check on normalization.** The weights sum to the excess expected number of unordered pairs hitting the target. Pairs in separate groups have unchanged probability. Thus

$$
W(1)=\frac{G_g''(1)-G_i''(1)}2
=p^2(2^b-1)\sum_j {c_j\choose2}.
$$

A direct consequence is $|\sigma_g-\sigma_i|\le W(1)\max_r|\Delta^2C(r)|$. A local bound on the first few differences plus a tail bound can be much sharper.

## 4. Reproduction checks

Run `python3 coverage_curvature.py` with the standard library on Python 3.9 or newer. It checks 616 small routing configurations with rational arithmetic: equal groups and one remainder, the trivial cases with no shared prefix or groups of one included. It separately enumerates the guarded-sharing example and the following small model of [BPORS+FP (Ren, Zhang and Yu), §3.3 and §4.2](https://eprint.iacr.org/2026/1328.pdf#page=14).

Use $K=2,B=1,t=4,k=2,m_{\max}=5$. Each coordinate chooses a bucket and a pair of leaves. The two outer paths cost two nodes in total. A pair of siblings costs one more node, any other pair costs two. A candidate passes exactly when at least one pair consists of siblings. There are 144 raw encodings and 80 accepted encodings. With two previous accepted signatures there are $80^2\cdot144=921600$ ordered experiments.

| Quantity | Exact result |
|---|---:|
| Target covered, ignoring acceptance | $43600/921600$ |
| Target accepted and covered | $31312/921600$ |
| Product of marginal acceptance and marginal coverage | $545/20736$ |
| Published Theorem 1 upper bound at these toy parameters | $1/9$ |

Theorem 1 of the paper bounds the cover term after $q_0$ accepted signatures by $\beta^K$, with $`\beta=\mathbb E\big[\binom{\min\{kR,t\}}{k}\big/\binom tk\big]`$ and $R\sim\operatorname{Bin}(q_0,2^{-B})$. Here $q_0=2$ and $\beta=\tfrac12\cdot\tfrac16+\tfrac14=\tfrac13$.

The product of marginals underestimates the joint event. The paper uses an upper bound that discards acceptance. The script independently recomputes the joint event by inclusion–exclusion over sets of missing secrets, keeping the global acceptance rule intact. For a related treatment of joint avoidance probabilities see [Wang et al., §4.4](https://eprint.iacr.org/2026/2374.pdf#page=21).

### Draft FORS parameters

Use the [fixed-group research model](../adaptive-grouping/) with $N=2^{40}$, $h=45$, $b=9$, groups of 20 and one final group of 16. The conditional curve is

$$
C(r)=\big[1-(1-2^{-13})^r\big]^{10}.
$$

For either routing law the direct check is $\sigma=\sum_{j=0}^{10}(-1)^j{10\choose j}G((1-2^{-13})^j)$. This gives $-\log_2\sigma_i\approx130.237718224034149$ and $-\log_2\sigma_g\approx130.237718200607526$. The increase in the probability term is approximately $1.011755082730\times10^{-47}$.

| Index $r$ | $w_r$ | $\Delta^2C(r)$ | Share of the increase |
|---:|---:|---:|---:|
| 0 | 4.17900624e-12 | 7.50387965e-37 | 30.9944% |
| 1 | 1.30593945e-13 | 4.18264480e-35 | 53.9882% |
| 2 | 2.04053041e-15 | 6.83055662e-34 | 13.7760% |
| 3 | 2.12555254e-17 | 5.66255738e-33 | 1.1896% |
| 4 | 1.66058794e-19 | 3.07428245e-32 | 0.0505% |

The first three differences use $C(0)$ through $C(4)$ and explain approximately 98.7586% of the **change** for this parameter set. This percentage describes a decomposition of a difference, not the share of all coverage events with at most two visits.

The script compares the direct PGF formula with the weighted sum through $r=23$ at 128 and 190 decimal digits. For a monotone curve in $[0,1]$, $|\Delta^2 C|\le1$. The absolute tail from $r=m$ is bounded by $\sum_{r\ge m}w_r\le\mathbb E[\binom{(R_g-m)_+}{2}]\le G_g(x)/x^{m+2}$ for $x\ge3$, since $\binom j2\le x^{j-2}$ for $j\ge2$. At $m=24,x=512$ this evaluates to about $3.12\times10^{-64}$. This controls truncation. Decimal arithmetic is a numerical check, not an interval proof of rounding.

## 5. What an adaptive policy can change

For equal-mean counts with different conditional curves an exact decomposition is

$$
\sigma_g-\sigma_i
=\sum_r w_r\Delta^2 C_i(r)
+\mathbb E_g[C_g(R_g)-C_i(R_g)].
$$

Fix the baseline curve $C_i$ at every count from 0 to the largest in either support. Where the baseline policy never goes, the split between the two terms depends on that choice; their sum does not. The second term captures changes within the same visit count. As a finite control, draw two independent fair bits. Policy A adds a third independent bit when the first two agree. Policy B adds it when they differ. In both cases the PGF is $(z^2+z^3)/2$. A fresh independent uniform target bit occurs among the draws with probability $7/8$ under A and $3/4$ under B. All the difference comes from the second term.

## 6. What a cryptographic reduction still needs

A candidate must justify its conditional law from the actual signer, show what earlier disclosures make computable, and account for every accepted forgery outside that model. The relevant composition precedent is [Barbosa et al., Theorem 4](https://eprint.iacr.org/2024/910.pdf#page=28). The calculation above does not establish the hypotheses for a new scheme, quantum security, or the tightness of a reduction.

A pointwise upper bound for $C$ yields an upper bound on each expected coverage. Taking its second differences generally does **not** give upper bounds on the second differences of the true curve. For a new candidate, obtain exact local values, certified intervals, or a direct bound on the two events in §2 before comparing changes.

## 7. Further checks

These go beyond what the note needs. Each line below is printed by [check.py](check.py) and kept in [the record](selfcheck.out).

**Unequal groups.** The 616 configurations of §4 use equal groups and one remainder. Five more laws, three of them with groups of different sizes:

```text
UNEQUAL 5 grouped laws, 3 with groups of different sizes: weights nonnegative, equal to the positive-part differences, summing to p^2 (2^b - 1) sum C(c_j, 2); the identity holds in 15 cases with FORS-type curves
```

**The sign.** With nonnegative weights, the sign of the change comes from the curve where the weights sit. A single tree has a concave curve from the first visit, since its disclosures can only repeat each other, and grouping lowers its coverage. FORS with several trees is convex at low reuse, since a target needs a hit in every tree:

```text
SIGN with one tree (k = 1) the curve is concave and grouping lowers the coverage in all 15 cases
SIGN FORS a 13 k 10: second difference positive up to r = 18860 and negative from there to 120000
```

At the draft parameters the mean number of visits is $1/32$ and nearly all the weight sits at $r\le3$, far inside the convex range.

**Negative weights.** §3 notes that equal means alone do not make the weights nonnegative. Take a host that sees prefixes. When three single signatures split two to one between the two prefixes, it sends a fourth to the minority prefix; when all three agree, to either prefix with equal chance. Every address stays uniform, the mean is unchanged, and the load is spread:

```text
BALANCING HOST four addresses, three singles and a fourth on the minority prefix: weights ['-3/128', '-3/128', '0']
```

**A first-order shortcut. Numerical on this page.** At the draft parameters, for $r\le3$, $w_r$ equals $W(1)\Pr_i[R=r]$ to within 2.2 parts in $10^8$, so that

```math
\sigma_g-\sigma_i\approx W(1)\,\mathbb E_i[\Delta^2C(R)]
```

with a relative error of 3 parts in $10^9$. This page gives no proof; an exact form of the weights and a proved error bound are in [the weights folder](../../coverage-accounting/weights/). The deviation of the weights follows $2^b$ divided by the number of groups. With few groups the weights at $r\ge1$ are far from $W(1)\Pr_i[R=r]$, while the displayed formula is still met to the precision shown. On a dense small law the formula itself has the wrong sign:

```text
FIRST ORDER W(1) * E_i[second difference] 1.011755080e-47 relative error 2.95e-9
FIRST ORDER weight over W(1) * P_i(R = r), minus one, at r = 0, 1, 2, 3, 10, 40: -8.5e-11 2.6e-9 9.6e-9 2.1e-8 2.3e-7 3.5e-6
FIRST ORDER 2^b over the number of groups 9.31e-9
FIRST ORDER with few groups: the same shape with 512 groups gives weight over W(1) * P_i(R = r) at r = 1, 2, 3: 1.30 2.20 4.60; the change is still met, relative error 4.8e-9
FIRST ORDER fails on a dense small law: h 2 b 1 three groups of 2, curve a 1 k 3: change 3.459e-03, first order -4.722e-03
```

**Four terms.** The shares of the change carried by the first three and the first four terms, and the agreement of this second computation with the note's script:

```text
SHARE first three terms 0.9876, first four 0.9995
CROSS the change 1.011755083e-47 and the sum of the weights 4.311662e-12 agree with the note's script to 11 digits, with the final group of 16
```

**The crude bound.** $W(1)\max_r|\Delta^2C(r)|$ is true and far too loose to use here:

```text
BOUND W(1) * max|second difference| at most 2.42e-20 against the change 1.01e-47
```

**The guarded-sharing example at three histories.** Eq. (7) of Ren and Yu against enumeration:

```text
GUARDED C(3) 5245/32768, by enumeration and by the paper's Eq. (7) at 1, 2 and 3 histories; second difference at r = 1: 573/32768
```

**Not covered.** Policies that change the mean number of visits, for which the double zero of §3 fails. The candidates at their real parameters. A target that is not fresh.

## 8. Check it

From this folder: `python3 -B check.py --verify`. It reruns `coverage_curvature.py` and the further checks, compares the output with [the record](selfcheck.out), and compares this page with the run: each line quoted in §7, and 25 results of §2, §4 and §5 in the sentences and table rows that state them. Values the scripts take as given are not compared: the working precisions, $x=512$ and the PGF of §5. It ends with `OK. The record and the page match the run.`
