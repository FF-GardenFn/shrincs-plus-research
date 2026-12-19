# Uniform interleaving across parameter sets

How large a multiplier on $(2q+1)^2X$ suffices at every query budget? Here $q$ counts public quantum calls and $X$ measures coverage of an independent target. At the two 128-bit shapes, combining the earlier assignment and replacement bounds gives peak multipliers of about 275 and 226. Counting first matches reduces both multipliers to less than two.

The [shared random oracle game](README.md#interleaving-on-one-oracle) allows signing and search in any order. The estimates below are upper bounds in that game. The rational comparisons establish neither a matching lower bound nor security of an implementation.

## All budgets

**PROVED** Allow at most $N\ge1$ adaptive classical requests and at most $q$ public queries. After each measured message, draw a secret independent uniform key from $L$ keys with replacement, read immediately and return both key and digest. The final pair must be absent from the signing list. Each digest specifies a uniform $h$-bit address and one independent uniform leaf in each of $k\ge1$ trees of $t=2^a\ge2$ leaves. Winning requires all these leaves at that address in the union of the disclosures. For an independent target and $N$ independent disclosures, let $R$ be the number of address matches. It is binomial with parameters $N,p$, where $p=2^{-h}$. Put

$$
X=\mathbb E[(1-(1-1/t)^R)^k],\qquad V=\mathbb E[R^k]/t^k .
$$

Fix a positive integer $\tau$ and a query limit $Q\ge q$. Let $D_Q$ be the sum from [Details §4](DETAILS.md#4-a-recurrence-for-all-budgets-through-q), and $\delta=(k+1)3^k 2^{-\lfloor10\tau/7\rfloor}$ the probability bound for a bad row at a fixed target from [§3](DETAILS.md#3-bounds-on-counts-within-a-message). Then the real win probability $P$ satisfies

```math
P\le (2q+1)^2\{D_Q+[2(Q+N)+1]^2\delta\}.
```

A request may supply several trees for the first time. An ordinary step bounds how many keys at that message give the required matches. For a rarer outcome we can instead prescribe the supplying position. When several prescribed cells and the output cell change, group the query differences by the last label at fixed insertion slots. In a common stored tuple, those last labels occupy distinct basis states of the same input register immediately after that slot. The proof adds the other contributions in norm.

**CHECKED** With the [inputs below](#inputs), $P\le c_{\rm all}(2q+1)^2X$ for every nonnegative integer $q$. A multiplier of 1.85 suffices at 128s, 1.09 at 128f, 1.00012 at the four larger shapes and 1.012 at the reference forest. The tighter entries below are rounded upwards.

Through $Q$ use $(D_Q+[2(Q+N)+1]^2\delta)/X$ from (13). Above $Q$, use either the decreasing replacement factor $c_B$ defined [below](#the-earlier-two-bounds) or the decreasing cap $1/[(2q+1)^2X]$ from $P\le1$. Evaluate the indicated factor at $Q$ and take the larger of the two range bounds. Both 128-bit rows use the cap. These splits suffice without any optimality claim.

| Set | $\tau$ | $Q$ | Through $Q$ | Above $Q$ by | Above $Q$ | All $q$ |
|---|---:|---:|---:|---|---:|---:|
| reference | 220 | 76561193665298432 | 1.011299730 | replacement | 1.011673003 | 1.011673003 |
| 128s | 215 | 49806208999015789363 | 1.842698555 | cap | 1.844692674 | 1.844692674 |
| 128f | 234 | 28390692050943606784 | 1.089101510 | cap | 1.087307154 | 1.089101510 |
| 192s | 330 | 11141460353568422474092118016 | 1.000106840 | replacement | 1.000111370 | 1.000111370 |
| 192f | 335 | 99035203142830421991929937920 | 1.000039987 | replacement | 1.000057799 | 1.000057799 |
| 256s | 430 | 166153499473114484112975882535043072 | 1.000000013 | replacement | 1.000000015 | 1.000000015 |
| 256f | 430 | 332306998946228968225951765070086144 | 1.000000011 | replacement | 1.000000011 | 1.000000011 |

## What the cap contributes

**CHECKED** Let $q_0$ solve $(2q_0+1)^2X=1$ on the nonnegative real axis. We evaluated (13) at the ceiling of an upper endpoint for $q_0$. Up to that budget the recurrence alone gives multipliers below 2.232 and 1.093 at 128s and 128f, respectively. It does not establish the smaller headline factors on that range without the cap. The middle column is only the counting penalty in (11).

| Set | Counting factor in (11) | (13) through $q_0$ without the cap |
|---|---:|---:|
| 128s | 1.0068485 | 2.231281544 |
| 128f | 1.1066359 | 1.092839065 |

**PROVED** [Details §2](DETAILS.md#2-a-bound-without-counting-all-suppliers) gives the simpler bound (11) with $Q=q$. Assign each tree to its first supplier and drop the no-progress requirements. Then

```math
P\le (2q+1)^2 X\,(1+q\sqrt{2/L})^{2k}
[1-p(1-(1-1/t)^k)]^{-N}.
```

**CHECKED** At 128f the last factor is below 1.107, compared with $V/X$ rounding to 7.782843. The displayed simplification still pays a query factor for up to $k$ positions. The recurrence retains the zero steps and charges the query factor only at prescribed positions. It has no multiplier $V/X$.

**CHECKED** For a separate comparison without using $P\le1$ at any budget, keep the same $\tau$ and move the split later. Apply (13) through this new split and $c_B$ above it. Taking the larger factor now covers every $q$ without the cap.

| Set | Later split | Through it by (13) | Above it by replacement | All budgets without the cap |
|---|---:|---:|---:|---:|
| 128s | 166020696663385964544 | 6.853566523 | 7.445801229 | 7.445801229 |
| 128f | 239807672958224171008 | 2.441228149 | 2.655175617 | 2.655175617 |

## Inputs

**DESIGN** The reference uses the lower endpoint for $L$ in the [main comparison](README.md#interleaving-on-one-oracle). For the six supplied SLH-DSA shapes take $N=2^{64}$ and a uniform randomizer of $n$ bytes, so $L=2^{8n}$. Layers and bytes denote the hypertree layer count and signature length. These inputs make no claim about randomizer generation in a deployed signer.

| Set | $\log_2 N$ | $h$ | $k$ | $a$ | $\log_2 L$ | $n$ | Layers | Bytes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| reference | 40 | 45 | 10 | 13 | 128 | - | - | - |
| 128s | 64 | 63 | 14 | 12 | 128 | 16 | 7 | 7856 |
| 128f | 64 | 66 | 33 | 6 | 128 | 16 | 22 | 17088 |
| 192s | 64 | 63 | 17 | 14 | 192 | 24 | 7 | 16224 |
| 192f | 64 | 66 | 33 | 8 | 192 | 24 | 22 | 35664 |
| 256s | 64 | 64 | 22 | 14 | 256 | 32 | 8 | 29792 |
| 256f | 64 | 68 | 35 | 9 | 256 | 32 | 17 | 49856 |

**CHECKED** With $d_{\rm ht}$ the layer count, the supplied byte counts equal $n[1+k(a+1)+h+d_{\rm ht}(2n+3)]$. This checks internal consistency of the supplied tuples. A signature length alone does not determine a tuple or establish what a standard requires.

## The earlier two bounds

**PROVED** [Proofs §§3–6](PROOFS.md#3-replacing-secret-trials-on-one-table) give $P\le c(q)(2q+1)^2X$, with $c=\min(c_A,c_B)$ and

$$
c_A(q)=(1+2q/\sqrt L)^{2k}V/X,\qquad
c_B(q)=\left(1+\sqrt{\frac{2Nq}{L(2q+1)^2X}}\right)^2.
$$

**CHECKED** Set $q_l=(\sqrt{2^{-l}/X}-1)/2$ for level $2^{-l}$. The columns below give the end of the range $q_0$, the crossing $q_*$ above one query and the supremum of the **uncapped** minimum over $0\le q<q_0$. The last two columns give that minimum where the baseline is $2^{-32}$ and $2^{-16}$. Entries are rounded to nearest. Each supremum lies within $0.0000005$ of its printed value. A displayed 1.000000 can exceed one before rounding.

| Set | $-\log_2 X$ | $V/X$ | $\log_2 q_0$ | $\log_2 q_*$ | $\sup c$ | $c(q_{32})$ | $c(q_{16})$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| reference | 130.23772 | 1.000862 | 64.11886 | 53.49548 | 1.028784 | 1.001525 | 1.011546 |
| 128s | 133.74930 | 1.014293 | 65.87465 | 60.82548 | 274.999408 | 1.017476 | 2.236919 |
| 128f | 131.36486 | 7.782843 | 64.68243 | 58.74442 | 225.836617 | 7.808041 | 17.712561 |
| 192s | 193.90514 | 1.004922 | 95.95257 | 81.13803 | 1.007220 | 1.005932 | 1.000679 |
| 192f | 195.16468 | 1.693624 | 96.58234 | 69.62523 | 1.693627 | 1.013565 | 1.000845 |
| 256s | 256.00752 | 1.005923 | 127.00376 | 79.81080 | 1.005923 | 1.000000 | 1.000000 |
| 256f | 255.91404 | 1.244194 | 126.95702 | 69.14375 | 1.244194 | 1.000000 | 1.000000 |

**CHECKED** The peaks at 128s and 128f round to 274.999408 and 225.836617. The [record](parameters.out) gives outward intervals, consecutive integer brackets and the earlier grid results. The real and integer peak factors agree to the displayed places. The grid of 16 points per doubling reproduces the earlier numbers but misses the peaks.

At 128s, $\log_2(N/(LX))$ rounds to 69.749. This scale delays a small relative replacement error. Replacement nevertheless becomes the tighter bound well before $q_0$. The crossing above one lies strictly between 2043116888080868415 and 2043116888080868416. At $q=2^{61}$, $c_A$ rounds to 524.38 and $c_B$ to 245.50 while $(2q+1)^2X$ is below 0.00116190. At zero queries the replacement factor is exactly one.

## Arithmetic and scope

**CHECKED** [Details §5](DETAILS.md#5-rational-certificates) gives the interval rules. A finite generating-function expansion and a positive visit sum through 160 give overlapping enclosures for $X$, each of relative width below $2^{-320}$. The moment agrees by two exact counts. Products in the power calculation use a $2^{-768}$ grid. At the listed splits the rounded matrix has row sums at most 2. The omitted matrix tail divided by $X$ is below $2^{-150}$. A second expansion starting at the opposite end of each rounded matrix agrees within $2^{-155}$ times the upper sum, including its error allowance.

An [independent calculation](crosscheck.py) encloses the two candidate costs at each reachable choice and evaluates a nested polynomial from the terminal states. The choices are separated even before rounding the matrix. Its lower and upper endpoints give the same nine-place ceilings as the first calculation. [Details §6](DETAILS.md#6-finite-tests) describes exhaustive tests of the formulas and the query expansion.

**OPEN** No constant independent of all forest parameters follows here. Other key distributions, an adaptive selector, and a matching lower bound would need further arguments. The supplied shapes and signing budget do not by themselves give a reduction from signature forgery.

Run `python3 -B parameters.py --verify` for this page, its [derivations](DETAILS.md) and [record](parameters.out). The folder's `python3 -B check.py --verify` includes these comparisons.
