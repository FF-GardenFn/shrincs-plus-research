# Coverage at a fixed signing budget

## 1. Inputs and interpretation

**DESIGN** The [table](TABLE.md) gives the complete inputs in scheme order. Write $N=2^e$ for the number of earlier signatures, $h$ for address bits and $p=2^{-h}$ for the probability of one signature hitting the target. The random variable $R$ counts all such visits. The papers' $Q$ or $q_S$ becomes $N$ and their visit count $q_0$ or $q$ becomes $R$. The experiment uses independent accepted histories and an independent raw target at a fixed key. Its success probability after a fixed count $r$ of visits is $C(r)$. A rejected target contributes zero.

For a forest let $k_F$ count trees, $a$ be their usual height and $a'$ the final height. For subset schemes $t$ is the number of leaves, $k$ the number of openings per coordinate, $K$ the number of coordinates, $B$ the bucket bit count, $D=2^B$ the number of buckets and $m$ the node budget. A single tree has $K=D=1$. We rename the paper's FORS height $b$ to $a$, bucket exponent $b$ to $B$, chain cap $c$ to $\gamma$ and guarded layer count $r$ to $\ell$. For guarded sharing use $O$ initial owners, local height $H_0$ and $t=2^{H_0}$ slots. The coordinate depth sum in a chain or the per-layer sum in a guard is $E$. In quotations only, letters retain the paper's meanings. Spacing and powers are normalized.

### Shared workloads

**CITED** Ren and Yu, [2026/2502](https://eprint.iacr.org/2026/2502.pdf#page=23), §6, PDF pp. 23–24, say “The six standard workloads have $Q=2^{64}$” and “the three limited-use workloads have $Q=2^{24}$”. Table 4 gives “Fixed surrounding parameters and FORS tree counts and heights” and Table 5 gives “BGS-CC application parameters”. For the guarded diagnostic, p. 27 says the evaluator “computes $f(m,v)$ exactly for $m\le24$ ($m\le28$ for 256f) and grants all local coverage for larger counts with $v\ge1$”.

**CITED** Wang et al., [2026/2374](https://eprint.iacr.org/2026/2374.pdf#page=27), §5.1, PDF p. 27, give “a limit of $Q=2^{64}$ signatures per key” and “a limit of $Q=2^{24}$ signatures per key”. Tables 1 and 3 in §§5.2–5.3, pp. 28 and 30, give “reference parameters (top) and BPORS-C+BFP parameters (bottom)”. Table 1 says “The BPORS-C+BFP budgets count only child authentication nodes.” Section 5.1 says “We then multiply these bounds across blocks and average the product over $q$.”

**CITED** Ren, Zhang and Yu, [2026/1328](https://eprint.iacr.org/2026/1328.pdf#page=15), §5.1, PDF pp. 15–16, say “let $Q=2^{64}$ and let $h$ be the bottom-address height in the table”. In §5.2, pp. 17–18, “the search procedure is the same as above, except that $Q=2^{24}$”. Tables 2 and 4 on pp. 16 and 18 give the shared height and columns “FORS”, “PORS+FP” and “BPORS+FP”.

**DESIGN** Use the common height in the upper row for the whole component below it. Match these labels once across the [chain](../curves/chains-bfp/DETAILS.md#7-published-parameters-and-printed-bounds), [bucket](../curves/bpors-fp/DETAILS.md#9-published-parameters-and-signs), [single-tree](../curves/pors-fp/DETAILS.md#1-sources-and-parameters) and [guarded](../curves/guarded-sharing/DETAILS.md#5-parameter-sets) tables. The depth and support draws in distinct chain blocks are independent, and each has its own acceptance test. Conditioning on all blocks passing thus preserves their independence at fixed visit count.

### Components

**CITED** Ren, Zhang and Yu, §1.1, Table 1, PDF p. 4, specify “$`q_0\sim\mathrm{Bin}(2^{64},2^{-64})`$”, “For FORS, $(t,k)=(7168,12)$”, “For PORS+FP, $(t,k,m_{\max})=(65536,12,112)$” and “For BPORS+FP, $(K,B,t,k,m_{\max})=(4,7,132,5,87)$”. Their §3.1, PDF p. 9, describes “$`t=2^b`$ leaves”.

**DESIGN** For the component comparison we use a uniform alphabet of 7168 leaves per tree from Table 1, with the per-tree selection rule of §3.1. Name the forest and single tree component and the bucket entry intro.

**CITED** Ren and Yu, §1, Table 1, PDF p. 3, state “Here $n=16$, $Q=2^{64}$ and $h=64$”. Section 6, “Component parameters”, p. 25, specifies “$`(2^{21},7)`$ for FORS”, “$`(5\,767\,168,7,99)`$” for PORS+FP, “$`(2,10,1\,792,6,77)`$” for BPORS+FP and “$`(3,12,41,5,48,48)`$ and one block with an authentication budget of 18 nodes” for BPORS-C+BFP. On p. 27 the guarded row uses “$`K=1`$, $B=16$, $O=32$, $L=7$, $r=5$”, “$`c_j=3`$ for every $j$, and $E=12$” and “threshold 112”.

**DESIGN** Call these four comparisons GS-comp and the guarded entry component. The chain tuple gives $K,B,t,k,\gamma,E$. The guarded $B$ in the quotation is a bucket count, called $D$ here. Both component comparisons use $e=h=64$.

### Additional forests and single trees

**CITED** Abri and Katz, [2025/2069](https://eprint.iacr.org/2025/2069.pdf#page=19), §5, Tables 2 and 3, PDF pp. 19–20, compare “FORS/FORS+C” and “PORS+FP” while “assuming $q_S=2^{64}$”. In §3.1, footnote 3, p. 8, “we modify the final FORS tree in the same way (without forcing the final index to be 0)”. In §5.1, p. 21, the first set assume “$`q_S=2^{24}`$” and the second “$`q_S=2^{30}`$”. Table 8, p. 22, gives “Parameter sets for schemes in Table 7”. Table 1, §1.1, p. 4, says “Security assumes $q_S=2$”.

**DESIGN** Keep separate opening counts from Table 3 and the final forest size from the $t'$ column. Merge the standard names ending in 1 and the rls names with the shared workloads. Exclude the standalone two-query comparison, which gives no address length. Read Table 8's $\log t$ as the per-tree exponent $a$ and use $k2^a$ leaves for the single tree, following the [acceptance-rate comparison](../curves/pors-fp/tables.md#5-source-crosswalk).

**CITED** Abri and Katz, §5.1, PDF p. 22, vary “the maximum number of allowed signatures ($`q_S\in\{2^{10},2^{20},2^{30},2^{40},2^{50}\}`$)” and use “the smallest value of $`m_{\max}`$ for which signing remains below the given bound”. Appendix B, §§B.1–B.3, Tables 9–11, PDF pp. 30–32, says “In all cases, signing and verification times are in terms of hash evaluations, and signature length is in bytes”. The columns include “$`q_S`$”, “ID”, “$`h`$”, “$`\log t`$”, “$`k`$” and “$`m_{\max}`$”. In §4.3, PDF p. 17, the PORS+FP signing count is “at most $\tau^{-1}+3t-1$”, with $\tau$ the acceptance rate.

**DESIGN** Use the same size convention for the appendix as for Table 8. For a consistency check, take the printed signing cost $J$ and subtract $f=\tau^{-1}+k-1$, where $\tau$ is the acceptance probability. This is the difference between the stated cost bound and $k$ trees at $3\cdot2^a-1$ calls apiece. Compare $100f/(J-f)$ with the printed percentage increase. The threshold affects only the single tree.

**CHECKED** All 96 predicted increases lie within 0.05 percentage points of the corresponding printed values.

## 2. Routing and tails

**PROVED** Take integers $N,h\ge0$, prefix length $0\le b\le h$ and group size $c\ge1$. Split $N$ into groups of size $c$ and a final nonempty remainder if needed. For independent uniform addresses each hit has probability $p=2^{-h}$. For independent uniform group prefixes and independent uniform suffixes, let $s=2^{-b}$ and $q=p/s$. For a group of size $v$, conditioning on the prefix hit gives its probability generating polynomial $H_v$. Independence across groups gives the two total polynomials

$$
H_v(z)=1-s+s(1-q+qz)^v,\qquad
G_i(z)=(1-p+pz)^N,\qquad G_g(z)=\prod_v H_v(z).
$$

The product runs over groups with multiplicity. Both totals have mass one and mean $Np$. Write $P_i(r),P_g(r)$ for their coefficients. Put $d_r=P_g(r)-P_i(r)$. Equal mass and mean make the following quotient a polynomial, zero when there are fewer than two signatures.

$$
W(z)=\frac{G_g(z)-G_i(z)}{(1-z)^2},\qquad
w_r=\sum_{j=0}^r(r+1-j)d_j,\qquad
M=W(1)=p^2(2^b-1)\sum_v\binom v2 .
$$

The coefficient formula expands the denominator. The value at one is half the second derivative of the numerator there. It counts excess pairs since the common prefix multiplies the hit probability of a pair in the same group by $2^b$. Multiplying back gives the [second-difference identity](../../shared-certificate/second-difference/). With $\sigma_i,\sigma_g$ the expectations of the same $C(R)$ and $\delta=\sigma_g-\sigma_i$,

$$
\delta=\sum_r d_r C(r)=\sum_r w_r\Delta^2 C(r),\qquad
\Delta^2 C(r)=C(r+2)-2C(r+1)+C(r).
$$

To see nonnegativity, apply the group replacement to $\phi(x)=\max(r+1-x,0)$. Conditional on the other groups contributing $u$, the binomial average of $\phi(u+\mathrm{Bin}(v,\theta))$ is convex in $\theta$. Differentiating twice in the binomial basis gives $v(v-1)$ times the binomial average of $\Delta^2 \phi$ with $v-2$ trials. Indeed the derivative of a binomial mass is $v$ times the difference of the adjacent masses of degree $v-1$, so summation shifts the difference onto $\phi$. For $v<2$ the average is affine. Replacing $\theta=p$ by the mixture of $0,q$ of mean $p$ increases the expectation weakly. Replace every group in turn. The total increase is $w_r$. See [weights](../weights/) for the sampling interpretation.

**PROVED** The implementation uses a common positive integer scale $S$ and encloses values by pairs of integers divided by $S$. For a probability polynomial $H(z)=\sum_j \beta_j z^j$ with $\beta_0>0$ and integer $n\ge0$, write $H(z)^n=\sum_\nu u_\nu z^\nu$. Compare coefficients in $H(H^n)'=n H'H^n$ to get

```math
u_0=\beta_0^n,\qquad
u_\nu=\frac1{\nu}\sum_{j=1}^{\min(\nu,\deg H)}
((n+1)j-\nu)\frac{\beta_j}{\beta_0}\,u_{\nu-j}.
```

Start with repeated squaring for the constant. Divide and round down or up after each operation, reversing endpoint choices for negative multipliers. Intersect probabilities with $[0,1]$. Multiply in the last group by ordinary convolution. Compute the weights by two prefix sums of the difference and clip the lower endpoints at zero. These operations preserve inclusion by induction. The code uses the point mass at $N$ for $h=0$ and handles $b=h$ by the same group polynomial, including $0^0=1$.

Keep $L$ probability coefficients and $L-2$ weights. For any such nonnegative array the sum of the omitted terms is at most the known total minus the sum of retained lower endpoints. Use totals $1,1,M$ and call these upper bounds $\epsilon_i,\epsilon_g,\epsilon_w$. With full support retained the tails vanish. For $0\le C\le1$ the omitted direct difference lies in $[-\epsilon_i,\epsilon_g]$. For a nondecreasing curve, both consecutive gains lie in $[0,1]$, so $|\Delta^2C|\le1$ and the absolute weighted remainder is at most $\epsilon_w$. Adding histories preserves coverage and cannot reduce capped capacities. The guarded grant relaxes a constraint above its cutoff and still requires the same slot hit. It too is monotone.

The adaptive routine increases the scale when retained widths are too large and doubles the length up to full support otherwise. For fixed length all bounds converge as the scale increases, since every operation is continuous at its exact operands and the constant divisor is positive. The finite support then ensures termination for any positive tolerance, subject to resources. A binary search shortens a successful prefix. No estimate of a Poisson tail enters.

**CHECKED** For the 405 distinct workload and policy combinations the scale is $2^{624}$. Each tail is at most $10^{-125}$, with 31 to 1025 retained probabilities. The 126 small routing configurations enumerate all addresses, including the whole-prefix case and unequal last groups. Both visit laws and the weights agree with [routing.py](../routing.py) to absolute error below $10^{-170}$ on all 60, 60 and 58 reference coefficients, respectively.

## 3. One mixture for all counts

**PROVED** Let the raw encoding be uniform on a space of size $T$. A fixed acceptance test leaves $A>0$ encodings. Each history is an independent uniform draw from that accepted set, independent of the raw target. Each accepted target requires **at least one** and at most $kK$ items. For each fixed target, each history individually supplies a definite subset. Coverage means that their union contains every required item. A single accepted history covers precisely on equality with the accepted target. For every fixed accepted target and required item let $\lambda$ bound the chance an accepted history supplies it.

These hypotheses hold for the pruned subset and bucket schemes, taking $K=1$ for a single tree. Containment of equal-size subsets forces equality in every coordinate. For the chain scheme use one item per required chain, supplied at a sufficient depth. Containment forces the same supports and buckets. Coordinatewise depth inequalities with equal sums force equal depths. Authentication and acceptance follow the disclosure models in the [subset](../curves/pors-fp/), [bucket](../curves/bpors-fp/) and [chain](../curves/chains-bfp/) folders. Full matches alone contribute

$$
C_*(r)=\frac AT\left[1-(1-1/A)^r\right].
$$

The remaining contribution has a nonnegative mixture representation. For each $2\le j\le kK$ there is a finite nonnegative measure $\mu_j$ supported on $[\ell_j,1]$, with $\ell_j=\max(0,1-j\lambda-1/A)$, such that

```math
C(r)=C_*(r)+\sum_{j=2}^{\min(r,kK)}\binom rj\int x^{r-j}\,d\mu_j(x).
```

Give the histories independent continuous uniform priorities. Exclude rejected targets and any experiment containing a full match. Repeatedly choose the first unmet item in a fixed order. Call this item the pivot. Take the lowest priority history supplying it and remove every item that history supplies. Failure to find a supplier means failure of coverage. Otherwise the process ends with a unique set of selected positions. Each step removes at least one item. Each supplier is new, since its entire contribution was removed when selected.

Fix a proposed set of $j$ positions **before** drawing any histories. Draw just the target and those positions with their priorities. Require target acceptance, no full match in the set and success of the rule using all its positions. Call this event $\mathcal A_j$. It refers only to this restricted run. Neither the event nor these draws depend on the eventual count $r$. Ties have probability zero.

Given those draws on $\mathcal A_j$, test each outside history with its independent priority. It must avoid a full match and must never beat the chosen priority on a pivot item at any step. Passing all tests preserves the first choice and then each later choice by induction. Conversely, deleting all unselected positions from a successful run preserves its sequence. If the selected set is the proposed one, its restricted run must therefore have been that sequence and every outsider must have passed.

The outsider tests are now independent and identically distributed. Their common success probability $x$ is at least $\ell_j$ by the union bound over the $j$ pivot items and equality. Correlation of items within a history is allowed. Pruning may couple coordinates inside a history, but the test is fixed and applied separately to independent trials. It does not couple distinct histories.

For a Borel set $U\subseteq[0,1]$, put $\mu_j(U)=\Pr[\mathcal A_j, x\in U]$, including the raw target probability. The measure is the same for every choice of the $j$ labels and every $r$. Disjointness of the selected sets in the full run gives the binomial factor. Each mass $a_j=\mu_j([0,1])$ is at most $C(j)$, and $a_2=C(2)-C_*(2)$ since two nonmatching histories must both be used.

**PROVED** For a fixed $x\in[0,1]$ write $F_j(r)=\binom rj x^{r-j}$ with impossible terms zero. Pascal's identity applied twice gives

$$
\Delta^2 F_j(r)=F_{j-2}(r)-2(1-x)F_{j-1}(r)+(1-x)^2F_j(r).
$$

Take $0^0=1$. Use $\ell_j^v\le x^v\le1$ for each present power $v$. The negative term costs at most $2(1-\ell_j)\binom r{j-1}$. This controls curvature even when subtracting three unrelated coverage intervals would lose its sign. Intersect with direct differencing of the pointwise boxes. The full-match part has nonpositive curvature $-(1-1/A)^r/(TA)$. The other terms can outweigh it. Nothing in the representation requires them to do so at all counts.

### A sign test from two visits

**PROVED** A simple sufficient test needs only $C(2)$ beyond the space sizes and a single-item bound. Set $\alpha=kK\lambda+1/A$ and suppose $kK\ge2$. If

$$
(1-3r\alpha)\left(C(2)-\frac{2A-1}{AT}\right)>\frac1{AT},
$$

then every second difference from zero through $r$ is strictly positive. Indeed, $1-x\le\alpha$. When $j\le r+2$, Bernoulli's inequality gives $x^{r+2-j}\ge1-r\alpha$. Also $\binom r{j-1}\le r\binom r{j-2}$. Drop the last nonnegative term in the difference formula to obtain

$$
\Delta^2 F_j(r)\ge(1-3r\alpha)\binom r{j-2}.
$$

Under the hypothesis the factor is positive since $a_2=C(2)-(2A-1)/(AT)\ge0$. Keep just $j=2$ and subtract at most $1/(AT)$ for full matches. The same lower bound works at every earlier index. This argument uses no extrapolation of the exact curve.

**CHECKED** For BPORS-C+BFP 128-24, 192-24 and 256-24 the strict inequality holds through indices 780, 1040 and 1456 respectively. These are sufficient cutoffs. For every one of the 27 policies and settings here, the whole retained weight prefix fits, and $w_0\Delta^2 C(0)>\epsilon_w$ even at the lower endpoints. The first term alone exceeds the largest possible omitted contribution. The other retained terms are positive wherever their weights are positive.

### A second sign check over the whole support

**PROVED** We can check the sign without a cutoff or individual visit probabilities. For $j\ge2$ put

$$
D_j=\mathbb E_g\binom Rj-\mathbb E_i\binom Rj
    =\sum_r w_r\binom r{j-2}.
$$

The last equality applies §2 to the binomial function, using Pascal's identity twice. In particular $D_2=M$. For each group of size $v$, use a polynomial with constant one and coefficient $\binom vi 2^{b(i-1)}$ at positive degree $i$. A specified subset of $i$ members all hit with probability $p^i2^{b(i-1)}$. Multiply the polynomials, subtract $\binom Nj$ at degree $j$ and multiply by $p^j$ to obtain $D_j$. Truncation above the requested degrees leaves them exact.

Write $q_j=1-\ell_j$. A unit of mass of order $j$ at $x\ge\ell_j$ contributes at least

$$
D_j-(j+1)q_jD_{j+1}.
$$

Indeed, bound the first power in the curvature formula by $1-(r-j+2)q_j$ at $r\ge j-2$. Use $(r-j+2)\binom r{j-2}=(j-1)\binom r{j-1}$, charge the negative term at its largest magnitude and drop the last term.

For $D_j>0$ and $\ell_j>0$ normalize $w_r\binom r{j-2}$ by $D_j$ and put $V=r-j+2$. Its mean is $\bar v=(j-1)D_{j+1}/D_j$. The first two curvature terms under this law give

$$
D_j\left(\mathbb E[x^V]-\frac{2(1-x)}{(j-1)x}\mathbb E[Vx^V]\right).
$$

The expectation of $(V-V')(x^V-x^{V'})$ for an independent copy $V'$ is nonpositive. Thus $\mathbb E[Vx^V]\le\bar v\mathbb E[x^V]$. When the following bracket is positive, convexity of $v\mapsto x^v$ and rounding the exponent up give the alternative lower bound

$$
\ell_j^{\lceil\bar v\rceil}\left[D_j-2q_jD_{j+1}/\ell_j\right].
$$

If all prices so obtained are nonnegative, keep only the order-two price times a lower bound on $a_2$. Subtract $M/(TA)$ for full matches. A positive result certifies the sign on the entire support. The argument uses the supplier model only.

**CHECKED** The whole-support test proves strict positivity in all 1,179 comparisons using supplier masses, including the 170 whose signed pointwise sum cannot settle the sign. The second bound is used in 4 cases with the supplier bounds computed here. This separate test uses the same disclosure counts but no truncated visit series.

For the earlier pointwise calculation, keep the [assignment interval](../curves/pors-fp/DETAILS.md#4-an-assignment-enclosure) for the PORS+FP component at $r=2$ and the BPORS+FP counts through $r=4$ for intro and $r=2$ for 128s. Use only $C(0)$ and $C(1)$ as inputs for the other rows of these two schemes. Leave the chain inputs unchanged. This gives 206 unresolved signs. With the additional inputs the pointwise sum settles 36 more signs. These cover all 9 policies for BPORS+FP at 128s, 192s, 256s and 128-24.

## 4. Bounds on the mixture

### Counting histories and possible suppliers

**PROVED** For PORS+FP, $T=\binom tk$ and $A$ counts subsets within the node threshold. For BPORS+FP, $T=(D\binom tk)^K$. Multiply the accepted count with fixed labels by $D^K$ to get $A$. For chains, multiply the corresponding block counts. Each coordinate contributes a factor $`[z^E]\,(1+z+\cdots+z^\gamma)^k`$ for the legal depths in both counts, since depths add to $E$. The size constraint acts only on supports. Thus accepted bucket labels and legal depth tuples retain their uniform independent laws. For chains $\lambda=1/D$ suffices by bucket matching alone.

For the two subset schemes count subsets by size and cost using the [single-tree recursion](../curves/pors-fp/trees.py). In a left-filled binary tree, the final level expands the leftmost parents of a perfect tree. At a branch the child costs add, plus one precisely when just one child is used. Mark a particular leaf by excluding the empty choice there. For BPORS+FP combine that marked polynomial with the unrestricted sibling polynomials along its path and the remaining coordinates, enforce the global budget, and take the largest marked fraction divided by $D$. Equal child subtrees are interchangeable. This implements the same cost model as [the bucket code](../curves/bpors-fp/octopus.py).

For single trees the code bounds the largest marked count by a cheaper recursion. At unequal children take the maximum of the two cumulative counts through each cost, separately by size, then difference back to nonnegative coefficients. This dominates every marked cumulative count since convolution with a nonnegative sibling polynomial preserves cumulative inequalities. If the number of leaves is even, its left-filled tree doubles every leaf of the half-size tree. Indeed the initially expanded parents in that smaller tree give twice as many expanded parents in the same left-to-right order, which is exactly the required expansion at the new height. With $i$ occupied parents and $j$ selected children, the number of lifts and the extra cost are

$$
\binom i{j-i}2^{2i-j},\qquad 2i-j.
$$

Choose which parents double and orient the singles. For a specified child of a marked parent multiply this count by $j/(2i)$, by symmetry, for $i>0$. An empty selection has zero marked count. For any fixed active parent, symmetry among the $2i$ child positions gives the same marked-child multiplier for every parent configuration. This also preserves cumulative dominance. The packed digits fit because at each size the total is at most the number of subsets, even for the dominating marked distribution. Costs above budget can be dropped since costs never decrease along the recursion. Dividing the final marked bound by $A$ gives $\lambda$.

### Lower bounds from two histories

**PROVED** For a single tree, split the leaves at the root into sizes $t_L,t_R$. Let $n_i$ count accepted subsets with $i$ leaves on the left. Take two such histories with $0<i<k$ and different subsets on both sides. Exchanging the left parts gives two covered targets different from either history. Their combined cost is unchanged, so at least one passes. For each first history at most $\binom{t_L}i+\binom{t_R}{k-i}-1$ second histories agree on one or both sides. With $[v]_+=\max(0,v)$,

$$
a_2\ \ge\ \frac{\sum_{0<i<k} n_i[n_i-\binom{t_L}i-\binom{t_R}{k-i}+1]_+}{T A^2}.
$$

For BPORS+FP let $J_b$ count coordinates with different bucket labels in the two signatures. It has law $\mathrm{Bin}(K,1-1/D)$. Vary the choices on those coordinates and keep each complementary pair of choices, exchanging whole coordinates. Use opposite original donors on all remaining coordinates for each pair. The mixed candidates are distinct by their labels. Excluding the original pair leaves $[2^{J_b-1}-1]_+$ pairs when $J_b\ge1$ and zero otherwise. At least one passes in each by additivity. Divide the expectation by $T$. This extends the [two-coordinate argument](../curves/bpors-fp/DETAILS.md#11-signs-with-accepted-histories).

### Upper bounds by assignments

**PROVED** Every chosen history supplies the item that prompted its selection. Assign that item to it and distribute the remaining items among their suppliers. This counts every success using all $j$ positions at least once. For subsets in one coordinate with $v$ matching buckets, counting labelled copies gives $\binom{kv}k$ possibilities, even allowing repeated real leaves. For chains use the [virtual-copy count](../curves/chains-bfp/DETAILS.md#4-raw-histories-and-the-papers-bound) before capping. It counts selections of $k$ labelled copies and allowable target depths with the required sum. Average over independent historical depth tuples, divide by the raw child space and average over matching labels. Raise to $K$ at fixed history count. This counts assignments regardless of whether the target passes.

As a function of $r$, this uncapped count is a polynomial of degree at most $kK$. Each assignment uses a unique set of positions, so its coefficient of $\binom rj$ counts assignments using all of $j$ specified positions. More explicitly the one-coordinate coefficient for $i$ positions is its $`i`$th forward difference at zero before thinning, times $D^{-i}$ since all used labels must match. The chain code obtains the same coefficient by selecting the nonconstant part of the one-history copy polynomial in each used position. Multiplying across coordinates allows a position to serve several coordinates. Taking forward differences at zero again extracts the joint coefficients by Pascal's identity. They bound $a_j$ separately. The code also intersects with the capped paper ceiling at retained $j$.

### A second lower bound for the subset schemes

**PROVED** Assignment counts alone can overcount a covered target. The following bound controls this loss. Write $\tau=A/T$. Give each coordinate's $k$ target leaves a random ordering. Independently of their values, partition the labelled positions among $r$ histories, with possibly empty parts. For a fixed assignment require each history to contain its assigned marks. Conditional on the accepted target and these containment events, let $Y$ count additional incidences of target items in the histories. Here a mark is a required target leaf with its coordinate and bucket. When an item has $v\ge1$ suppliers it has $v$ possible assignments and $v\le 2^{v-1}$. Weighting every assignment by $2^{-Y}$ therefore counts any covered target at most once.

For a particular history the marks include bucket labels exactly in nonempty coordinates. Under a uniform raw history the probability of containing them is a constant $u$ depending only on the part sizes. Its factor for a part of size $s'>0$ is $\binom{k}{s'}/(D\binom{t}{s'})$ and the empty factor is one. Let $\rho$ be raw acceptance conditional on containing these marks. The probability of containment under accepted sampling is $u\rho/\tau$. For a uniform ordering, a prescribed ordered sample of marks has the same acceptance likelihood ratio as containment, since the number of compatible orderings depends only on the part sizes. The distribution of the marks taken from an accepted target has density $\rho/\tau$ against their raw distribution, since ordering is uniform. Hence the mean log of $\rho/\tau$ under the accepted law is nonnegative by convexity of $z\log z$ with $0\log0=0$. No independence between different parts of the target is needed.

For a part of size $s'$ put $n'=k-s'$. Conditional on the marks, a raw completion in the matching bucket adds at least $v$ duplicate hits with probability at most $\binom{n'}v^2/\binom{t-s'}v$, by counting matching subsets. This bound is uniform over complete targets having the given marks. Conditioning also on acceptance costs at most a factor $1/\rho$. Integrating over accepted marks cancels this denominator at cost at most $1/\tau$. For an empty part the independent bucket must additionally match with probability $1/D$. Thus an upper bound on the mean additional incidences from the part is

$$
\xi_{s'}=D^{-\mathbf 1_{s'=0}}\sum_{v=1}^{n'}\min\left(1,
 \frac{\binom{n'}v^2}{\tau\binom{t-s'}v}\right).
$$

For a single tree and an empty part use $k\lambda$ instead, by independence from the target. The displayed expectation is over the original accepted target and independently conditioned suppliers given that target. It does not reweight targets by their containment probabilities.

Apply the arithmetic-geometric mean inequality to the product of the containment probabilities times $2^{-Y}$ in this experiment. Its average is at least the product of the raw factors times $\prod 2^{-\xi_{s'}}$. Replace each exponential by the rational lower bound $2^{-\lfloor \xi_{s'}\rfloor}/(1+\xi_{s'}-\lfloor \xi_{s'}\rfloor)$, using the chord of $2^x$ on $[0,1]$. Let $f_{s'}$ denote this bound times its raw factor. Summing over assignments and including target acceptance gives

$$
C(r)\ge\tau\left(k![z^k]\left(\sum_{s'=0}^k f_{s'}\frac{z^{s'}}{s'!}\right)^r\right)^K.
$$

Indeed the multinomial coefficients distribute the ordered positions of each coordinate. The coefficients factor after bounding, even though acceptance may couple the coordinates. The program evaluates the expression by repeated binomial convolution rounded down.

### Combining constraints

**PROVED** Work upwards from $j=2$. At $r=j$, the contribution of exactly $j$ selected histories is $a_j$. Subtract the upper bounds on earlier contributions from a lower bound on $C(j)$ and conversely for an upper bound. Use exact input values where available. Elsewhere take the bounds just proved, monotonicity, the target acceptance rate and the pointwise paper ceiling. For $r>j$ the multiplier of $a_j$ is between $\binom rj\ell_j^{r-j}$ and $\binom rj$. All intersections keep the true value. When additional counts are known the implementation also intersects their boxes directly, even if an earlier count remains uncertain. This supplies both the pointwise boxes and the shared mass constraints used below.

## 5. Curve inputs

**DESIGN** [The catalogue](catalogue.py) loads each sibling module under a distinct name, temporarily binding its local imports. The table uses fresh enclosures for both workloads. The JSON identifies matching sibling references by full parameters for FORS and PORS+FP, and by setting and whole-component scope elsewhere. For BPORS+FP we also compare the published parameter tuples. The reference column can be wider than a sibling's result because the sibling can impose further constraints on later visits. We check that the intervals overlap. Rounded references enter only this comparison.

**PROVED** For [FORS](../curves/fors/), each tree of size $t$ needs at least one matching leaf, with probability $1-(1-1/t)^r$. Independence multiplies these probabilities, including a different final size. All three curve labels agree. For long equal forests, enclose the miss probability by repeated multiplication with directed rounding, then raise the complementary endpoints to the tree count.

With both tests removed, a subset target is covered exactly when no target leaf is missed. For one coordinate, inclusion-exclusion over $i$ omitted target leaves contributes the term

$$
(-1)^i\binom ki\left(1-\frac1D+\frac{\binom{t-i}k}{D\binom tk}\right)^r.
$$

Sum from zero to $k$ and take the coordinate power. For long single-tree rows, enclose the repeated powers before the signed sum. The pointwise ceiling replaces the union size at $v$ matching labels by $\min(kv,t)$ and divides its number of $k$-subsets by $\binom tk$. Average over matching labels before taking the coordinate power. For chains the [raw and ceiling functions](../curves/chains-bfp/comparisons.py) use depth requirements and cap the virtual count inside the label average. The uncapped polynomial of §4 is only for supplier masses.

**CHECKED** The [single-tree record](../curves/pors-fp/selfcheck.out) supplies 9 distinct exact two-visit fractions for 10 rows. C-1 and L-1 share a parameter tuple. For each row the fraction times $TA^2$ equals the [saved number of successful triples](../curves/pors-fp/pairs.out). For the component, $C(2)\approx 1.52247411637\times 10^{-44}$.

The [bucket record](../curves/bpors-fp/selfcheck.out) agrees with the [joint fractions](../curves/bpors-fp/summary.json) at all 10 published settings. Exact values reach two visits in 9 settings and three in 8. Only intro has a [fourth count](../curves/bpors-fp/four.out). At 192-24 the exact two-visit probability drops the target test. We use the rational enclosure for $C(2)$, which rounds outward to [8.440231e-62, 1.782883e-61].

The [standard block counts](../curves/chains-bfp/blocks.jsonl) give exact chain inputs through 18 visits, or 21 for 256f. The [limited-use fractions](../curves/chains-bfp/partial.json) go through 2. The resulting bounds are conditional on the saved inputs. The long sibling calculations are not repeated.

**PROVED** For standard chains take advantage of the longer prefix. A history misses all requested buckets with probability $\eta=(1-1/D)^K$ independently of acceptance. For either the exact curve or the capped paper ceiling, write its value at $r$ as $\sum_{j\le r}\binom rj \eta^{r-j}u_j$ by deleting all such misses. Here $u_j$ includes the probability that all remaining histories hit at least one requested bucket. Conditional on the entire label array, the ceiling still applies. Indeed historical depths are independent of accepted supports, and the virtual copies bound all target choices given those supports. Hence each exact $u_j$ lies between zero and its ceiling counterpart. The triangular matrix has unit diagonal. Invert the known prefix for both curves using [the activity inversion](../curves/bpors-fp/partial.py). For the lower endpoint keep known exact terms and enforce monotonicity. For the upper endpoint subtract known deficits from the full ceiling. This step uses domination on label events, which would not follow from an ordering of the two curves alone.

**PROVED** The [chain two-history counter](../curves/chains-bfp/DETAILS.md#5-separate-counts-for-two-and-three-histories) also applies to BPORS+FP. Set the depth cap and depth sum to zero so every support has one depth tuple. Subtract $KB$ outer nodes from the global budget. The chain support, bucket and acceptance events then coincide pointwise with the bucket scheme. To count both suppliers, at each target leaf expand the union indicator as the sum of the two individual indicators minus their product. Multiplying over target leaves selects the required marks in each history. Complete each support inside its untouched subtrees, adding one cost for each unused sibling. Multiply the coordinate counts and sum subject to all three budgets. Normalizing by the raw target space and the two accepted history spaces gives $C(2)$.

For the five-coordinate 128s row, regard the counts as a polynomial in three costs, one for the target and one per history. Subtract each coordinate's minimum cost from each index and five times that minimum from each budget. Multiply two copies of the polynomial and then a third. For each term of the cube, sum all terms of the square within the three remaining budgets using cumulative sums. This counts the five coordinates exactly once. All shifted costs are nonnegative, so terms beyond budget can be dropped. Packing the third cost as integer digits is exact when the digit base exceeds the total one-coordinate count raised to the current power. The small test also enumerates every passing triple on a five-coordinate tree with three leaves per coordinate.

**CHECKED** With zero depths this recovers the saved BPORS+FP pair fractions for intro and 128s. For 128s it gives $C(2)\approx 2.70046944616\times 10^{-43}$. With the specified depths it gives $C(2)\approx 7.34375759921\times 10^{-43}$ for BPORS-C+BFP GS-comp. The counts enter before any routing arithmetic.

**PROVED** For guarded sharing use the original [local counts and transition](../curves/guarded-sharing/DETAILS.md#2-calculating-the-curves). Given $n$ histories in a bucket, the row at owner count $m'$ is obtained by convolving the local slot-hit counts for $m'$ histories, weighted by local success, with an independent $\mathrm{Bin}(n-m',1/t)$ law for rejoining histories. Here $t$ is the local slot count. Each transition matrix is substochastic since its rows count disjoint ways to pass locally. Its product with a vector therefore has sup norm at most the input sup norm. Start with ones, multiply once per layer, and finally average over the initial owner counts. Use the internal scale $S_0=2^{400}$ for this matrix calculation. Rounding the matrix entries down on that scale loses at most $n/S_0$ per layer on a vector in $[0,1]^n$. Rounding each resulting entry costs at most another $1/S_0$. Thus adding $(n+1)/S_0$ per layer and $1/S_0$ for the last average encloses the probability. The local grant for the bound uses the same argument. Earlier layers leave current slot draws independent. An outside-owner history therefore joins the next target owner with probability $1/t$ regardless of local success. The initial distribution of owner counts at $n$ bucket hits is $\mathrm{Bin}(n,1/O)$. Zero current visits cannot supply a guard.

**DESIGN** At $D\ge16$ use bucket counts through 55 and enclose any further conditional probability by $[0,1]$. Otherwise use every retained count. Mix with the exact bucket binomial law, take the coordinate power and apply the original acceptance rate once on the exact and bound curves. These buckets are distinct from address prefixes. The [guarded code](../curves/guarded-sharing/curves.py) supplies the first seven values using a second propagation with the same local numerators.

## 6. From enclosures to the sign and the contributing counts

**PROVED** Multiply each coverage interval by the corresponding visit mass to bound both expectations. For the difference intersect three enclosures. Subtract the expectations, take the direct sum with the signed coefficients $d_r$, and take the weighted sum of curvature intervals. In each case include the tails of §2. Pointwise upper bounds on $C$ are never substituted as upper bounds on curvature.

**CHECKED** For BPORS-C+BFP 256-24 under the main policy, let each unknown $C(r)$ after visit two vary between $C(2)$ and its paper ceiling. The direct signed sum on these boxes gives [-8.9867e-82, 1.1299e-79]. It cannot settle the sign. One cannot infer a curvature ordering from a pointwise ceiling either. The triples $(0,1/4,1)$ and $(0,3/4,1)$ are ordered, but their second differences are $1/2$ and $-1/2$.

**PROVED** On rows using §3 there is another common constraint. For each $j$ let $I_j(x)$ and $\mathcal D_j(x)$ be the sums through $r=L-1$ of $F_j(r)$ times $P_i(r)$ and $d_r$ respectively. Use the endpoints $\ell_j^{r-j},1$ for each power, respecting coefficient signs. This gives bounds $I_j^-,I_j^+,\mathcal D_j^-,\mathcal D_j^+$ holding for every admissible $x$. Integrate against $\mu_j$. Each lower or upper sum is now affine in the **same** masses $a_j$ from §4. Add the full-match sum and charge the tails once for the whole curve.

For each feasible mass vector, the upper affine denominator must reach the independently known positive floor on $\sigma_i$. Minimize the lower affine numerator divided by this upper denominator over the box with that constraint. Use this candidate **only if positive**. It then proves the lower numerator positive throughout the feasible region and division in this direction is valid. Otherwise the calculation needs a positive lower endpoint for $\delta$ from a separate enclosure. The code requires a strictly positive lower bound on $\delta$ before the upper-ratio step. In that step divide the upper numerator by the larger of the lower affine denominator and the independent floor. This is valid at every feasible vector since the true numerator is positive.

To optimize, subtract the lower mass endpoints and start at that vertex. Each remaining variable supplies an interval of denominator increments at a fixed numerator increment per unit. Fill in increasing order of slope for a minimum and decreasing order for a maximum. At fixed denominator, exchanging any out-of-order increments proves optimality. A zero denominator increment can be taken at the favorable endpoint immediately. On every resulting segment the ratio is monotone or constant, since the derivative has constant sign. Check the floor crossing and the extremizing vertex. With a floored denominator for the maximum, stop below the floor if the slope becomes negative. All later slopes are then negative. The current numerator is positive since a positive numerator is attainable and this is the maximum numerator along the ordered path. Above the floor, stop when the next slope cannot improve the ratio. If all numerator increments are nonnegative the lower floor crossing also bounds the numerator. Intersect again with the individual coverage and change bounds. This is an optimization of necessary constraints. An endpoint need not correspond to a realizable curve.

### Logs and windows

**PROVED** For a positive rational argument of the logarithm, remove a power of two to leave $1\le y\le2$. With $z=(y-1)/(y+1)$, integration of the geometric series gives $\ln y=2\sum_{i\ge0} z^{2i+1}/(2i+1)$. The remaining sum after the last odd power is bounded by three times the next power because $z\le1/3$. Bound $\ln 2$ in the same way. Integer rounding outwards at scale $10^{92}$ covers the products, sums and final division by this positive interval. Thus logarithm signs and displayed bounds require no floating point hypothesis.

**DESIGN** A window $[l,u]$ is inclusive. Its guarantee is $\sum_{r\notin[l,u]}|w_r\Delta^2 C(r)|\le\delta/10$. In particular it captures at least 90% of the signed increase. Index $r$ involves visits $r,r+1,r+2$. A peak is printed only if its lower contribution exceeds every other absolute upper bound, including the entire tail. An unmarked peak may still exist.

**PROVED** First divide absolute term bounds by the positive lower endpoint of $\delta$. In the mixture calculation one can often improve them. Let $v_j=\mathcal D_j^-$, and let $Z$ cover the possible negative part of the full-match change through the cutoff, the independent tail and the sum of $|v_j|a_j$ for $v_j<0$, using upper mass endpoints. Then $\sum_{v_j>0}v_j a_j\le\delta+Z$. Again put $q_j=1-\ell_j$. From §3 the absolute contribution per unit of mass is at most

```math
E_{rj}=w_r\max\left\{\binom r{j-2}+q_j^2\binom rj,\ 2q_j\binom r{j-1}\right\}.
```

The part with positive $v_j$ of the absolute share is bounded by $(1+Z/\delta)\max_{v_j>0}(E_{rj}/v_j)$, with empty maximum zero. Charge the other terms separately by their upper masses and the full-match term by $w_r/(TA)$. Use upper weights and the lower change endpoint throughout. Take the smaller of the two share bounds at each index. A sliding sum finds a shortest window meeting the guarantee with these bounds. Since the costs are nonnegative, removing as many leftmost terms as possible at each right endpoint finds the shortest qualifying interval ending there. Charge the omitted weight tail separately. The first shares also use that all signed shares sum to one, bounding the complement by its absolute costs and possible negative contributions.

**PROVED** On the [four-leaf sibling control](../curves/pors-fp/), two of six targets pass. For either passing pair, each history matches with probability $1/2$. Thus $C(r)=(1-2^{-r})/3$ and $\Delta^2C(r)=-2^{-r}/12$. This yields a strictly negative change whenever $M>0$. The reported control uses the same finite weighted sum and tail test.

## 7. Direct counts and tests

**PROVED** For ff-4, the independent count is binomial with 1024 trials of probability $1/512$. The grouped count is $20X+4X_{\rm rem}$ with independent $X\sim\mathrm{Bin}(51,1/512)$ and $X_{\rm rem}\sim\mathrm{Bernoulli}(1/512)$. Indeed each prefix match sends its entire group to the target. Both sums use

$$
C(r)=\frac{(8192^r-8191^r)^{19}}{2^{247r}}.
$$

Put the terms on a common power-of-two denominator. Summing all independent counts and both remainder cases at each full-group count gives the two probabilities in the [overview](README.md). The checker compares them with the series enclosures and also bounds the log ratio directly.

For the sibling control the probability of no matching pair for one group of size $v$ is $1-s+s(1-q/2)^v$. Multiply over groups. Subtract the result from $(1-p/2)^N$ and divide by three to get the change. This checks the weighted calculation using a single polynomial evaluation.

**PROVED** For an exhaustive test of the mixture, group accepted histories by their masks of supplied items at a fixed target. Propagate exact counts by taking unions. Independently list the distinct selected masks in increasing priority order. A repeated mask cannot be selected twice. For an ordered list that succeeds using all positions, let $y_i$ be the number of allowed outsider masks counted with multiplicity in gap $i$ between priorities, including the two end gaps.

For independent uniform priorities on $[0,1]$ and gap lengths $g_i$, the conditional survival probability is $\sum_i g_i y_i/A$. The $j+1$ gaps have density $j!$ on the unit simplex by sorting uniform priorities. Repeated integration gives the monomial moment $j!\prod_i n_i!/(j+\sum_i n_i)!$. At each integration one uses $`\int_0^1 u^i(1-u)^j\,du=i!j!/(i+j+1)!`$ for nonnegative integers, by integration by parts. In the multinomial expansion of $x^{r-j}$ the moment cancels all multinomial and position factors. Thus the remaining outsider count is the coefficient of $z^{r-j}$ in $\prod_i(1-y_i z)^{-1}$. Count the selected masks with their multiplicities and divide the full count by $TA^r$. Ordering selected histories already averages over their possible priority orders by exchangeability.

**CHECKED** The mask test gives $C(2)=137/1344$ for three of eight leaves with a required sibling pair, 1957/57600 for two coordinates with two buckets apiece, each opening two of four leaves, with at least one sibling pair globally, and 1811/145152 for the first example with two buckets and one unit of depth on one of the three chains. The two calculations agree through counts 10, 9 and 9 respectively.

Across all 1,086 nonempty acceptance families of pairs on four leaves and triples on five leaves, the two-visit test certifies 924 positive differences at indices zero through six. The smallest second difference among those certified is 1/90. No sign failed. All 7,101 catalogue calculations including both diagnostics have positive changes. Small tests also enumerate address laws, assignments, virtual copies, guarded graphs, ratio vertices, floor crossings and contiguous windows.

## 8. Reproduction and updated counts

**DESIGN** Run `python3 -B check.py` for the [record](selfcheck.out), `python3 -B check.py --verify` for the record and page comparisons, or `python3 -B check.py --json` for all policies. The [routing module](visits.py) stores lower and upper integers divided by the law's scale. The catalogue's JSON field `Q` means $N$. Parameter keys inside `parameters` keep their sibling meanings. The external `b` and `c` are always the prefix length and group size.

The event labelled `exact` retains the target test and uses accepted histories. The label names the event even when only an interval is known. The diagnostic `raw histories` drops both tests. The guarded raw experiment is uniform on legal ranks. The `paper bound` diagnostic prices the pointwise ceiling itself. Its change need not bound the change of the event.

The JSON gives the initial curve and curvature boxes, the first signed shares, a window and a peak when certified. A null aggregate scalar means its interval did not give a single displayed value at that precision. The field `remainder_bound` covers omitted terms. The aggregate intervals also include rounding and unknown curve values. The field `reference_recomputed_interval` is the comparison used here. The fields `reference_log2_ratio` and `reference_source_status` give the sibling's latest reference and its status. For the single-tree component and bucket intro we also check the earlier reference. Where there is no match, both reference values come from the new run.

[The count reader](exact_inputs.py) matches single-tree fractions by the full parameter tuple and bucket fractions by setting and visit count. It reads the joint probability $C$ separately from the target-untested values. For each published bucket setting the fractions must agree with the exact prefix of `C_bounds` in the sibling summary before the local pair calculations run. The reader also accepts `known_fractions` or `C` arrays indexed from zero and individual counts with `r`, `numerator` and `denominator`. Rounded decimal samples never become exact inputs. A conflicting count stops the run.

The last consecutive exact count is `exact_through`. A later isolated count still constrains its own box. The curvature certificate `positive_second_through` may extend farther. Where the inputs changed, `earlier_pointwise_lower` gives the earlier signed sum's lower endpoint for comparison with `pointwise_lower`. Only the current inputs enter the reported coverage, change and bit intervals. Run the JSON calculation again after a sibling update. The page comparison reports a changed record or displayed interval.

**OPEN** Additional accepted counts, the exact magnitudes inside wide brackets and many turning points remain unknown here. See the [research program](../PROGRAM.md) for the separate questions about adaptive policies and security reductions.
