# Counting coverage under blockwise forced pruning

A signing history has already passed pruning. A fresh candidate still has to pass. This distinction determines both the denominator in the exact count and the effect of changing the authentication budget.

We first compute a coverage probability for each pruning block at one bottom key. We multiply these probabilities at a common visit count, then average over addresses. Sections 1–5 give the counts, §§6–7 compare finite examples and published settings, and §§8–11 explain curvature, routing and reproduction. [The overview](README.md) gives the main comparison.

## 1. The experiment at one key

An encoding specifies which chains to open and how far each opening lies from its public endpoint. The signer selects encodings by the cost of authenticating their chains.

**CITED** Wang, Liu, Cui, Hu and Yu call their few-time signature (FTS) with buckets, hash chains and blockwise forced pruning BPORS-C+BFP. See [*Shorter Few-Time Signatures from Hash Chains and Blockwise Forced Pruning*, §§2.4 and 3.2, PDF pp. 7 and 10–11](https://eprint.iacr.org/2026/2374.pdf#page=10), Eqs. (1), (3)–(5). Each of $K$ independent raw coordinates chooses uniformly a bucket among $B=2^b$ buckets, a support $S$ of $k$ distinct chains among $t$, and a tuple of opening depths. The bucket height is $b$. In increasing order of chain index, the depths are integers from zero to $c$ with sum $E$. Write $\mathcal L_{k,c,E}$ for the tuple set, $N=N_{k,c,E}$ for its size and $D$ for the number of choices in a fixed bucket.

```math
\mathcal L_{k,c,E}=\{e\in\{0,\ldots,c\}^k:\textstyle\sum_{\ell=1}^k e_\ell=E\},
\qquad N=|\mathcal L_{k,c,E}|,\qquad D=\binom tk N.
```

**CITED** The child Merkle tree in [§2.2, PDF pp. 5–6](https://eprint.iacr.org/2026/2374.pdf#page=5) starts complete at depth $\lceil\log_2 t\rceil-1$. Expand its leftmost leaves into pairs until it has $t$ leaves. The authentication set $\mathrm{Oct}(S)$ consists of roots of maximal unselected subtrees adjacent to the paths from $S$. Its cost is $m(S):=|\mathrm{Oct}(S)|$. Partition the coordinates into blocks $\mathcal B_i$ of sizes $s_i$ with budgets $L_i$. With $S_v$ the support of coordinate $v$ in encoding $y$, the pruning tests are

$$
\mathrm{Acc}_i(y)\iff\sum_{v\in\mathcal B_i}m(S_v)\le L_i,\qquad
\mathrm{Acc}(y)=\bigwedge_i\mathrm{Acc}_i(y).
$$

The signer takes the first passing counter candidate. The signature contains the counter, chain openings and padded authentication data including the outer paths. Only the child nodes count against each budget. Assume every block can pass.

**CITED** In [§§4.1–4.2, PDF pp. 16–17](https://eprint.iacr.org/2026/2374.pdf#page=16), Eqs. (10)–(12), the paper uses $q$ for visits to the key and $r$ for visits to a child. We write $r$ and $a$, respectively. Conditional on successful signing with fresh independent trials, the history $H$ consists of $r$ independent uniform accepted encodings. The target $Y$ is independent and uniform before pruning. Write $\mathrm{Cov}(H;y)$ for the event that the openings in $H$ supply every requirement of $y$.

A requirement $(v,\lambda,u,d)$ names a coordinate, a bucket, a chain and a depth. An opening of depth $d$ is at chain position $c-d$, with the public endpoint at $c+1$. Forward hashing supplies every shallower opening on that chain. Within the given coordinate and bucket, let $D_H(u)$ be the largest depth disclosed on chain $u$, or $-1$ if absent. The requirement is supplied exactly when $d\le D_H(u)$. Different histories can supply different requirements. The exact curve is

$$
C(r)=\Gamma_r=\Pr[\mathrm{Acc}(Y)\wedge\mathrm{Cov}(H;Y)].
$$

**PROVED** No history supplies anything at $r=0$, and every target needs an opening. Thus $C(0)=0$. With one history, all target buckets must match, and inclusion of two supports of size $k$ forces equality. Each historical depth must be at least the target depth. Since their sums agree, equality holds at every position. Exactly one of the $(BD)^K$ raw targets matches that history, and it passes. Consequently $C(1)=(BD)^{-K}$ at every feasible budget.

## 2. The exact block formula

The paper counts failures by marking requirements that no earlier signature supplies. One joint avoidance probability handles dependence within a block.

**CITED** [Section 4.4, PDF p. 21](https://eprint.iacr.org/2026/2374.pdf#page=21) states “The histories are conditioned on acceptance. The target is drawn before pruning, and its acceptance remains part of the event in (20).” For one block of size $s$ and budget $L$, restrict the experiment of §1 to this block and call its probability $\gamma_{s,L}(r)$. For a fixed target $y$, write $`U^*(y)`$ for its $`sk`$ requirements and $`F_\xi`$ for the event that every history misses requirement $`\xi`$. For $`T\subseteq U^*(y)`$ let $p_T$ be the probability that **one** accepted encoding supplies none of $T$. Equations (20)–(23) give

```math
\begin{aligned}
\gamma_{s,L}(r)&=\Pr[\mathrm{Acc}(Y)\wedge\mathrm{Cov}(H;Y)] &&(20)\\%
\Pr[\mathrm{Cov}(H;y)]&=1-\Pr\left[\bigcup_{\xi\in U^*(y)} F_\xi\right] &&(21)\\%
\Pr\left[\bigcap_{\xi\in T} F_\xi\right]&=p_T^r &&(22)\\%
\Pr[\mathrm{Cov}(H;y)]&=\sum_{T\subseteq U^*(y)}(-1)^{|T|}p_T^r. &&(23)
\end{aligned}
```

The power uses independence between histories. The empty product gives $p_T^0=1$ even if $p_T=0$. The empty set has $p_\varnothing=1$.

**CITED** The raw block space $\Omega_s$ has size $(BD)^s$. [Equation (24), §4.4, PDF p. 22](https://eprint.iacr.org/2026/2374.pdf#page=22) keeps rejected targets in the denominator. The indicator in the numerator removes them from the successes.

$$
\gamma_{s,L}(r)=\frac{1}{|\Omega_s|}\sum_{y\in\Omega_s}
 \mathbf{1}[\mathrm{Acc}(y)]\sum_{T\subseteq U^*(y)}(-1)^{|T|}p_T^r.
$$

**CITED** [Theorem 2, §4.4, PDF pp. 22–24 and 26](https://eprint.iacr.org/2026/2374.pdf#page=24) groups equal marked sets across targets. Buckets are independent of pruning, so all target bucket tuples contribute equally. Fix them to zero. Let $\mathcal M$ be the family of distinct requirement subsets of these raw targets, $B_T^{\rm acc}$ the number of these targets passing pruning and containing $T$, and $W_{s,L}$ the number of passing support tuples. Write $\tau_{s,L}$ for the block acceptance probability. Equations (26), (28), (30) and (31) yield

```math
\tau_{s,L}=\frac{W_{s,L}}{\binom{t}{k}^{s}},\qquad
p_T=\frac{\#\{\text{accepted single encodings avoiding }T\}}{W_{s,L}(BN)^s},
```

$$
\gamma_{s,L}(r)=D^{-s}\sum_{T\in\mathcal M}(-1)^{|T|} B_T^{\rm acc}p_T^r.
$$

**CITED** Each pruning test concerns a separate group of independent coordinates. Conditioning on all tests preserves independence **between** blocks. [Section 4.4, Eq. (32), PDF p. 26](https://eprint.iacr.org/2026/2374.pdf#page=26) and [§3.4, PDF p. 13](https://eprint.iacr.org/2026/2374.pdf#page=13) give the full coverage and acceptance probabilities

$$
C(r)=\prod_i\gamma_{s_i,L_i}(r),\qquad \tau=\prod_i\tau_{s_i,L_i}.
$$

All blocks see the same $r$. Equal blocks appear once in [the tables](tables.md) and with their full multiplicity in the product.

## 3. Integer evaluation of the exact sum

The cost of an encoding matters until its block budget has been tested. The implementation stores counts by cost as polynomial coefficients. It combines coordinates before cutting off the total cost.

**PROVED** [Support counts](counts.py) follow the tree split in §4.4, Eq. (25), PDF pp. 22–23. At a leaf the empty selection and the singleton each cost zero. At an internal node with selected leaves on only one side, the other root adds one authentication node. Selecting on both sides or neither adds none. Each support has a unique pair of restrictions, so convolution by size and cost with this extra charge counts every support once. Requiring a leaf forbids its omission. The same convolution across $s$ coordinates, retaining total cost through $L$, gives $W_{s,L}$.

**PROVED** In one coordinate let $T$ now denote its local marks. [counts.py](counts.py) builds a history vector $h_T$ and a signed target vector $y_T$, indexed by cost.

- For each subset $J$ of the marks, require its leaves and count depth tuples meeting or exceeding the marked depths there. The tuple count depends only on the required depths, since permuting positions preserves the tuple law. Multiply it by the support counts and sum with signs $(-1)^{|J|}$. For a history supplying any marks, this sums to zero over subsets of the supplied marks. Otherwise it contributes one. Add all choices in the other $B-1$ buckets to obtain $h_T$.
- Require every marked leaf at its specified depth in the target. For $j$ marks of total depth $f$, every containing support has $N_{k-j,c,E-f}$ completions. Multiply the resulting vector by $(-1)^j$ to obtain $y_T$. Here and below $N_{k,c,E}$ is zero for impossible sums and the empty tuple has sum zero.

**PROVED** If several marked sets give the same history vector, distributivity lets us add their signed target vectors. For an ordered selection of $s$ such groups, let $A$ be the coefficient sum through degree $L$ in the product of the history polynomials, and $V$ the corresponding signed sum for the targets. This selection contributes $V A^r$ to the integer numerator, with denominator

$$
D^s\big[W_{s,L}(BN)^s\big]^r.
$$

All coordinate lists are identical. A multiset with multiplicities $n_i$ stands for $s!/\prod_i n_i!$ ordered selections because permuting equal groups does not change either product. This gives Eq. (31), including the empty-history case.

**PROVED** [exact.py](exact.py) splits a signed vector into its positive and negative parts and carries the sign separately. It removes the minimum possible cost in every coordinate and subtracts their sum from $L$. The resulting arrays have nonnegative entries. In each family choose a power-of-two base greater than the largest coefficient sum raised to $s$. Every product coefficient and every cumulative coefficient through the cutoff fits in one digit, since each is bounded by the product of the sums. Integer multiplication therefore performs the required convolution without carries.

Replace the last factor by cumulative counts. This multiplies the polynomial by $1/(1-w)$ through the cutoff in the cost variable $w$, so one digit now gives the entire budget sum. Higher powers never affect lower digits. Ordering factors by least nonzero target degree permits stopping once even the least possible sum exceeds the budget.

## 4. Raw histories and the paper’s bound

Removing pruning from both sides gives a comparison experiment. The paper also gives a simpler upper bound that retains depth information while allowing multiple copies of a chain.

**DESIGN** For the raw-history curve, take every history and the target independently and uniformly before pruning. Ignore all acceptance tests. Keep the same rule for supplying depths.

**PROVED** In [comparisons.py](comparisons.py) leaf symmetry now permits fixing the target support as well as its bucket. A multiset of $j$ marked depths of sum $f$ with multiplicities $n_d$ accounts for

$$
\binom kj\frac{j!}{\prod_d n_d!}N_{k-j,c,E-f}
$$

choices of marked positions and complete target tuples. The factors choose the positions, order the marks and fill the remainder. For any $\ell$ specified leaves, $\binom{t-\ell}{k-\ell}$ supports contain them. The inclusion–exclusion sum of §3 counts the choices in the matching bucket supplying at least one mark. Subtract that count from $BD$, raise the avoidance count to $r$ and multiply by the displayed multiplicity with sign $(-1)^j$. Divide the sum by $N(BD)^r$. Independence gives the $`K`$th power of this one-coordinate answer.

With free target supports, choose the $j$ marked leaves among all $t$. Each assignment is a different marked set and is counted once if the remaining sum is feasible. Across $s$ coordinates this yields the ungrouped size in Theorem 2,

```math
|\mathcal M|=\left(\sum_{j=0}^k \binom tj
  \sum_{\substack{0\le f\le jc \\ 0\le E-f\le(k-j)c}} N_{j,c,f}\right)^s.
```

**CITED** [Theorem 1 and the full FTS bound, §4.3, PDF pp. 18–20](https://eprint.iacr.org/2026/2374.pdf#page=18), Eqs. (16), (18) and (19), count each occurrence of a chain as a distinct virtual copy. Let $x$ count selected copies and $z$ track their total target depth. Use $[x^k z^E]$ to extract the indicated coefficient and put

$$
G_d(z)=\sum_{\ell=0}^d z^\ell,\qquad
P(x,z)=\sum_{e\in\mathcal L_{k,c,E}}\prod_{\ell=1}^k(1+xG_{e_\ell}(z)).
$$

For $a$ previous signatures selecting the target bucket, let $\alpha_C(a)$ be the child bound. Average it over the binomial bucket count to obtain the coordinate bound $\beta_C(r)$. The cap applies before averaging.

```math
\alpha_C(a)=\min\left\{1,\frac{[x^k z^E]P(x,z)^a}{\binom tk N^{a+1}}\right\},\quad
\alpha_C(0)=0,\qquad
\beta_C(r)=\sum_{a=0}^r\binom ra B^{-a}(1-B^{-1})^{r-a}\alpha_C(a).
```

The paper’s $p_{\rm raw}$ retains accepted histories and drops only the target test. With $U$ denoting its bound curve, the paper gives

$$
\Gamma_r\le p_{\rm raw}(r)\le U(r)=\beta_C(r)^K.
$$

The virtual copies include one attaining the maximum depth of every disclosed chain and allow extra choices as well. Conditional on the historical supports, the bucket labels and depth tuples stay independent and uniform. This is why the coordinate bound applies even within a shared budget.

**PROVED** The same bound covers the raw-history curve by taking unrestricted budgets. To build $P$, [comparisons.py](comparisons.py) extends a historical depth prefix by $d$. Either omit that copy or select it with target depth in $0,\ldots,d$. Tracking both sums and the number selected counts each choice once. Retain historical sum $E$. In $P=N+(P-N)$, every term of $P-N$ contains $x$, so powers of $P-N$ above $k$ cannot contribute to $[x^k]P^a$. The binomial expansion therefore needs only the first $k$ positive powers for this coefficient.

## 5. Separate counts for two and three histories

The two-history calculation avoids listing the marked family. It reaches the larger limited-use trees. A different ordering of the three-history sum checks the standard blocks.

### Two histories

**PROVED** For one target leaf let $I_1,I_2$ indicate supply by the respective histories. Multiply $I_1+I_2-I_1I_2$ over leaves and expand. In each term the sets of target leaves $A_1,A_2$ required from the histories have union equal to the target support. Each leaf required from both contributes a minus sign, so the sign is $(-1)^{|A_1\cap A_2|}$. A nonempty required set forces a bucket match. An empty set leaves all buckets available.

Once the two sizes are fixed, the intersection has size $|A_1|+|A_2|-k$. Permuting target positions maps any such pair to any other. The depth law is invariant under this permutation. Thus the count of depth triples supplying both sets is identical for every such pair of these sizes. [pairs.py](pairs.py) takes each multiset of target depths with its permutation multiplicity and sums over the pairs of masks covering all positions. For each mask pair the two history counts multiply. Dividing the total by

$$
\binom{k}{|A_1|}\binom{|A_1|}{|A_1\cap A_2|}
$$

gives the count for one fixed pair. These factors choose the first mask and the common positions. Every position outside the first mask must belong to the second.

**PROVED** To count support choices, keep the target cost and, for each history, the multiset of sizes of its maximal untouched subtrees. Assign each selected target leaf to the first set, to the second or to both. An empty required set leaves the whole subtree untouched. Joining children concatenates the lists, collapsing two entirely untouched children into their parent. These choices uniquely specify the marked support before equal results are collected.

The tree construction fills the last level from the left. Inside each subtree the expanded leaves are again an initial segment, so leaf count determines shape. To complete a history support, distribute its remaining leaves among its untouched subtrees. An unused subtree contributes one authentication node. A used subtree contributes its internal cost. Every other branch already lies on a required path. If the whole tree was untouched it must now receive at least one leaf.

This yields counts indexed by the costs of the target and both histories, after multiplication by depth and bucket counts and summation with signs. Exchanging the two histories transposes their cost indices. The code therefore keeps one ordering of each unequal pair of subtree lists, doubles its count and averages the resulting array with its transpose. The product over coordinates, summed through $L$ in **each** index, enforces all three tests. Divide by $D^s[W_{s,L}(BN)^s]^2$.

### Three histories

**PROVED** [triples.py](triples.py) first sums over marks locally. For target cost $m$ and three history costs $m_1,m_2,m_3$, the local integer count is

$$
\sum_T y_T(m)h_T(m_1)h_T(m_2)h_T(m_3).
$$

Expand the cube of the history count in Eq. (31) before summing over coordinates. The three factors correspond to ordered histories, which gives the displayed expression. Convolve these arrays across the block and cap each of the four cost totals at $L$. Divide by $D^s[W_{s,L}(BN)^s]^3$. This check shares the one-coordinate vectors with §3 and reverses the subsequent order of summation.

## 6. Selection and depth on four leaves

A small tree isolates two effects. Pruning restricts the supports, while forward hashing lets earlier openings at different depths work together.

**DESIGN** Use one block with $B=1,t=4,k=2,c=1,E=1$. A sibling pair costs one node and any other pair costs two. One chain in each pair opens at depth one and the other at depth zero. Start with block size and budget $s=L=1$.

**CHECKED** [Direct enumeration](enumerate_small.py) counts every ordered sequence of accepted histories through $r=6$ at both single-coordinate budgets. For each sequence it tests all accepted targets together using bit masks. It divides the success count by the number of sequences times the full raw target count. Rejected targets contribute zero. The results agree with inclusion and exclusion. The last column counts labelled virtual copies separately and caps at one.

| $r$ | Exact | Raw histories | Paper bound |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 1/12 | 1/12 | 1/12 |
| 2 | 7/48 | 43/144 | 1/2 |
| 3 | 37/192 | 847/1728 | 1 |
| 4 | 175/768 | 13135/20736 | 1 |
| 5 | 781/3072 | 183031/248832 | 1 |
| 6 | 3367/12288 | 2411983/2985984 | 1 |

**PROVED** In the tight case two of the six supports are sibling pairs, so a raw target passes with probability $1/3$. For a passing target, the deeper leaf determines the other leaf. Each accepted history chooses its deeper leaf uniformly among the four leaves. With probability $1/4$ it matches the target’s deeper leaf and therefore supplies the sibling too. Hence $C(r)=(1-(3/4)^r)/3$. Its second difference is $-(3/4)^r/48$, strictly negative at every count.

**CHECKED** The next comparison varies the budget and the number of coordinates. With $s=2,L=3$ at least one support must be a sibling pair. For each restrictive budget, exact coverage is lower than raw coverage at both displayed counts. With no restriction they agree.

| $s$ | $L$ | Acceptance | $r$ | Exact | Raw histories | Paper bound | Exact / raw |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1/3 | 2 | 7/48 | 43/144 | 1/2 | 21/43 |
| 1 | 1 | 1/3 | 3 | 37/192 | 847/1728 | 1 | 333/847 |
| 1 | 2 | 1 | 2 | 43/144 | 43/144 | 1/2 | 1 |
| 1 | 2 | 1 | 3 | 847/1728 | 847/1728 | 1 | 1 |
| 2 | 2 | 1/9 | 2 | 49/2304 | 1849/20736 | 1/4 | 441/1849 |
| 2 | 2 | 1/9 | 3 | 1369/36864 | 717409/2985984 | 1 | 110889/717409 |
| 2 | 3 | 5/9 | 2 | 3253/57600 | 1849/20736 | 1/4 | 29277/46225 |
| 2 | 3 | 5/9 | 3 | 645497/4608000 | 717409/2985984 | 1 | 52285257/89676125 |
| 2 | 4 | 1 | 2 | 1849/20736 | 1849/20736 | 1/4 | 1 |
| 2 | 4 | 1 | 3 | 717409/2985984 | 717409/2985984 | 1 | 1 |

**CHECKED** The shared-budget tests run through $r=3$. A second tree with $B=2,t=5,k=2,c=2,E=2$ tests unequal leaf depths and bucket selection through the same count. A separate two-block experiment with $B=1,t=3,k=1,c=E=0$ and single-coordinate budgets one and two checks the product in Eq. (32) against direct enumeration. [The record](selfcheck.out) gives the counts for each single-block experiment.

**DESIGN** The second difference $\Delta^2 C(r)=C(r+2)-2C(r+1)+C(r)$ compares successive increments. A positive value means strict local convexity, a negative value strict local concavity. In the record, `D2` denotes this difference.

**CHECKED** With $s=1,L=2$, first require an exact depth match on each chain. Allowing forward hashing then adds no single-history matches because the depths have fixed sum. It gives two histories more ways to cover a target together. This raises the second difference at zero visits and makes it negative at one visit.

```text
DEPTH equality only    D2(0)=7/144 D2(1)=13/1728
DEPTH forward hashing  D2(0)=19/144 D2(1)=-41/1728
```

**NUMERICAL** Keeping forward hashing and tightening the budget reverses both the initial curvature and the change under the draft routing of §9. The fractions are exact. The changes use 220 and 280 decimal digits.

```text
TIGHT L=1 D2(0)=-1/48 draft change=-8.91272607784689e-14
LOOSE L=2 D2(0)=19/144 draft change=5.48198690076031e-13
```

**CHECKED** As a separate routing check, take two signatures and four addresses. Of the 16 ordered address pairs, 8 share the first bit. Enumerating both laws gives changes of $-1/768$ and $19/2304$ for budgets one and two, respectively. These are the initial second differences divided by 16, as in the [two-signature identity](../../../shared-certificate/second-difference/).

## 7. Published parameters and printed bounds

The paper uses its own address heights and signing limits. Its printed figures concern coverage averaged over visits to a key, so they cannot be read as fixed-count block or FTS probabilities.

**CITED** The BPORS-C+BFP settings are from [§5.2, Table 1, PDF p. 28](https://eprint.iacr.org/2026/2374.pdf#page=28) and [§5.3, Table 3, PDF p. 30](https://eprint.iacr.org/2026/2374.pdf#page=30). The signing limit $Q$ is from [§5.1, PDF p. 27](https://eprint.iacr.org/2026/2374.pdf#page=27). The bottom address has $h$ bits. Each final entry pairs the block sizes with their budgets in the printed order.

| Setting | $\log_2 Q$ | $h$ | $K$ | $b$ | $t$ | $k$ | $c$ | $E$ | $(s_i,L_i)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 128s | 64 | 63 | 6 | 7 | 16 | 4 | 6 | 7 | (3,13) (3,14) |
| 128f | 64 | 66 | 11 | 2 | 26 | 3 | 2 | 2 | (3,22) (4,28) (4,28) |
| 192s | 64 | 63 | 8 | 9 | 15 | 4 | 6 | 8 | (2,9) (2,9) (2,9) (2,9) |
| 192f | 64 | 66 | 14 | 4 | 16 | 3 | 4 | 4 | (4,22) (5,27) (5,27) |
| 256s | 64 | 64 | 10 | 9 | 18 | 4 | 6 | 9 | (2,11) (2,11) (2,11) (2,11) (2,12) |
| 256f | 64 | 68 | 17 | 5 | 12 | 3 | 5 | 5 | (1,5) (4,17) (4,18) (4,18) (4,18) |
| 128-24 | 24 | 22 | 2 | 15 | 152 | 7 | 16 | 32 | (2,27) |
| 192-24 | 24 | 21 | 3 | 16 | 152 | 7 | 16 | 32 | (3,47) |
| 256-24 | 24 | 21 | 5 | 17 | 50 | 6 | 14 | 25 | (5,45) |

**CITED** [Sections 3.5 and 4.5, PDF pp. 15 and 26](https://eprint.iacr.org/2026/2374.pdf#page=26) consider $Q$ successful signing operations on fresh, distinct inputs to the joint address and encoding oracle. Pruning depends only on the encoding, so the selected addresses remain independent and uniform. Equation (33) averages the product at a common count,

$$
\gamma(Q,2^h)=\sum_{r=0}^Q\binom Qr 2^{-hr}(1-2^{-h})^{Q-r}\Gamma_r.
$$

**CITED** Section 5.2, PDF p. 28, says “The column Cover exp. gives the negative base-two logarithm of the computed upper bound on (33).” Section 5.1, PDF p. 27, says “We add this tail probability to the upper bound computed from the terms with $q\le 200$.” Here $q$ is the paper’s visit count. The added tail is $\Pr[\operatorname{Bin}(Q,2^{-h})>200]$, where $\operatorname{Bin}$ denotes a binomial count.

**CHECKED** The support counts reproduce all printed acceptance probabilities after rounding. The counted values below are rounded from fractions.

**NUMERICAL** We recompute the two rightmost columns at 220 and 280 decimal digits. “Bound only” applies Eq. (19) throughout. “Exact then bound” uses the exact block values through the available count, then Eq. (19). Both add the paper’s tail. A larger exponent means a smaller probability bound. At the printed precision, the bound alone matches all three limited-use rows. The mixed calculation matches 256f and gives tighter probability bounds for the other five standard rows.

| Setting | Printed $\tau$ | Counted $\tau$ | Printed exponent | Bound only | Exact then bound |
|---|---:|---:|---:|---:|---:|
| 128s | 4.54e-5 | 4.54164332e-5 | 128.547 | 119.339954032 | 128.782803826 |
| 128f | 2.43e-3 | 2.42507168e-3 | 128.044 | 116.014138619 | 128.111304289 |
| 192s | 4.93e-6 | 4.93101857e-6 | 192.290 | 183.224827159 | 192.461805848 |
| 192f | 4.42e-3 | 4.41876891e-3 | 192.347 | 181.508758369 | 192.468841688 |
| 256s | 4.65e-6 | 4.65460191e-6 | 256.765 | 246.748277662 | 256.848290743 |
| 256f | 8.73e-4 | 8.72896786e-4 | 257.209 | 245.079150613 | 257.208691339 |
| 128-24 | 2.52e-8 | 2.52017068e-8 | 128.019 | 128.019362561 | 128.020939490 |
| 192-24 | 6.03e-9 | 6.02843540e-9 | 192.001 | 192.001228770 | 192.001228931 |
| 256-24 | 1.78e-9 | 1.78406328e-9 | 256.125 | 256.125439439 | 256.125439440 |

For the six standard rows the bound alone gives a much smaller exponent than the printed one, and the mixed calculation a slightly larger one. Both are consistent with the printed upper bounds: §5.1, PDF p. 27, says “using exact block values where available” without identifying the blocks and counts, so the printed figures lie between the two recomputations.

**PROVED** [visits.py](visits.py) sums positive binomial tail terms until the next term falls below $10^{-150}$ times the accumulated tail. The ratio of the term at $r+1$ to the one at $r$ is $(Q-r)/((r+1)(2^h-1))$. It decreases with $r$ and the code checks it is below one half at the stopping point. The remaining sum is therefore at most twice the next term. This controls truncation independently of decimal rounding.

## 8. Convexity and concavity

The routing effect depends on how successive increments change. Farther out, repeated disclosures make additional visits less useful. The scan locates signs at specific counts. The argument below explains what happens for sufficiently many visits.

**CHECKED** [The tables](tables.md) show $C(0),\ldots,C(6)$ and second differences through $r=4$ where available. The exact standard scans reach difference index 16, or 19 for 256f. The limited-use exact scans reach only index zero. All these differences are positive for the published blocks and their products. Raw-history scans reach index 57 and paper bound scans reach index 198. The latter include some sign changes.

**PROVED** Every exact and raw-history curve reported here is eventually strictly concave. For each passing target and each requirement, take the set of single histories that miss that requirement. Failure is the union, over requirements, of the events that all histories lie in the corresponding set. Merge duplicate sets for that target. Each set is smaller than the history space because a matching history supplies the target. For the raw curve all encodings pass. A nonempty miss set exists in every reported case. The published cases allow a different bucket, and the small trees allow different supports.

Take the largest avoidance probability $\rho$ over these sets and targets. It satisfies $0<\rho<1$. An intersection of distinct sets cannot have this maximum size, since equality would force the sets to coincide. The inclusion–exclusion sum for failure therefore gives a positive coefficient of $\rho^r$ even after averaging over targets. All other nonconstant terms have smaller bases. Taking the second difference of a power multiplies it by the square of one minus its base. Subtracting failure from constant acceptance gives an eventually negative second difference.

**PROVED** For the four-leaf cases [curves.py](curves.py) groups the terms by avoidance count. At the last scanned index it checks with integers that the negative term of largest nonconstant base in the second difference exceeds all positive terms combined in magnitude. Their smaller bases preserve the inequality thereafter. For the four-leaf bound curves there is one bucket and the cap makes the curve constant from saturation onward.

**PROVED** For the paper bound, the $a$ histories offer $a$ ways to take all $k$ copies from one history. For each of the $N^a$ assignments of historical depths, the chosen tuple itself works. These choices alone contribute $a/D$ before capping. Thus $\alpha_C(a)$ eventually equals one. For $B>1$, the finite sum of unsaturated terms in $1-\beta_C(r)$ is $(1-1/B)^r$ times a polynomial in $r$ with positive leading coefficient. In the expansion of $\beta_C(r)^K$ the slowest decaying nonconstant term is minus $K$ times this expression. The second difference multiplies its leading coefficient by $(1/B)^2$, preserving the negative sign. All higher powers decay faster. This proves eventual strict concavity without locating the transition.

## 9. The draft routing

The draft changes the visit distribution while keeping the mean and the conditional disclosure law fixed. This calculation uses a different address experiment from §7.

**DESIGN** Let $R$ count earlier signatures at an independent uniform target address. Under independent routing each address is uniform and independent. Under grouped routing each fixed group draws a fresh uniform prefix and its members draw independent uniform suffixes. Write $P_i(r)$ and $P_g(r)$ for the respective visit probabilities and $\sigma_i=\mathbb E_i[C(R)]$, $\sigma_g=\mathbb E_g[C(R)]$ for average coverage. The record gives the signature count, address length, prefix length, group size, final group size and mean. The shared prefix is separate from the bucket height $b$.

```text
DRAFT signatures=2^40 h=45 prefix=9 group=20 last=16 mean=1/32
```

**PROVED** The [second-difference note, §§3–4 and 6](../../../shared-certificate/second-difference/) gives the identity below and proves the [policy weights](../../weights/) $w_r$ are nonnegative. The signed share of a term is its summand divided by the change. For any paper bound row, the change and its shares belong to the bound curve itself. Pointwise domination gives no ordering of second differences.

$$
\delta=\sigma_g-\sigma_i=\sum_{r\ge0} w_r\Delta^2 C(r).
$$

**PROVED** All three curves increase weakly. Additional histories preserve coverage, and additional virtual copies followed by additional bucket trials preserve the bound. The second difference is the difference of two nonnegative increments, so $|\Delta^2 C(r)|\le C(r+2)\le U(r+2)$. This uses the level of the upper curve, without differencing it.

Let $M$ be the last visit count used. The independent sum runs through $M$ and the weighted change through $M-2$. For the probability generating functions $\Phi_i(z)=\mathbb E_i[z^R]$ and $\Phi_g(z)=\mathbb E_g[z^R]$, use $T_*=\max(\Phi_i(512),\Phi_g(512))/512^{60}$. By the note, §4, this bounds each visit tail from 60 and the weight tail from 58. The absolute remainders are at most

```math
\varepsilon_i=T_*+\sum_{r=M+1}^{59}P_i(r)U(r),\qquad
\varepsilon_\delta=T_*+\sum_{r=M-1}^{57}w_r U(r+2).
```

**NUMERICAL** [visits.py](visits.py) evaluates the draft law at 220 and 280 decimal digits. The record abbreviates probability generating function as `PGF`.

```text
TAIL first omitted visit=60 first omitted weight=58 common PGF bound about 2.39300076940716e-156
```

The standard exact FTS rows follow. The last column is the larger of the two absolute remainder bounds. The log ratio uses the base-two logarithm of one plus the retained change divided by the retained independent sum. For every complete row, including the comparison curves, each separate bound is below $10^{-6}$ times the magnitude of its retained sum. The bounds address truncation only.

| Setting | $M$ | $\sigma_i$ | $\sigma_g-\sigma_i$ | $\log_2(\sigma_g/\sigma_i)$ | Remainder at most |
|---|---:|---:|---:|---:|---:|
| 128s | 18 | 4.305581396e-46 | 5.237952761e-54 | 1.755109876e-8 | 4.38647924303020e-75 |
| 128f | 18 | 8.468299122e-45 | 8.011550892e-52 | 1.364881428e-7 | 5.56131003410863e-61 |
| 192s | 18 | 1.660354027e-65 | 2.176470851e-73 | 1.891153111e-8 | 1.24061527381820e-93 |
| 192f | 18 | 1.424459608e-64 | 1.534016468e-71 | 1.553654326e-7 | 7.11574010367663e-80 |
| 256s | 18 | 8.887989676e-85 | 2.368106042e-92 | 3.843900501e-8 | 4.25937408238410e-109 |
| 256f | 21 | 5.264112369e-80 | 6.644261251e-87 | 1.820941781e-7 | 7.19244677050386e-99 |

**CHECKED** Every published block and FTS has lower exact coverage than raw-history coverage at $r=2$ and wherever both are available at $r=3$. [The record](selfcheck.out) gives every exact-to-raw ratio. The following examples use whole signatures and round the factors from fractions.

```text
128f FTS r=2 6.91307980327348e-2 r=3 3.69655021118809e-2
192s FTS r=2 2.57090133187970e-1 r=3 1.19400030139939e-1
```

**NUMERICAL** [The tables](tables.md) give the sums and the individual signed shares at $r=0,1,2,3$. The overview combines these shares. [summary.json](summary.json) contains the complete rows with separate remainder estimates.

## 10. Limited-use intervals

Each limited-use setting has one block covering the entire signature. The calculation reaches two histories. Monotonicity and the paper’s bound curve suffice to determine the direction of the routing change numerically.

**CHECKED** The second difference at zero visits is positive in each case. The final column gives $|\mathcal M|$ before grouping or removing sets with zero target multiplicity. All entries are rounded from integers or fractions.

| Setting | $C(1)$ | $C(2)$ | $\Delta^2 C(0)$ | Requirement sets |
|---|---:|---:|---:|---:|
| 128-24 | 1.57196691e-45 | 1.60654617e-43 | 1.57510684e-43 | 6.50997e+35 |
| 192-24 | 7.79067542e-69 | 8.41073750e-66 | 8.39515615e-66 | 5.25253e+53 |
| 256-24 | 8.53292202e-88 | 4.59243457e-86 | 4.42177613e-86 | 5.72252e+61 |

**PROVED** For each $r>2$, the unknown $C(r)$ lies in $[C(2),U(r)]$. For the direct difference, use the known terms through two visits, then multiply this interval by $P_g(r)-P_i(r)$ at each count through 59. Reverse the endpoints when the multiplier is negative. Add $`[-T_*,T_*]`$ for the remaining difference because each nonnegative omitted expectation is at most $T_*$. Intersect with

$$
[w_0\Delta^2 C(0)-\varepsilon_\delta,\ w_0\Delta^2 C(0)+\varepsilon_\delta].
$$

Call the endpoints $\delta_-,\delta_+$. Let $`\widehat{\sigma}_i`$ be the retained independent sum. When $`\delta_->0`$, the log ratio increases with the change and decreases with independent coverage. Its interval is therefore

$$
\left[\log_2\left(1+\frac{\delta_-}{\widehat{\sigma}_i+\varepsilon_i}\right),
      \log_2\left(1+\frac{\delta_+}{\widehat{\sigma}_i}\right)\right].
$$

**PROVED** At index one, the second difference is at least $C(1)-C(2)$ because the next increment is nonnegative. At later indices it is at least $C(2)-U(r+1)$. In both cases it is at most $U(r+2)-C(2)$. Multiply by $w_r$ and divide by the positive change interval to bound a signed share. The known first summand uses both change endpoints. For a range straddling zero, dividing both extremes by $\delta_-$ suffices.

The combined share through index three equals one minus the sum of the later shares. By §9, the combined share differs from one by at most

$$
\frac{T_*+\sum_{r=4}^{57} w_r U(r+2)}{\delta_-}.
$$

This retains cancellation between the first four terms. Individual signed shares, and even their sum over a proper subset, can exceed one.

**NUMERICAL** At 220 and 280 digits the intersection gives the following change intervals. The initial contribution is only the $r=0$ term. Each remainder bound exceeds $10^{-6}$ of its retained magnitude. The displayed endpoints round outward. The calculation does not certify the underlying decimal arithmetic.

| Setting | $\widehat{\sigma}_i$ | $\varepsilon_i$ at most | Initial contribution | $\varepsilon_\delta$ at most | Change interval |
|---|---:|---:|---:|---:|---:|
| 128-24 | 1.2364373e-46 | 9.81253001736210e-46 | 6.5823813e-55 | 2.68104795761611e-53 | [6.37462898e-55, 2.66107473e-53] |
| 192-24 | 4.2164205e-69 | 2.24972878130766e-67 | 3.5083410e-77 | 6.32824535025254e-75 | [3.39860359e-77, 6.17207627e-75] |
| 256-24 | 4.7579057e-89 | 1.03544757633278e-88 | 1.8478630e-97 | 3.07525828201743e-96 | [1.78900293e-97, 3.15958144e-96] |

[partial.json](partial.json) gives the known fractions and the numerical ranges for missing values, differences, changes, log ratios and shares. Its upper endpoints for missing coverage pair with the common lower value $C(2)$.

**OPEN** Extending the two-history expansion in §5 to three histories would require seven nonempty choices of suppliers per leaf and four budgets. The larger counts and the exact curvature beyond the published scans remain unresolved here. The routing comparison also assumes the disclosure law at fixed count is unchanged. It does not cover primitive security, counter exhaustion or the rest of a signature reduction.

## 11. Reproducing the calculations

The routine check combines exhaustive small experiments, cross-checks of the large counts and two evaluations of the routing laws. On the four-leaf tree with $L=2$ it also hides all exact values beyond two visits and checks that the resulting intervals contain the known results. For the limited-use curves it compares the displayed ceilings with the underlying fractions. The full standard block sums can also be regenerated separately.

**DESIGN** Use Python 3.9 or later with assertions enabled. Run `python3 -B check.py` to print [the record](selfcheck.out). Run `python3 -B check.py --verify` to compare it, both JSON files, [the tables](tables.md) and all numbered lines and record excerpts on [the main page](README.md) and this page. Both decimal precisions must give the same reported results. A successful comparison ends with `OK. The record and the page match the run.`

**CHECKED** [long.py](long.py) computes unnormalised integer success counts with the target buckets fixed. The routine check recounts the terms by minimum cost and recomputes the entire single-coordinate sum. For each standard block it compares the saved counts at $r=0,1,2,3$ with the empty case, the single-match formula, the two-history count and the separate product of cost arrays. Higher counts use [the saved integers](blocks.jsonl).

```text
LONG 12 blocks, 629490938 terms, largest sum 150709683 terms
```

**DESIGN** Run `python3 -B long.py` to print the full block file in order. To rerun a single block, supply its identifier, for example `python3 -B long.py 192s.2.9`.

**NUMERICAL** The recorded block runs took about 76 minutes summed over individual elapsed times. The longest took about 20 minutes. Several ran concurrently.
