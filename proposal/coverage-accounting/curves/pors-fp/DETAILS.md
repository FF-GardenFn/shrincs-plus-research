# Counting coverage under forced pruning

## 1. Sources and parameters

**CITED** Abri and Katz, [Shorter Hash-Based Signatures Using Forced Pruning](https://eprint.iacr.org/2025/2069.pdf#page=8), §3.2, PDF pp. 8–10, describe one tree. “The public key is the root of the tree.” Algorithm 2 uses the encoding hash $H_2$ on the message digest with an increasing counter until the selected leaves need “at most $m_{\max}$ authentication nodes”. The signature includes “that counter value, the secret values” for the indices and the values of the authentication nodes. Algorithm 3 tests the two lengths and root. Footnote 4 says “we assume padding is used to ensure fixed-length signatures.”

Their §2.1, PDF p. 5, specifies “a complete, full binary tree” and “the tree is left-filled”. Write $`d_*`$ for the papers’ tree height $`h`$, reserving $`h`$ for address length. With $`t\ge2`$ leaves, $`d_*=\lceil\log_2 t\rceil`$. Expand the leftmost $`t-2^{d_*-1}`$ leaves at depth $`d_*-1`$ into sibling pairs. A perfect tree has every leaf at the same depth. In §3.3, PDF p. 11, the Octopus rule on the current active set $I$ is “If $\mathrm{sib}(i)\notin I$, add $\mathrm{sib}(i)$ to $A$.” Here $\mathrm{sib}$ returns the sibling. We call that authentication set $\mathrm{Oct}(I)$ and reserve $A$ for a count.

**CITED** Ren, Zhang and Yu, [ePrint 2026/1328](https://eprint.iacr.org/2026/1328.pdf#page=5), §2.2, PDF pp. 5–6, write “We use the left-filled full binary tree with exactly $t$ leaves.” They raise the “nodes of maximum depth” first. Their §3.1, PDF p. 9, specifies $|\mathrm{Oct}(I)|\le m_{\max}$ and says “The signature contains the counter, the $k$ selected secrets, and the authentication nodes in $\mathrm{Oct}(I)$.”

**PROVED** Both procedures leave the shallow selections at their level while raising the deep ones. Preloading the shallow selections into the first parent set as in the earlier algorithm gives exactly the same active set, even if the bottom step is empty. Thereafter both algorithms insert precisely the missing siblings and merge parents as sets.

### Which rows are counted

**CITED** The two introductory rows come from the Table 1 captions quoted in the [README](README.md#other-parameters). Abri and Katz say “Security assumes $q_S=2$”, with $q_S$ the number of signing queries. Ren, Zhang and Yu specify a “bottom-key use count” with law $\operatorname{Bin}(2^{64},2^{-64})$ and print “285,619” signing hashes. Both captions are in §1.1 on PDF p. 4 of their respective papers.

**CITED** Abri and Katz, §5, Tables 2 and 3, PDF pp. 19–20, give the columns “PORS+FP”, including a separate $k$ for this scheme in Table 3. Their §5.1, Table 8, PDF p. 22, gives “Parameter sets for schemes in Table 7”. In §5 on PDF p. 19 the total number of leaves “satisfies $T=k\cdot t$ for FORS and FORS+C and $T=t$ for PORS+FP”. Appendix B, PDF p. 30, says “Scheme IDs and associated parameters (except for $m_{\max}$) are from Fluhrer and Dang [11]”. Tables 9–11, §§B.1–B.3, PDF pp. 30–32 respectively, give “log t”, “k” and “mmax”.

**DESIGN** For Tables 8–11 we read the shared exponent $a$ as the per-tree FORS exponent and use $t=k2^a$ for PORS, following the total-leaf relation in §5 on PDF p. 19 and the shared parameters in Appendix B on PDF p. 30.

**CITED** Ren, Zhang and Yu, §5.1, PDF p. 16, say “For PORS+FP, we use parameter rows used by Abri and Katz [1].” Their “PORS+FP” columns are in Table 2 there and Table 4 in §5.2 on PDF p. 18. Abri and Katz, §4.3, PDF p. 17, bound expected signing work by “at most $\tau^{-1}+3t-1$”. Their §3.2, PDF p. 10, counts “one evaluation of $H_2$ per invocation of the inner loop”. In Ren, Zhang and Yu, §4.1, PDF p. 12, the “expected counter search” costs $\tau_{\rm glob}^{-1}$ evaluations for their bucketed scheme. Here $\tau_{\rm glob}$ is its global acceptance probability.

**CHECKED** The [crosswalk](tables.md#5-source-crosswalk) compares the printed rates and the later explicit tree sizes. The appendix rows are conditional on the same reading. The signing column of those tables covers the full scheme. For the single-tree example, geometric retries cost $1/\tau$ encoding hashes in expectation. Full recomputation adds $3t-1$ calls for secret generation, leaf hashes and internal hashes. The resulting rounded total agrees with the later Table 1.

## 2. The one-key experiment

**DESIGN** Select $1\le k\le t$ distinct leaves uniformly. Put $m=m_{\max}\ge0$. Of $T=\binom tk$ possible sets let $A>0$ have at most $m$ authentication nodes. The probability of acceptance is $\tau=A/T$. A history is the first success from independent trials. Use independent histories and a fresh raw target $J$. If $\mathcal I_r$ is the union of the first $r$ histories, define

$$
C(r)=\Pr[|\mathrm{Oct}(J)|\le m,\ J\subseteq\mathcal I_r],\qquad
U(r)=\Pr[J\subseteq\mathcal I_r].
$$

The raw curve $C_{\rm raw}$ drops both tests. Let $D(r)=C(r+2)-2C(r+1)+C(r)$. The same difference operator can be applied to a comparison curve. Use $0^0=1$ and zero for a binomial coefficient with a lower argument outside its range.

**CITED** Abri and Katz, §4.1, PDF pp. 12–13, write “$`\Pr[\mathrm{Size}(J)\land\mathrm{Covered}(J)]`$” for the two tests with the disclosed indices fixed. In Eq. (1) the conditional bound is $\binom{kq_S}k/(\tau T)$ in our notation. Ren, Zhang and Yu, §2.4, PDF pp. 7–8, state that “the probability is also over the random signing history that determines $\mathcal I_q$”. Their §4.2, PDF p. 14, says “at most $kr$ child leaves have been revealed” and gives the capped child bound used below.

**PROVED** Each passing set has history probability $\sum_{j\ge0}(1-\tau)^j/T=1/A$. Given a requested leaf, every needed sibling on its path was either supplied with the earlier opening or can be computed using that opening and the other values in its signature. All signatures use the same key. Thus inclusion supplies the authentication data. At zero visits inclusion is impossible. At one it forces equality with the accepted history, giving $C(0)=0$ and $C(1)=1/T$.

The union has at most $\min(kr,t)$ leaves, so both $U(r)$ and $C(r)$ are at most $\alpha(r)=\binom{\min(kr,t)}k/T$. This argument also applies to raw histories. For raw coverage, exclude the events that each particular target leaf remains missing. A history avoids any $j$ specified leaves in $\binom{t-j}k$ ways. Consequently

$$
C_{\rm raw}(r)=\sum_{j=0}^k(-1)^j\binom kj\left(\frac{\binom{t-j}k}{T}\right)^r.
$$

At two visits, fixing the first history gives a second expression. For intersection size $z$ there are $\binom kz\binom{t-k}{k-z}$ choices for the second and $f_z=\binom{2k-z}k$ possible targets. Sum their product and divide by $T^2$.

### Costs and shapes

**PROVED** For a set $S$, let $\nu(S)$ count its active internal nodes, the internal ancestors of its leaves. Set $\nu(\varnothing)=0$. For $S\ne\varnothing$ the active tree has $|S|-1$ branching nodes by edge counting. Each remaining internal node needs one sibling. Thus the authentication count is $\nu(S)-|S|+1$ and the internal budget for a final size-$`k`$ set is $L=m+k-1$.

Write $H(S)$ for the number of accepted sets containing $S$ and $H_0(S)$ for the number avoiding it. To count selections with $x$ marking size and $y$ marking authentication cost, give free, required and forbidden leaves polynomials $1+x,x,1$ respectively. For child polynomials $P,Q$ let subscripts $0,+$ select zero or positive size. The parent polynomial is

$$
P_0Q_0+y(P_+Q_0+P_0Q_+)+P_+Q_+.
$$

A selection splits uniquely between the children and costs an extra sibling precisely when one child is active. At the root sum the coefficients of size $k$ through cost $m$. Taking all leaves free gives $A$. In a free perfect tree one may instead count $j$ leaves over $n$ active parents. Choose $j-n$ parents to double. The remaining $2n-j$ each choose a side with one charge. Multiply the size-$`n`$ parent polynomial by $\binom n{j-n}(2y)^{2n-j}$ and sum over feasible $n$.

For every accepted target, exclude the events that particular leaves remain missing. Summing first over targets containing the excluded set gives

$$
C(r)=\frac{1}{TA^r}\sum_{|S|\le k}(-1)^{|S|}H(S)H_0(S)^r .
$$

**PROVED** A shape is an orbit under exchanges of identical child trees. Both counts are constant on each orbit. Pair child shapes in order for unlike trees, and in unordered pairs for equal trees. Multiply orbit sizes, doubling for distinct shapes at equal trees. This exhausts the independent subtree symmetries and possible exchange. The total of $H(S)$ at size $j$ with multiplicities is $A\binom kj$. For shape counts alone, join the shape polynomials of two equal children as above, add the child polynomial at $(x^2,y^2)$ and halve. This restores the diagonal, whose two identical entries need no extra sibling.

For tight budgets [trees.py](trees.py) starts at the accepted shapes, splitting sizes and costs at each branch. A first branch of height $d$ has $2^{d_*-d}$ positions under a chain of unary ancestors. A lone leaf has $d=0$. Count pairs of a target and its marked subset. At size $k$ start with the orbit size. Delete one mark in every way from each size-$`j`$ shape, then divide the incoming count by $k-j+1$, the number of extensions in the fixed target. Divide by the smaller orbit size to get $H$. For $i<j=|S|$ the sum of $H$ over $i$-subsets of $S$ is the sum of the corresponding values over one-mark deletions divided by $j-i$, since each subset survives that many deletions. Start at $i=j$ with $H(S)$. The alternating sum of these quantities gives $H_0(S)$ by inclusion and exclusion of individually forbidden marks. Omitted shapes have $H=0$.

### The intersection law

**PROVED** For two ordered accepted histories $X,Y$ put $Z=|X\cap Y|$ and let $N_z^{\cap}$ count pairs with $Z=z$. Marking a common subset in both histories gives

$$
I_j=\sum_{|S|=j} H(S)^2=A^2\mathbb E\binom Zj,\qquad
\sum_j I_j x^j=\sum_z N_z^{\cap}(1+x)^z.
$$

Substitute $x-1$ for $x$ to recover the frequencies. Then $TU(2)=\mathbb E f_Z$. Extracting degree $k$ from $(1+x)^{2k}(1-x/(1+x))^Z$ gives the equivalent sum $TA^2 U(2)=\sum_j(-1)^j\binom{2k-j}{k-j}I_j$. The extremes are $I_0=A^2$ and $I_k=A$. On a perfect tree every leaf has probability $\rho=k/t$ by symmetry, so $I_1=A^2k^2/t$.

A nonempty marked set on a perfect tree occupies $u$ parents and $a$ children in one step. The number of placements is

$$
F(u,a)=\binom u{a-u}2^{2u-a}\quad(u\le a\le2u)
$$

and zero otherwise. At every step choose the doubled parents and orient the remaining singles. With $n$ active history parents, a fixed marked placement leaves $2u-a$ optional siblings. Each of the $n-u$ extra parents needs one or both children. The number of extensions to $n_1$ active children is

```math
K(n,u,a,n_1)=[x^{n_1-a}]\,(2x+x^2)^{n-u}(1+x)^{2u-a}.
```

For fixed marked counts at every depth, summing the products of $K$ over history counts within budget gives $H(S)$ for each placement. Square that sum before multiplying by the product of $F$ to count the common marks just once. With $\ell$ levels left and $j$ final marks, the number at $q$ levels above the leaves lies between $\max(u,\lceil j/2^q\rceil)$ and $\min(j,u2^{\ell-q})$. Sum for $1\le q\le\ell$. Prune an impossible minimum. If even the maximum plus $(k-j)(d_*-1)$ fits the remaining budget, every completion works since the root is shared. The number of suffix placements then is $\sum_{v=0}^u(-1)^v\binom uv\binom{(u-v)2^\ell}j$ by excluding empty subtrees.

## 3. The exact pair

### Marking a leaf twice

**PROVED** Choose accepted histories $X,Y$ in order. Mark $S_X\subseteq X$ and $S_Y\subseteq Y$ so that $J=S_X\cup S_Y$ has size $k$ and passes. Let $Q_j$ count these choices with $j=|S_X\cap S_Y|$. Let $n_e$ count successful triples with $e=|X\cap Y\cap J|$. Then

$$
Q(z)=\sum_j Q_jz^j=\sum_e n_e(2+z)^e,\qquad
C(2)=\frac{Q(-1)}{TA^2},\qquad
n_e=\sum_{j\ge e}\binom je(-2)^{j-e}Q_j .
$$

A target leaf present on just one side must be marked there. Each leaf present on both sides can be marked on either side alone or on both with weight $z$. Multiply independently and substitute $z=-1$ to get unit weight. Substitution of $z=x-2$ gives the histogram. For $X=Y$ the sole successful target is $X$, with polynomial $(2+z)^k$. In particular $Q_k=A$. An empty marked side forces the other marks to equal their history, giving two distinct contributions of $A^2$ each to $Q_0$.

At intersection size $z$ the target must choose its remaining $k-e$ leaves among $2k-2z$ exclusive ones. Hence

$$
n_e\le\sum_z N_z^{\cap}\binom ze\binom{2k-2z}{k-e},\qquad
n_{k-1}=2N_{k-1}^{\cap}.
$$

For equality in the second formula, $k-1$ common target leaves force $Z=k-1$, since $Z=k$ leaves no exclusive choice. Both possible targets are histories and pass.

### Descending a perfect tree

**PROVED** After handling the empty sides separately, keep counts $(n,n',u,v,w)$ of active prefixes of $X,Y,S_X,S_Y,J$ at depth $d$. Start at the root with five ones and three zero sums. Before descending add $(n,n',w)$ to their respective sums. These sums charge precisely the internal nodes of the two histories and the target.

There are $u+v-w$ common marked parents. To count marked placements at the next level use the following table for each such parent. Each row counts ordered pairs of nonempty subsets of its two children.

| Marked child counts | Common children | Ways |
|---|---:|---:|
| $(1,1)$ | 0 | 2 |
| $(1,1)$ | 1 | 2 |
| $(1,2)$ | 1 | 2 |
| $(2,1)$ | 1 | 2 |
| $(2,2)$ | 2 | 1 |

A private parent has two ways to send one child and one way to send both. Multiply these tables, adding counts, to obtain the number of placements with $a,a'$ marked children and overlap $o$. Their union has size $a+a'-o$. Summing over $o$ gives $F(u,a)F(v,a')$. For each placement, multiply by $K(n,u,a,n_1)K(n',v,a',n'_1)$ from §2. Extra children may coincide with marks or extras on the other side. No future condition tests those coincidences. The transition multiplicity therefore depends only on the stored counts. Each final marked pair specifies its entire path of placements by ancestry. Induction counts it once.

Discard $n,n',w$ above $k$. Extra counts $n-u,n'-v$ cannot decrease, since an unmarked active parent needs an unmarked active child. Their final sum is $k-j$, so discard sums above $k$. At the leaves require $n=n'=w=k$ and all three sums at most $L$. Read $j=u+v-k$. It is the weighted total, after combining different assignments, that counts each successful triple once.

### Keeping the cost arrays small

**PROVED** For any one of the three budgeted counts $n$ put $\ell=d_*-d$. Require $n\le k\le n2^\ell$. Past sums exclude the current level and future sums include it. Capacity and the fact that the counts can at most double give the bounds

$$
P_-=\sum_{j=1}^d\lceil n/2^j\rceil,\quad P_+=\sum_{j=0}^{d-1}\min(n,2^j),\quad
F_-=\sum_{j=1}^\ell\max(n,\lceil k/2^j\rceil),\quad
F_+=\sum_{j=0}^{\ell-1}\min(k,n2^j).
$$

Set $y=\min(P_+,L-F_-)$ and discard the state if $y<P_-$. Keep cumulative counts at thresholds from $x=\min(y,\max(P_-,L-F_+))$ through $y$. Costs at most $L-F_+$ admit every continuation. Costs above $y$ cannot contribute.

A next threshold queries the old cumulative at that threshold minus $n$. If $x=P_-$, lower queries are empty. Otherwise the next past maximum is at least $P_++n$ and the next future maximum plus $n$ is at most $F_+$. Even if its upper cutoff binds, the next future minimum plus $n$ is at most $F_+$ for a feasible step. Thus the lowest next query includes the whole combined bin. At the other end the next future minimum plus $n$ is at least $F_-$. A query above $y$ can only require the constant past-maximum value. At the leaves each axis has one entry.

[pairs.py](pairs.py) packs the rectangular array of three cumulatives in one integer. For each marked-count triple it applies the two history transitions separately, then the union transition. Exchanging histories transposes the first two axes. Compute one representative of each exchange pair, restore both orientations as sources and double distinct final orientations.

At depth $d$ a digit is bounded by $(\sum_{j=0}^k\binom{2^d}j2^j)^2$, counting active sets with optional marks and unique ancestors. During a transition use the next depth's bound. For each source placement fix one permitted placement of specified marked children before their multiplicity is applied. Extend any untouched side by a deterministic choice of children. This injects the intermediate choices into next-level marked pairs since ancestry recovers the source. Choosing a whole number of bytes with capacity strictly greater than the bound prevents carries.

## 4. An assignment enclosure

**PROVED** An earlier way to enclose the answer counts only disjoint assignments, with mean $W=Q_0/A^2$. Each successful target has a unique assignment giving every available leaf to $X$ first. Each excess assignment has an intersection of $S_Y$ with $X\setminus S_X$. For $|S_X|=i$ and $|S_Y|=k-i$, choose marks uniformly within their histories before imposing disjointness or the target test. By transitivity and independence the mean intersection size is $(k-i)^2/t$. Counting all intersections bounds the excess. Hence

$$
W-\frac{1}{t}\sum_{i=0}^k\binom ki^2(k-i)^2\le TC(2)\le W.
$$

The two empty sides together give 2 in $W$. For each nonempty side fix its marked prefix counts through a cut. The history transition in §2 per fixed marked placement is $K$ and the transition counting placements is $FK$. Working up from the leaves, tabulate remaining history and marked costs by both counts at the cut. Join with the prefix data there, retaining only histories within budget. The result gives the number of continuations by total marked cost per fixed prefix placement. At fixed full count sequences every marked placement has the same number of extensions, because each factor $K$ is independent of the orientation. This uniformity survives conditioning on history acceptance.

**PROVED** Multiply the common-parent table through the cut. Write $o_d$ for the marked overlap at depth $d$. Disjointness requires $`o_{d_*}=0`$. The internal budget requires $`\sum_{d<d_*}o_d\ge\nu(S_X)+\nu(S_Y)-L`$, since each common node saves one unit. Subtract savings above the cut and clip the remaining requirement at zero.

With $\ell$ levels left, current counts $u,v$, overlap $o$ and requirement $s$, try every next count $u\le a\le2u$ with $a\le i\le2^{\ell-1}a$, and likewise for the second side with $k-i$. For each pair average the continuation bounds over the child overlap law of §3 with requirement $\max(0,s-o)$. Use the minimum lower and maximum upper averages. At the leaves both the overlap and the requirement must vanish. Lost overlap cannot return and $s>o+(\ell-1)\min(i,k-i)$ is impossible. For any fixed full sequences the true counts occur among the choices and the conditional placement law is the one averaged. Backward induction therefore encloses every mixture of sequences. Ignoring further restrictions only enlarges the interval.

**DESIGN** The calculation uses cut depth 6 and divisions rounded outward in multiples of $10^{-18}$. Each split before testing must have mass $A^2\binom ki^2$. The result is clipped by $C(1)$ and $\alpha(2)$. This check shares the one-history transitions and the geometry of common parents with §3. It bounds future overlap and subtracts possible overcount instead of evaluating the polynomial at the leaves.

### Propagating just a pair interval

**PROVED** Put $P_{\rm match}(r)=\tau[1-(1-1/A)^r]$, the chance of equality with some history, and $P_{\rm pair}=C(2)-P_{\rm match}(2)$. For $r\ge2$ let $n_r=\binom r2$. Each pair-only success can meet an outside match with conditional probability at most $(r-2)/A$. A second pair sharing a history needs the new history to cover some particular missing leaf, of probability $\rho$. For a disjoint pair either new history must supply a particular leaf, costing at most $2\rho$. There are $3\binom r3$ choices of overlapping pairs and $3\binom r4$ of disjoint ones. Subtracting these intersections and keeping the match bound alone as an alternative gives

$$
C(r)\ge P_{\rm match}(r)+\max\left(0,n_r(1-(r-2)/A)-3\rho\binom r3-6\rho\binom r4\right)P_{\rm pair}.
$$

There are $\binom{kr}k$ choices of labelled slots, of which $r$ use one history and $n_r(\binom{2k}k-2)$ use exactly two. Each remaining choice gives at most one target. Thus

$$
C(r)\le P_{\rm match}(r)+n_rP_{\rm pair}+\frac{\binom{kr}k-r-n_r(\binom{2k}k-2)}T.
$$

Use corresponding pair endpoints, a nonnegative lower endpoint for $P_{\rm pair}$, earlier lower bounds by monotonicity, and the upper caps $\tau,\alpha(r)$. These are the initial visit bounds in the [routing comparison](tables.md#2-reference-routing).

## 5. Bounds on left-filled trees

The bounds here require $t\ge2k$ and $k\ge2$. They use one accepted history at a time and require no leaf transitivity.

### Mean costs from individual nodes

**PROVED** For a node $v$ let $a_{v,j}$ count accepted histories with $j$ leaves below it. Compute the free polynomial of §2 inside each subtree. Also compute a polynomial for choices outside it, conditional on the subtree being active. Start at one at the root. Going to a child multiply by $y$ plus the positive-size part of the sibling polynomial. The empty sibling needs one authentication node and an active sibling pays its own cost. For $j>0$ join the inside part of size $j$ with the outside part of size $k-j$ through cost $m$. Subtract their total from $A$ for the empty count. Identical child trees have identical data at this step, so their multiplicities add.

There are $e_i=A\binom ki$ history and mark choices with $i$ marks, including $b_{v,i}=\sum_j a_{v,j}\binom{k-j}i$ avoiding $v$. Write $P_*=\binom{2k}k$. By summing indicators and using independent histories, the mean internal cost of $i$ marks, the mean internal cost of a uniform choice of $k$ out of the $2k$ labelled slots, and the mean intersection are respectively

$$
\mu_i=\sum_{v\text{ internal}}(1-b_{v,i}/e_i),\quad
\mu=\sum_{v\text{ internal}}\left(1-\frac{\sum_i b_{v,i}b_{v,k-i}}{A^2 P_*}\right),\quad
\lambda=\sum_{v\text{ leaf}}(a_{v,1}/A)^2 .
$$

A slot choice may select the same leaf twice. Its internal cost counts that leaf's path once.

### Lower bound by splitting accepted targets

**PROVED** Fix $i+j=k$. Split a uniform accepted target uniformly into $S,V$ of sizes $i,j$. Each of the $e_i$ splits has equal weight and $S$ has marginal probability $H(S)/e_i$. Put $H_*(S,V)=\sum_{X\supseteq S}2^{-|X\cap V|}$ over accepted histories. Then

```math
TA^2 C(2)=\sum_{i=0}^k e_i\,\mathbb E[H_*(S,V)H_*(V,S)].
```

Across all splits, a covered target with $e$ common leaves has $2^e$ disjoint assignments, each of weight $2^{-e}$. An uncovered target contributes nothing.

Let $d_i$ be the maximum raw internal cost of an $i$-set, with $d_0=0$. For positive weights $f$ on $i$-sets, concavity of the logarithm applied to $f(S)/H(S)$ gives

$$
\mathbb E\log H(S)\ge\log e_i+\mathbb E\log f(S)-\log\sum_{|U|=i} f(U).
$$

Indeed the expectation of that quotient sums over the support only. Use $f(S)=z^{d_i-\nu(S)}$ with $z\ge1$. The free polynomial gives the sum and the geometric-mean exponent is $d_i-\mu_i$. For its fractional part $x$, use $z^x\ge1+x(1-1/z)$ by the exponential tangent and $\log z\ge1-1/z$. Denote the resulting lower bound on the geometric mean of $H(S)$ by $G_i$, taking at least one because every supported set has a completion.

Given $S,V$, choose $X$ uniformly among the accepted completions of $S$ and put $B=|X\cap V|$. Then $\log_2 H_*(S,V)\ge\log_2 H(S)-\mathbb E[B\mid S,V]$ by Jensen. For each positive integer $a$ sum over all raw completions to get

$$
\mathbb E[2^{aB}\mid S,V]\le K_{i,a}/H(S),\qquad
K_{i,a}=\sum_{b=0}^j\binom jb\binom{t-k}{j-b}2^{ab}.
$$

Take logs after conditional Jensen and average to obtain $\mathbb E B\le \log_2(K_{i,a}/G_i)/a$. Also $B\le j$. Thus the geometric mean of $H_*(S,V)$ is at least $g_i=G_i\max(2^{-j},\max_a(G_i/K_{i,a})^{1/a})$ over the tested values. The geometric mean of the product factors without an independence assumption. Comparing with its arithmetic mean and also counting matches with either history gives

$$
TC(2)\ge\max\left(2-1/A,\ \frac{1}{A}\sum_i\binom ki g_i g_{k-i}\right).
$$

**DESIGN** [bounds.py](bounds.py) tries a finite list of rational $z$ including one and $1\le a\le32$. It rounds $G_i$ down in steps of $2^{-40}$ and the roots down in steps of $2^{-28}$ by integer comparisons.

### From slot failures to distinct rejected targets

**PROVED** For fixed $X$, allowing even raw choices of $Y$ shows $\Pr[Z=z]\le p_z^{\cap}=\binom kz\binom{t-k}{k-z}/A$. The sequence $f_z$ of §2 is convex by Pascal's identity. Every adjacent secant extended to the integers is a minorant. Evaluate at $\lambda$ and maximize for a lower bound on $TU(2)$. For an upper bound let $l_a$ be the line through indices 0 and $a$. It dominates on that segment. Minimize $l_a(\lambda)+\sum_{z>a}p_z^{\cap}(f_z-l_a(z))$ over $1\le a\le k$. The empty excess sum at $a=k$ is rational zero.

Suppose $d_k>L$. By extension even a union with fewer distinct leaves has cost at most $d_k$. Its excess over $L$ is positive only for failures. The expected number of failed choices is at least $`P_*(\mu-L)/(d_k-L)`$. Subtract this from $`P_*`$ to bound $TC(2)$ from above, since every successful target has a valid slot choice.

At most $I_*=\lambda\binom{2k-2}{k-2}$ choices in expectation use both slots of a leaf, by counting repeated pairs. Suppose invalid choices have cost at most $d'$. Then the expected number of **valid** failed choices is at least

```math
F_{\rm valid}=\frac{P_*(\mu-L)-I_*\max(0,d'-L)}{d_k-L}.
```

Indeed each invalid choice contributes at most the subtracted excess per choice, and each valid failure contributes at most $d_k-L$. The basic calculation takes $d'=d_k$. The stronger one takes $d'=d_{k-1}$, since a repeated leaf leaves at most $k-1$ distinct leaves.

A distinct rejected target using $e$ common leaves occurs in $2^e$ valid choices. Charge at most $2^a$ choices to each and allow all possible excess using the count from §3. Thus

$$
T(U(2)-C(2))\ge 2^{-a}\left(F_{\rm valid}-
\sum_{z>a}p_z^{\cap}\sum_{e>a}\binom ze\binom{2k-2z}{k-e}(2^e-2^a)\right).
$$

Maximize over $0\le a\le k$ and zero. Use zero if $d_k\le L$. Subtract the result from an upper bound for $TU(2)$ to bound $TC(2)$. Dividing the same rejection bound by the upper bound for $TU(2)$ gives a lower bound on the rejected fraction. Other ratios use opposite endpoints of positive intervals.

### The last comparison

**PROVED** On any of these trees the quadratic upper bound

```math
TU(2)\le P_*-\binom{2k-1}{k-1}\lambda+
\binom{2k-2}{k-2}\,\mathbb E\binom Z2
```

follows by excluding marked positions. For $Z=z$ strike one slot for each repeated leaf. Exactly $f_z$ choices avoid all struck slots. Subtract the count meeting each struck slot and add back the counts meeting each pair. This is an upper bound since a choice meeting $j\ge1$ struck slots contributes $1-j+\binom j2\ge0$. Average over $Z$.

To compute the last moment, force two distinct leaves in the recursion of §2. They either lie one in each child or both in the same child. These cases partition unordered pairs. In a one-leaf subproblem either child may contain it. At equal children combine the two orientations for a one-sided choice. For a class with multiplicity $v$ and accepted completion count $s$, add $vs^2/A^2$ by independence. Check that the multiplicities sum to $\binom t2$ and $\sum vs=A\binom k2$. This calculation and the smaller invalid cost apply to [128f1](tables.md#the-last-comparison).

## 6. Three or more histories

Order the histories. Give each covered target leaf to the earliest history containing it. Call the assignment canonical. Write $B_g$ for the expected number of distinct accepted targets that use all $g$ positions when there are exactly $g$ histories. The following bounds are for perfect trees.

**PROVED** We have $B_1=1$ and $B_2=TC(2)-1-\Pr[Z=0]$. Using only the first history always gives one target. Using only the second requires disjoint histories. For every $g$ the number of candidate choices of $k$ labelled slots using all positions is

$$
J_g=\sum_{j=0}^g(-1)^{g-j}\binom gj\binom{jk}k,
$$

by excluding unused histories. This bounds $B_g$ from above.

### Counting above a cut

**DESIGN** [contributors.py](contributors.py) uses cut depth $c=5$ and computes bounds for $2\le g\le6$. To bound the third visit only the counts through $g=3$ are needed. The later counts enter the routing calculation. Start with the single-history counts of §4. Each history carries a nonempty marked set. Since at least two histories contribute, each marked set has fewer than $k$ leaves. Its mask is the set of depth-$`c`$ nodes containing marks. Retain the number of marks, the mask size, and the number of marked internal nodes from the cut down, including the cut. Store the last count as a saving from the number of marks times $d_*-c$. Each class contributes a monomial whose three exponents are mark count, mask size and saving. All three add under multiplication.

**PROVED** For each fixed mask the single-history counts depend only on its prefix counts through the cut. This follows from the marked-child and extra-child products of §2. Divide each count by $A$ to obtain an expected number of choices. Round down to multiples of $2^{-64}$ before forming products. This removes nonnegative mass at fixed masks and counts. Within each class one can retain that fraction of the uniform law.

For a mask $E$ sum the resulting polynomials over submasks of $E$ and raise to power $g$. This counts ordered marks whose union mask is contained in $E$. A union equal to $F$ is counted by summing over $E\subseteq F$ with sign $(-1)^{|F|-|E|}$, since every proper submask cancels. Sum first over $E$ up to child swaps with the orbit weights of §2. For each representative, the counts of submasks or supermasks by profile come from joining child profiles by addition and prepending the indicator of nonemptiness. At a leaf the bit is fixed or free according to inclusion. This counts every allowed mask by its two restrictions and allows grouping the supermasks by their size and internal cost above the cut.

Only degree $k$ in the number of marks is needed. Masks larger than $k$ cannot occur. For fixed total mask size $q$ across the histories the union size $w$ cannot exceed $q$. The coefficient sum for a single containing mask is at most $2^k$ before scaling, by counting all choices of marks. The packed products use digits exceeding $(2^{64+k})^g$. Signed inversion is ordinary integer addition and subtraction. It is decoded only after cancellation, when the coefficients are nonnegative. After inversion a grouped digit is still at most $J_g 2^{64g}\le 2^{(64+k)g}$, since it counts a subfamily of the choices before flooring. The missing total mass is exactly $J_g$ minus the sum of the retained weights. Add all of it to the upper bound.

### Bounding overlaps below the cut

**PROVED** Suppose the union has cost $\beta$ above the cut and the sum of the remaining individual marked costs is $s$. The budget requires savings of at least $s+\beta-L$ from common nodes. At a level with $q$ marked occurrences and $w$ distinct marked nodes the savings are $q-w$. An occurrence counts one history at one node, even if another history marks the same node. For a level with $\ell$ internal levels left, subtract $q$ from the remaining sum and $q-w$ from the required saving. A nonpositive requirement succeeds. A positive one fails at the leaves or once the prefixes are disjoint, since no new sharing is then possible. A requirement greater than $q-w+(\ell-1)(k-w)$ cannot be met.

Condition on all individual count sequences and the placements so far. If the next total is $a$, exactly $a-q$ marked occurrences branch. Try all $q\le a\le\min(2q,k)$ that allow the remaining total cost and final size by the future bounds in §3. Try every partition of $q$ into $w$ positive parts at most $g$ and every allocation of the branches among these parts up to their sizes. The true partition counts the histories present at each node. These choices include every possibility even though some need not respect individual counts.

Any node with a branching occurrence uses both children. At a node with $j$ nonbranching occurrences and no branch, the independent orientations use one child with probability $2^{1-j}$ and both otherwise. Indeed, after fixing branches, each single may be flipped within its own history and parent without changing any fixed individual count or prior placement. These independent bijections give equal mass to every vector of orientations. Multiply these two-point laws over the nodes. Average the next bounds over the resulting union size, then minimize the lower and maximize the upper over the choices. Induction encloses the conditional probability of meeting the cost requirement for every full sequence, hence their mixture. Each division is rounded outward on the grid of step $2^{-62}$.

The cost test alone allows repeated leaves and assignments violating the earliest-history rule. First condition on the tuple of individual mask and cost classes, before testing joint success. For the lower bound give the histories a uniformly random order, which preserves the desired mean. Exclude every intersection of a mark with an earlier history. Within a fixed cut mask and cost class each mark can be indexed in random order and has mass at most $2^{-(d_*-c)}$ at any leaf by symmetry within cut subtrees. Different histories are independent before applying the joint cost test. Each mark has $(g-1)/2$ earlier histories in expectation, each with $k$ leaves. By a union bound the loss in probability in a class is at most

$$
\frac{k^2(g-1)}{2\cdot 2^{d_*-c}}.
$$

Subtract the rounded-up loss from the lower probability, clipping at zero. This exclusion also enforces distinctness. The subtraction uses an unconditional bound within these classes. It requires no independence after testing joint success. Averaging the order preserves the mean over the full mixture since the retained mass and the cost bounds are invariant under permutation of histories. The argument therefore applies after aggregating by $\beta,s,q,w$.

## 7. First completion

Continue on a perfect tree. A history may arrive before completion and add no new target leaf. Its probability of doing so depends on the leaves that are still missing. Separating a common part of this probability gives a useful expansion of the first difference. The same coefficients work at every visit count.

**PROVED** Set $\rho=k/t$ and $\eta=\max(0,1-k\rho)$. For an accepted target fix an ordered sequence of $g$ histories that uses all positions under the earliest-supplier rule of §6. Consider the gap immediately before contributor $i$, for $1\le i\le g$. A fresh history inserted there leaves this sequence of contributors intact exactly when it avoids all leaves still missing. Write that conditional probability as $\eta+x_i$. Between one and $k-i+1$ leaves remain. By leaf transitivity and a union bound,

$$
l_i=\max(0,1-(k-i+1)\rho-\eta)\le x_i\le 1-\rho-\eta=u_* .
$$

For a fixed target and contributing histories, insert any number of independent unused histories in each gap. There is no final gap since we are counting the first completion. Each gap of length $d$ has probability factor $(\eta+x_i)^d$. Label each unused position by the summand taken in expanding this power. If completion is at visit $r+1$, and $j$ positions are contributors or take an excess summand, the last position must be among these $j$. Choose the other $j-1$ positions in $\binom r{j-1}$ ways. Each of the remaining $r+1-j$ positions contributes $\eta$.

Define $E_j$ as follows. For $1\le g\le\min(j,k)$ sum over accepted targets and average over $g$ independent accepted histories, counting only sequences with all positions used. Give each such sequence weight

$$
[z^{j-g}]\prod_{i=1}^g (1-x_i z)^{-1}.
$$

Sum these contributions over $g$. The coefficient sums exactly the possibilities for allocating the excess positions among gaps. Deleting all histories that supply no new leaf gives a unique contributing sequence for each first completion. Therefore

$$
T\big(C(r+1)-C(r)\big)=
\sum_{j=1}^{r+1}\binom r{j-1}\eta^{r+1-j} E_j .
$$

In particular $E_1=1$ and $E_2=TC(2)-1-\eta$. For $g\ge2$ bound the contribution to $E_j$ from below by $B_g$ times the displayed coefficient with every $x_i$ replaced by $l_i$. The upper bound is $B_g\binom{j-1}{g-1}u_*^{j-g}$, by counting weak compositions. Each bound uses the corresponding endpoint for $B_g$. Where the cut calculation stops, use $[0,J_g]$.

For $g=1$ the target equals the contributing history, hence the mean of $x_1$ is $`a_*=\Pr[Z=0]-\eta`$. For $`j\ge2`$ the mean of $`x_1^{j-1}`$ lies between $`a_*^{j-1}`$ and $a_* u_*^{j-2}$ by convexity and the pointwise upper bound. This accounts for every term using just one contributor.

**PROVED** Sum the first-difference expansion from zero to obtain each visit value as a nonnegative linear combination of $E_j/T$. [contributors.py](contributors.py) substitutes these combinations before optimizing the routing quantities. Each coefficient enclosure from §9 is preserved because the substitution matrix is nonnegative. The two separate tail coordinates stay unchanged. The same calculation applies to each signed share and each local second difference. Each coefficient is shared across all retained visits. Different coefficients have separate intervals, so the box can still contain impossible combinations.

### Positive second differences

**PROVED** For $\eta>0$, subtract consecutive first differences, divide by $\eta^r$ and use Pascal's identity. The result is

$$
\frac{T D(r)}{\eta^r}
=-(1-\eta)E_1+
\sum_{j=2}^{r+2}
\binom r{j-2}\eta^{1-j}
\left(1-\frac{(r+1)(1-\eta)}{j-1}\right) E_j.
$$

All $E_j$ are nonnegative. If $(r+1)(1-\eta)\le k$, every term with $j>k$ can be dropped for a lower bound. For the others use lower endpoints at positive coefficients and upper endpoints at negative coefficients. Rational comparisons then give the finite positive range in [the routing table](tables.md#2-reference-routing). The first inconclusive lower bound does not identify a sign change.

## 8. Curvature

For each complete curve the sign ranges in the record extend over every nonnegative integer. For the published accepted law a separate argument proves a strictly concave tail.

### Exact sums and finite sign checks

The finite expansions express the second difference as a signed sum of powers. The largest surviving base determines its eventual sign.

**PROVED** Write either expansion as $\sum_b a_b b^r/(T' A'^r)$, with $(T',A')=(T,A)$ for accepted histories and $(1,T)$ for raw histories. Clearing the positive denominator gives coefficients $c_b=a_b(A'-b)^2$. At $r>0$ discard the zero base and terms of coefficient zero. An empty sum stays zero. Otherwise let $B_*$ be the largest remaining base.

**CHECKED** For the nonempty sums handled by [signs.py](signs.py), $`c_{B_*}<0`$. The script finds an index $`E`$ at which the sum over positive coefficients of $`c_b(b/B_*)^E`$ is below $`-c_{B_*}`$, rounding powers up. Every positive term after division by $`B_*^r`$ is nonincreasing, so this suffices thereafter.

**PROVED** To reach this cutoff from the direct rational checks, write $`z_b=(B_*-b)/B_*`$. The initial forward differences of the normalized sum are $d_j=\sum_b c_b(-z_b)^j$. Retain $`j<J_*`$ and add each next difference to its predecessor in increasing order, keeping the last fixed. Pascal’s identity gives $`\sum_{j<J_*}\binom rj d_j`$ in the first cell after $r$ steps.

The absolute Taylor remainder of $(1-z_b)^r$ on $[0,1]$ is at most $`\binom E{J_*}z_b^{J_*}`$ for $r\le E$, and zero for $`r<J_*`$. Multiply the largest such bound by $`\sum_b|c_b|`$. At integer scale $`Q`$, flooring the initial differences costs at most $`(E+1)^{J_*}/Q`$ in the first cell since this bounds the sum of retained binomial multipliers divided by $Q$. The updates are exact additions. Use a sign only when its magnitude exceeds both errors combined.

### A shorter test for large raw sets

The largest trees would require scanning millions of indices. For raw histories, the number of missing leaves gives a direct way to locate the sign change.

**PROVED** For the rows using this shortcut $k\ge2$ and $t\ge2k$. If $i$ leaves are missing, the probability of having $j$ still missing after one draw is $K_{ij}=\binom ij\binom{t-i}{k-i+j}/T$ for $0\le j\le i$, zero otherwise. Choose the misses, then the other selected leaves outside the missing set. The conditional second difference for $i>0$ is $d(i)=\sum_j K_{ij}K_{j0}-2K_{i0}$. For $i=0$ it is zero.

**CHECKED** [signs.py](signs.py) checks $d(1)<0$ and $d(i)>0$ for $2\le i\le k$ in each row.

**PROVED** The adjacent row ratio on common support is

$$
\frac{K_{i+1,j}}{K_{ij}}=\frac{i+1}{i+1-j}\frac{k-i+j}{t-i}.
$$

It increases with $j$. By multiplying ratios, and using the nested supports starting at zero, every two-row, two-column minor in increasing order is nonnegative. Let $\pi_r$ be the row distribution of the missing count. The matrix with rows $\pi_1,\pi_0$ has nonnegative minors because $\pi_0$ is concentrated at $k$. Right multiplication by $K$ preserves this property. Expanding each minor of the product gives a sum of products of corresponding minors over ordered column pairs. Thus the same holds for rows $\pi_{r+1},\pi_r$.

For $r\ge1$, $\pi_r(1)>0$ since one can leave one leaf missing and then keep missing it. Each ratio $\pi_r(i)/\pi_r(1)$ for $i\ge2$ is therefore nonincreasing. So is the second difference divided by $\pi_r(1)$, by the checked signs of $d(i)$. At zero the difference equals $d(k)>0$. Bracketing strict opposite signs at adjacent indices suffices. The script uses binary search and repeated squaring with both rounding directions on $(b/B_*)^r$.

**PROVED** For the capped paper bound, before saturation the first difference of $\binom{kr}k$ sums $k$ successive increments $\binom{x}{k-1}$ starting at $x=kr$. These sums strictly increase for $k\ge2$. At $n_*=\lceil t/k\rceil$ the bound becomes constant. The script checks the last two possibly affected indices directly with integers, then records zero forever.

### A concave tail for the published accepted law

For late visits it is enough to count individual missing leaves and pairs. This argument does not require the full curve.

**PROVED** On the perfect tree with $0<k<t$, condition on target acceptance. Put $q=1-\rho$. For two distinct leaves $u,v$ let $\rho_{uv}$ be the probability that an accepted history contains both and $q_{uv}=1-2\rho+\rho_{uv}$ the probability it misses both. Let $Z_r$ count the target leaves missing after $r$ visits.

For $Z_r=1$ the conditional second difference is $-\rho^2$. It is zero for $Z_r=0$. With more misses, a positive contribution requires the two new histories to cover jointly while neither suffices alone, by [the note, §2](../../../shared-certificate/second-difference/). Indeed, for a still-missing target, subtracting the two single-addition indicators from the joint one gives $+1$ in that case, $-1$ if both suffice alone and zero otherwise. Some missing pair must split, with each leaf supplied exclusively by a different addition. For any given pair this has probability $2(\rho-\rho_{uv})^2$. Using $`\mathbf1_{\{Z_r=1\}}\ge Z_r-2\binom{Z_r}2`$ and summing over possible split pairs yields

$$
\frac{D(r)}{\tau}\le-k\rho^2q^r+
2\sum_{u<v}\rho_{uv}\big[\rho^2+(\rho-\rho_{uv})^2\big]q_{uv}^r.
$$

Indeed, $\mathbb E[Z_r]=kq^r$. Conditional on acceptance the target has the history law and contains the pair with probability $\rho_{uv}$. Independently, both leaves stay missing with probability $q_{uv}^r$.

**PROVED** A pair with lowest common ancestor of height $d$ has $2^{d-1}$ partner choices per first leaf, hence $t2^{d-1}/2$ unordered placements. Force one leaf in each child at the join and use the recursion of §2 up to the root. Dividing by $A$ gives $\rho_{uv}$ for this class. After division by $q^r$ the positive terms are nonincreasing because $q_{uv}\le q$. The script rounds those ratios and powers up and checks strict negativity at the sufficient cutoff in the routing table. It need not be the first negative index.

## 9. Routing and interval certification

**DESIGN** Use the [reference routing](README.md#what-grouping-changes) independently of the encoding draws. Let $N$ be the number of signatures, $h$ the address length, $p=2^{-h}$, $b$ the shared prefix length and $c_j$ the fixed group sizes. Set $s=2^{-b}$. For the visit count $R$ to a fresh address let $P_i,P_g$ be its two probability laws, $\Phi_i,\Phi_g$ their generating functions and $\sigma_i,\sigma_g$ their expectations of $C(R)$. The same $C$ applies to both because the address choices are independent of all encoding trials.

**PROVED** A group misses the prefix with probability $1-s$. On a match, suffix hits are independent trials of probability $p/s$. Therefore

$$
\Phi_i(z)=(1-p+pz)^N,\qquad
\Phi_g(z)=\prod_j(1-s+s(1-p/s+pz/s)^{c_j}).
$$

Both laws have mass one and mean $Np$. Thus their difference has a double zero at one. Define $w_r$ by $\sum_r w_r z^r=(\Phi_g-\Phi_i)/(1-z)^2$. Multiplying back and pairing coefficients with $C$ gives the [routing identity](../../../shared-certificate/second-difference/)

$$
\delta=\sigma_g-\sigma_i=\sum_r w_r D(r).
$$

Convolution with $(1-z)^{-2}$ expresses $w_r$ as the grouped minus independent expectation of $`(r+1-R)_+`$, where $`x_+=\max(x,0)`$. Equal means allow the equivalent payoff $(R-r-1)_+$. Both have nonnegative second differences. Conditional on the other groups contributing $u$ visits, the expectation of either payoff $f$ at $u+\operatorname{Bin}(c_j,\theta)$ is convex in $\theta$. Differentiating the binomial sum twice gives $c_j(c_j-1)$ times the expected second difference at $u+\operatorname{Bin}(c_j-2,\theta)$ for $c_j\ge2$. Smaller sizes give affine functions. Randomizing $\theta$ between zero and $p/s$ with mean $p$ therefore increases the expectation weakly by Jensen. Replace one group at a time to get $w_r\ge0$.

The mass $M=\sum_r w_r$ equals half the difference of the second derivatives at one. It counts excess pairs hitting the target. Pairs in different groups are unchanged, so $M=p^2(2^b-1)\sum_j\binom{c_j}2$. For $\delta\ne0$ the signed share $s_r=w_rD(r)/\delta$ is a fraction of the change. Use the chosen comparison curve throughout when computing its own change.

### Tail and precision

**PROVED** The curves are increasing in the weak sense by inclusion and lie in $[0,1]$, so $|D(r)|\le1$. For either law the expectation tail from visit 60 is bounded by $\Phi(512)/512^{60}$. For the weighted tail from index 58, sum the positive-part representation and drop the independent term. This gives at most $\mathbb E_g\binom{(R-58)_+}2$, bounded by the same grouped expression since $\binom j2\le512^{j-2}$ for $j\ge2$.

**CHECKED** At argument 512 write the product as $\prod_j(1+x_j)$ with one factor per signature or group. Rational evaluation gives $\sum_j x_j<16$ for each policy. Thus both products are below $e^{16}<3^{16}$. Through visit 59 and weight 57 the common absolute truncation allowance is $2\times10^{-155}$. This excludes decimal rounding.

**NUMERICAL** For point estimates [routing.py](routing.py) computes polynomial powers by formal logarithm and exponential through the retained degree. The runs at 220 and 280 decimal digits agree to better than $10^{-70}$ relative to each nonzero statistic. It also compares the weighted sum with direct subtraction. For the raw curve the untruncated check substitutes $\Phi_i(v)$ or $\Phi_g(v)$ for each power $v^r$ in §2.

### Propagating common unknowns

**PROVED** Use one interval variable per retained visit for both policies. The difference has coefficients $P_g(r)-P_i(r)$ on those variables. In the last [routing comparison](tables.md#2-reference-routing) substitute the nonnegative matrix of §7 first, leaving one common variable for each $E_j/T$. Give each policy a separate expectation remainder between zero and the truncation allowance. These enter $\delta$ with opposite signs. This relaxes the actual tail constraints. The same substitution applies to each signed numerator. The resulting intervals are enclosures, with no assumption that all endpoint choices can coexist.

A linear form on a box takes its extrema at endpoints chosen by coefficient signs. With denominator $\mathcal B>0$, a proposed lower bound $x$ for a ratio $L'/\mathcal B$ holds if the minimum of $L'-x\mathcal B$ is nonnegative. For an upper bound require a nonpositive maximum. The numerical search iterates the ratio of a selected vertex. The following rational tests certify the proposals independently of its stopping rule.

**PROVED** For each law raise the one-signature or one-group polynomial to the required power by squaring, including the remainder group. Round every coefficient down for the lower product and up for the upper product in steps of $2^{-640}$. All factors have nonnegative coefficients. Dropping degrees 60 and above cannot affect lower degrees. Subtract opposite endpoints for the difference. Convolution by $(1-z)^{-2}$ preserves the inequalities. In a share numerator use the opposite weight endpoint at the negative middle coefficient of $D$.

All box variables are nonnegative, so coefficient bounds survive the nonnegative substitution. For a lower test take coefficient lower bounds before minimizing. Reverse the choices for an upper test. Check positive lower bounds on $\sigma_i$ and $\delta$ first for the accepted reference case. In $L'-x\mathcal B$ select denominator coefficients according to the sign of $-x$.

For a positive log endpoint $x$ compare $\delta$ with $(2^x-1)\sigma_i$. Integrate the geometric series of $2/(1-z^2)$ from zero to $1/3$ to get $\ln2=2\sum_{j\ge0}3^{-2j-1}/(2j+1)$. After power 63 the tail is at most $2\cdot3^{-65}/(1-1/9)$. For $0<y=x\ln2<1$ the exponential series for $e^y-1$ through degree four has positive remainder at most $y^5/(1-y)$. Use the upper enclosure for a lower log test and the lower one for an upper test.

### The four-leaf sign

**PROVED** When only the two sibling pairs pass, an accepted target is missed by a single history with probability $1/2$. Hence $C(r)=(1-2^{-r})/3$ and $D(r)=-2^{-r}/12$. At the reference parameters the nonnegative weights have positive mass, so grouping lowers coverage. With every pair admitted the raw formula gives $D(0)=7/36$. For the second case the script sums the raw curve against lower grouped probabilities minus upper independent probabilities. It subtracts the independent tail allowance and checks strict positivity. The reversed test also confirms the first sign.

## 10. Reproduction

**DESIGN** [check.py](check.py) computes the record and [pages.py](pages.py) lists the numerical sentences, formulas and rows to compare. The check recomputes small cases and uses three saved calculations. It checks their full contents against the record by digest, parses the fractions, repeats selected cases and tests counting identities. The [README](README.md#limits-and-reproduction) gives the separate commands and times. [summary.json](summary.json) keeps the repository format for point curves. The record also keeps partial-curve intervals.

[trees.py](trees.py) packs costs as digits in a power of two with base minus one strictly above every $\binom tj$ for $0\le j\le k$. A digit and its sum over costs count subfamilies of those selections. Modular reduction by base minus one therefore gives the sum exactly. For $j$ fixed marks in the intersection calculation the extra choices at a retained size are at most $t^{k-j}$ by ancestry. The base is $2^{d_*(k-j)+1}$. In the assignment calculation $t^k2^k$ bounds all choices of histories and marks. Use greater capacity for one-history counts and twice the digit width for their products. Suffix marked cost is at most history cost, so overflow of the inner cost index occurs only in discarded outer costs. Cost indices never decrease.

**CHECKED** [examples.py](examples.py) enumerates every subset on trees with 2 through 10 leaves for authentication costs. It compares labelled histories and targets, an independent three-set child recursion, the polynomial histogram, shape and intersection counts, conditional node populations, slot means and both versions of the comparison bounds. The six-leaf test at $(6,2,2)$ requires the upper bound on $U(2)$ to equal $13/45$ in rational arithmetic. An exhaustive three-contributor test at $(64,3,12)$ uses the six target orders and checks a strictly positive lower endpoint.

The script also enumerates masks and branch orientations, checks canonical counts and compares signs with direct differences. For an independent check of $E_j$, track the nonempty set of still-missing target leaves. Subtract $\eta$ from the probability of staying at each such set and stop at the first empty set. A strict decrease is a contributor and a remaining self-transition has weight $x_i$. Thus absorption at step $j$ in this reduced transition system has mass $E_j/T$. It enumerates two-bit addresses for a pair and a singleton and tests linear ratios against all vertices of a small box. The full-size checks compare disjoint assignments and the exact pair with §4, test the depth-five intervals for overlap with a shorter cut, and repeat the strengthened comparison in §5.
