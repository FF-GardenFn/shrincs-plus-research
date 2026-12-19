# First matches under interleaving

Use the [uniform FORS game](README.md#interleaving-on-one-oracle). Allow at most $N$ classical requests and $q$ public quantum queries to one random function. Each measured message is fixed before an independent uniform draw from $L$ keys with replacement. The signer reads immediately and returns key and digest. The output pair must never have been signed. The digest chooses a uniform $h$-bit address and one independent uniform leaf in each of $k\ge1$ trees with $t=2^a\ge2$ leaves. Put $p=2^{-h}$ and $\omega=1-1/t$.

Write $P=P_{\rm real}$ for the win probability. In a separate list of $N$ independent uniform digests let $R$ count visits to an independent target address. Write $X=\mathbb E[(1-\omega^R)^k]$. Take a query limit $Q\ge q$ and put

$$
G_Q=(1+Q\sqrt{2/L})^2.
$$

The first argument counts a tree only at the request that first supplies it. The second uses the fraction of keys that can supply a given number of new trees. Both need the following query calculation.

## 1. Changing the output and the prescribed cells together

**PROVED** Fix a target digest $y$. Prescribe $m$ different signing positions. Each must occur, must be the first signing use of its pair and must pass a fixed test of uniform mass $\lambda_j$ for position label $j$. The tests can depend on $y$. Let $E_y$ require these tests and a fresh output with digest $y$. For the finite raw digest set $\mathcal Y$,

$$
\Pr[E_y]\le \frac{1}{|\mathcal Y|}(2q+1)^2 G_Q^m\prod_{j=1}^m\lambda_j. \tag{10}
$$

The events for different $y$ are disjoint. Summing (10) gives the uniform mean of the right sides after removing the target weight.

We may also require checks at a fixed list of ordinary positions. At such a position use a filter on the classical record and the data available at that stage of the expansion. It must be the same map for all orders with the same stored data, preserve every retained history and leave the permanent copies intact. The whole filtered draw and reply map must have norm at most $\sqrt{\gamma}$ on the retained input space, including sums of intermediate vectors. Then its contribution to (10) is a further factor $\gamma$. The factor may differ by position. Section 4 constructs filters with these properties.

### The probability space

Use the purification and permanent classical records of [Proofs §3](PROOFS.md#3-replacing-secret-trials-on-one-table). Consider a direct sum over an independent uniform table $H$, an independent uniform target $Y$, and independent values uniform in the prescribed passing sets given $Y$. Use square roots of probabilities as weights. Zero test mass gives zero. For now also index the sum by a tuple of distinct pairs with **counting measure**, one for the output and one per prescribed position. Replace their values in $H$ by $Y$ and the corresponding passing values. Run with this table. Retain just the specified output and signing pairs, first uses, freshness and any required final conditions.

For a fixed distinct tuple the changed cells have exactly their conditional laws under their fixed value tests. The hidden base entries integrate out. The $Y=y$ component already carries squared weight $1/|\mathcal Y|$. Restoring $\prod_j\lambda_j$ to its squared norm pays for the other tests. Summing over tuples now gives exactly the real probability. Each surviving record selects its own tuple once. We never infer independence by conditioning on an adaptively chosen tuple.

### Producing each index only when needed

Work on the slice $Y=y$ with its weight temporarily removed. A prescribed draw in each component can be forced to use the indicated key with amplitude $1/\sqrt L$, checking the message. No earlier signing draw may use that pair. The output pair cannot be signed at all. Each signing record has a permanent copy, so a failed check on that record can never be reversed.

Expand the vector as follows. Retain an index once produced. Its value is available for all later public queries. At a prescribed draw, if the index has yet to be produced, make the uniform draw on the actual message, record its pair, check distinctness and first use, and supply the passing value. This operation has norm at most one in the sum over the index. At the output, an index still absent is supplied by the classical output itself, again with norm at most one. Enforce freshness. These operations carry no query cost.

A public call uses all changes whose indices are present. For each absent index add one difference term. In that term copy the query input as its index, check distinctness and prior signing records, and apply the difference of the two translations at this input, new minus base. Include $1/\sqrt L$ now for a signing index. Force its key later, checking the message, without paying again. For an output index enforce equality with the eventual output. The input projections are orthogonal, with sum of squared projected norms at most the incoming squared norm. Consequently producing an index by a difference costs at most $2/\sqrt L$ in norm for a signing index and $2$ for the output.

To see the identity, fix the eventual tuple. On a public slot let $U_S$ use the changes already installed at a set $S$ of labels. Let $\Pi_z$ project onto public input $z$. With $F$ the full label set and $z_b$ the cell of label $b$,

```math
U_F=U_S+\sum_{b\in F\setminus S}(U_{S\cup\{b\}}-U_S)\Pi_{z_b}.
```

Distinct cells give disjoint supports. Each difference installs just its own change. A prior signing read at an absent cell can use the base entry since that path will fail when the label appears. Ordinary reads at past prescribed pairs use their installed values. A prescribed key's amplitude occurs exactly once. This proves the fixed-tuple expansion by distributivity. Before an index is made, surviving prefixes have no need for it. Their norm is taken over the indices already made, with no multiplicity for absent ones. A missed prescribed call loses. Keep no copy of the expansion choices in the final sum.

### Adding orders of insertion

Fix the subset of signing indices made by differences, whether the output is made by a difference, and the increasing list of public slots for these insertions. Other indices arise at their natural operations. A prescribed draw due before its required insertion kills the path. Align the padded public slots on the same query registers, grouping intervening operations by public call number. A permanent record specifies which draws have occurred, even when the number differs across records at the same public slot.

Divide each required ordinary operation by its own $\sqrt{\gamma}$ when it occurs. A zero bound kills the event. The scaled maps are contractions on orthogonal record blocks. After discarding records missing a required operation, every survivor has taken the same product of scale factors. This permits restoring the product only at the end.

For a fixed prefix of the slot list and a fixed set $S'$ of $l$ difference labels for it, let $\psi_{S'}$ be the coherent sum over their orders immediately after the last insertion. Write $d_b$ for the individual norm cost, either $2/\sqrt L$ or $2$. The empty order has norm at most one. Group by the last label $b$. Within a group apply the last difference to the **sum** of its predecessor vectors.

Different stored partial tuples are orthogonal. Within one common labelled tuple, the group ending with $b$ has input register exactly $z_b$ at this public slot. Translation leaves that register unchanged. Different last labels therefore occupy orthogonal subspaces of the same register at the same instant. With the preceding common contractions included, induction gives

```math
\|\psi_{S'}\|^2
\le \sum_{b\in S'} d_b^2 (l-1)!\prod_{c\in S'\setminus\{b\}}d_c^2
= l!\prod_{b\in S'}d_b^2 .
```

The control data for subsequent operations are the stored indices and the record. For this same inserted set and remaining schedule these operations are common contractions. They may destroy orthogonality. The argument uses no orthogonality after them, across different slot lists, or across the two choices for installing the output.

For a fixed subset of $s$ signing indices produced by queries, sum by triangle inequality over the choices of slots and the two possibilities for the output. With the test and ordinary factors still removed, the bound on the norm is

$$
(2/\sqrt L)^s
\left[\sqrt{s!}\binom qs+2\sqrt{(s+1)!}\binom q{s+1}\right].
$$

It vanishes for $s>q$. For $s\le q$, the bracket equals

```math
\frac{(q)_s}{\sqrt{(s+1)!}}\,[\sqrt{s+1}+2(q-s)]
\le (2q+1)q^s\,2^{-s/2}.
```

Here $(q)_s$ denotes the falling factorial and zeroth powers are one. Use $\sqrt{s+1}\le 2s+1$ and $(s+1)!\ge2^s$. Adding norms over the $\binom ms$ subsets at each size gives at most $(2q+1)(1+q\sqrt{2/L})^m$. Restore the check factors, square and restore the uniform target weight. Since $q\le Q$, this proves (10).

## 2. A bound without counting all suppliers

**PROVED** The [assignment argument](PROOFS.md#6-fors-on-a-shared-oracle) with (10) gives $(2q+1)^2 G_Q^k V$ where $V=\mathbb E[R^k]/t^k$. There is also the bound

```math
P\le (2q+1)^2G_Q^k X\,[1-p(1-\omega^k)]^{-N}. \tag{11}
```

Follow the uncovered trees of the actual output digest. Start with all $k$. At each signing position record exactly the subset first supplied there. If $i$ remain and $j>0$ are supplied, that position must be a first signing use. For a specified subset the test mass is $`p\,t^{-j}\omega^{i-j}`$. The trees already supplied are unrestricted. For each successful path of subsets these tests are fixed in advance. Once all trees are supplied keep the empty set through the quota, even if signing stops. A stop before coverage loses.

Apply (10) to the $m\le k$ positive steps of a fixed path. Dropping the zero-step conditions may produce overlapping events, so sum their bounds. Only for comparison, generate the path with independent disclosures. Its probability there is the product of the positive test masses times $1-p+p\omega^i$ at each zero step with $i$ remaining. A completed suffix pays one. Every zero factor is at least $1-p+p\omega^k>0$.

The cost of dropping them is at most $(1-p+p\omega^k)^{-(N-m)}$, hence at most the common penalty in (11). The independent paths partition coverage and sum to $X$. Summing over the actual output digest removes its uniform weight. This proves (11) without assuming a binomial visit law in the real game.

## 3. Bounds on counts within a message

**DESIGN** A row is the list of all $L$ values at one message. Fix the target. For a set $D$ of $i$ uncovered trees and a subset of $v$ allowed trees in $D$, a positive test requires the target address, exactly $j$ matches in the allowed set and no other match in $D$. Its count in an independent row has mean

$$
\mu=Lp\binom vj t^{-j}\omega^{i-j},\qquad 1\le j\le v.
$$

We also use the count matching the address and at least one member of $D$, of mean $Lp(1-\omega^i)$. Choose a positive integer $\tau$ and define

```math
U(\mu)=\min\left\{\mu+\sqrt{2\tau\mu}+2\tau/3,\;
\min_{1\le l\le8}\frac{1000[\tau+(2^l-1)\mu]}{693l}\right\},
\quad
\delta=(k+1)3^k\,2^{-\lfloor10\tau/7\rfloor}.
```

Call the row good if every positive count is at most $U(\mu)$ and every at-least-one count is at least its mean minus $\sqrt{2\tau Lp}$. A relaxed row allows one further unit on each side. The number $\delta$ bounds the probability of a bad row for a fixed target. It can exceed one.

**PROVED** For each fixed target a row fails goodness with probability at most $\delta$. For a binomial count $Z$ of mean $\mu$, independence and $1+x\le e^x$ give $\mathbb E e^{sZ}\le\exp(\mu(e^s-1))$. With $s=l\ln2$, exponential Markov gives the upper thresholds in the inner minimum. Here $693/1000<\ln2<7/10$ by the first three terms of $2\sum_{j\ge0}3^{-2j-1}/(2j+1)$ and a geometric bound of ratio $1/9$ on the tail. The series follows by integrating $2/(1-x^2)$ from zero to $1/3$.

For $0<s<3$, the exponential series gives $e^s-1-s\le s^2/[2(1-s/3)]$ since $j!\ge2\cdot3^{j-2}$ for $j\ge2$. Taking $s=x/(\mu+x/3)$ bounds the upper tail at distance $x>0$ by $\exp[-x^2/(2(\mu+x/3))]$. Substitution gives the first threshold. The minimum is a single deterministic choice. For the lower tail use $e^{-s}-1+s\le s^2/2$ for $s\ge0$ by integration, and $s=x/\mu$, giving $\exp[-x^2/(2\mu)]$. Zero means are deterministic. Each applicable failure probability is at most $e^{-\tau}\le2^{-\lfloor10\tau/7\rfloor}$. There are at most $k3^k$ positive tests and $2^k$ lower tests, since each tree is outside, allowed or forbidden. A union bound proves the claim.

**PROVED** The probability of a win with some signing row outside the relaxed limits for the actual output digest is at most

$$
(2q+1)^2[2(q+N)+1]^2\delta. \tag{12}
$$

Use the output-only expansion of [Proofs §4](PROOFS.md#4-giving-the-target-in-advance). Include the violation as a final projection on the table with the output cell changed. Restoring that cell changes each count by at most one, even if the request and output share a message. A retained record therefore contains a signing message whose base row fails the original limits for the supplied target.

The expansion has a base term and two signed terms for each possible changed public slot. For either sign, run the base prefix, measure that slot's input and use it as the output-cell index. Its measurement probabilities are already the squared weights in the sum over indices. Answer this call on the chosen side of the difference and later calls with the one-cell override. The signing reads can use the base table throughout since signing the output pair disqualifies the record. Dropping the final output and coverage checks only enlarges the event of having found a bad signing row.

For a fixed supplied target the base rows are independent. Sample an independent badness bit per message and two independent conditional rows for that message, one for each bit value. A class of probability zero may use dummy data. As in [Proofs §2](PROOFS.md#2-from-marks-to-digests), a single message-bit query implements a digest translation even on a superposition of messages and keys. Use the two possible digests at that key for phase kickback. At an overridden cell the two answers coincide.

Each classical signing call reads the message bit once and uses the corresponding row. Save the first bad signing message and output it, with an arbitrary fallback. Finding any such row implies marked output in this simulation. This takes at most $q+N$ bit calls and gives squared norm at most $[2(q+N)+1]^2\delta$ for each term. Add the $2q+1$ norm bounds before squaring, then average over the target. This proves (12) without a union over messages, target digests or first-match paths.

## 4. A recurrence for all budgets through Q

**DESIGN** List how many trees each draw supplies for the first time. Read the list backwards. A state $(i,f)$ represents a suffix supplying $i$ trees, of which $f$ are reserved for prescribed positions in that suffix. Equivalently $i$ is the number still uncovered on entry to that suffix in forward time. Start at $(0,0)$ with mass one. A zero step keeps $(i,f)$ with coefficient

```math
1-p+p\,z_i,\qquad
z_i=\min\left\{1,\omega^i+\frac{\sqrt{2\tau Lp}+2k+2}{Lp}\right\}.
```

For a positive size $1\le j\le i\le k$ go from $(i-j,f)$ to a state with $i$ trees. There are $v=i-f\ge j$ available outside the reservations. Form $\mu$ as in §3. Fix a choice of column for each $(i,f,j)$ using only these sizes and the parameters.

| Quantity | Ordinary step | Prescribed step |
|---|---:|---:|
| New state | $(i,f)$ | $(i,f+j)$ |
| Coefficient | $p\binom ij [U(\mu)+k+2]/[Lp\binom vj]$ | $`p\binom ij G_Q\,t^{-j}`$ |

For example, suppose three trees are supplied in two steps. The first supplies one by an ordinary draw and the second supplies two at a prescribed position. Read backwards, the states are $(0,0),(2,2),(3,2)$. At the first draw only one of the three trees is allowed. There are three choices for the reserved pair. The ordinary coefficient therefore uses $v=1$ and includes $\binom31/\binom11=3$.

Multiply each incoming mass by the chosen coefficient and add contributions to the same destination. After $N$ steps let $D_Q$ be the sum at $(k,f)$ over all $f$. The rule must be common to all paths merged at a state. The computation uses the smaller of two rational upper coefficients, taking the ordinary column on a tie. The exact $D_Q$ uses that same choice of destination with the exact coefficient. This local choice need not minimize the final sum.

**PROVED** For every $0\le q\le Q$ in the uniform interleaved game,

$$
\boxed{P\le (2q+1)^2\left[D_Q+[2(Q+N)+1]^2\delta\right].} \tag{13}
$$

This result has no moment ratio. Its usefulness depends on the parameters. In particular a large bad-row term can make it vacuous.

### A fixed path

Separate off (12) in probability before partitioning the remaining wins. Every signing row on such a win is relaxed for the actual output digest on the actual table. The first-match sets give a unique size sequence. Pad by zeros after complete coverage if signing stops. For that sequence the reverse rule fixes the prescribed positions before the run. Fix also the disjoint sets of labels first covered at those positions, of their indicated sizes. Leave the ordinary blocks unassigned.

At a prescribed position require just the target address and those $j$ leaves as the fixed test, of mass $p/t^j$. In tracking the remaining trees delete exactly the assigned set there. Enforce first signing use. A repeat cannot count as progress. Keep the exact progress conditions in the final projection, including no extra matches on the then uncovered trees. The factor for this position from (10) is at most $G_Qp/t^j$.

At an ordinary positive step require exactly $j$ new matches outside the $f$ trees reserved for later prescribed positions, with no other match among the $i$ still required. Update the set by the actual matches. At an ordinary zero step require no progress. All checks use the supplied target in the analysis. Messages may depend on earlier quantum results.

### Why the ordinary factors hold inside the expansion

Fix an eventual tuple as in §1. The actual table differs from the base $H$ in at most $m+1\le k+1$ cells, including the output. This remains true if every change is in the chosen row. Each retained record therefore satisfies all §3 tests there on $H$ with $k+2$ extra units, counting also the one unit of relaxation. Insert this weaker check before the ordinary key draw. It is a projection controlled by the base table, target and measured message, independent of every absent index. It preserves all final contributions and supplies no oracle to the player.

For a positive step the fraction of allowed keys is now at most

$$
\frac{U(\mu)+k+2}{L}.
$$

Indeed a first use at an ordinary step reads the base value. Already installed future pairs and the output pair, if known, are forbidden. Past prescribed pairs cannot advance. An unknown future pair drawn here is discarded retrospectively, so allowing its base read now only enlarges the norm bound. Require first use also for ordinary positive steps.

For a zero step the base count of keys giving some progress is at least $Lp(1-\omega^i)-\sqrt{2\tau Lp}-k-2$. If the first signing use of a pair was ordinary, a repeat cannot give a base match on the remaining trees. The first read was on $H$, all matches then required were deleted, and the remaining set only shrinks. This remains true in each expansion term by the ordinary updates. A repeat of a past prescribed pair can be allowed as a zero regardless of its base value. There are at most $k$ such pairs. Excluding known future or output pairs cannot increase the number allowed. Hence at most a fraction $1-p+pz_i$ of the keys can contribute. At $i=0$ this is one, also for padding.

These counts hold before the fresh draw for a fixed incoming record and base table. If the set of permitted keys is $K'$ and the incoming vector is $\xi$, the squared norm after their draw and reply is at most $`|K'|\|\xi\|^2/L`$. Each key has amplitude $1/\sqrt L$ and an orthogonal record. Summing this inequality over the orthogonal base-table and record blocks proves the required bound even on coherent sums of expansion terms.

Tracking uses only the record so far, the target and the fixed reservations. A later installation that would change a past ordinary answer already fails first use or freshness. Leave the final check on the actual rows until all indices are known. No step conditions a random draw on the success of a later search.

### Summing the label choices

For the fixed size path, choosing disjoint prescribed sets and then choosing at every ordinary positive step $j$ labels out of the $i-f$ available gives exactly all partitions of the trees into the indicated ordered blocks. Conversely the blocks identify both choices. There are $\prod_{j>0}\binom ij$ possibilities, where products here run over **steps** with their current $i,j$. The number of choices at ordinary steps for any fixed prescription is $\prod_{\rm ordinary,\ j>0}\binom{i-f}j$. Thus the number of prescriptions is the quotient. This is why the ordinary coefficient divides by $\binom vj$. Its test already counted all permitted choices together.

Multiply the bound for one prescription by this quotient. The ordinary factor from the key count acquires $\binom ij/\binom vj$, and the prescribed factor acquires $\binom ij$. Summing over $y$ leaves the product of the recurrence coefficients times $(2q+1)^2$. Every retained win selects a unique size path and prescription. Sum these bounds and add (12), using $q\le Q$ in its inner square, to obtain (13). Using only ordinary steps with exact independent masses and $z_i=\omega^i$ gives the independent transitions and sum $X$.

## 5. Rational certificates

**PROVED** The following calculations justify the enclosures on the [parameter page](PARAMETERS.md). The numerical choices are given there and in the [record](parameters.out). All displayed rounded point values come from intervals whose two endpoints round alike. Entries marked as upper bounds are rounded up.

### Independent probabilities and moments

For the binomial visit law compute $X$ by the finite expansion in [Proofs §9](PROOFS.md#9-numerical-and-finite-checks). Each power $(1-p+p\omega^j)^N$ is enclosed by repeated squaring. Reverse endpoints at negative coefficients. Independently sum the first visit masses from zero through $160$, multiplying each by $(1-\omega^r)^k$. Start at $(1-p)^N$ and use successive ratio $(N-r+1)p/[r(1-p)]$ at $r\ge1$ for the tabulated $p<1$. Bound the rest by $\binom N{161}p^{161}$, the expected number of visiting subsets of that size. The two intervals must overlap. In finite tests with $p=1$ use a point mass at $N$.

For an independent binomial count on $n'$ slots let $\mathcal M(n',j)$ denote its $`j`$th moment. Put $\mathcal M(n',0)=1$ and $\mathcal M(0,j)=0$ for $j>0$. Single out the slot for the first labelled tree. Conditional on its visit, the other slots still have their independent law. Thus

$$
\mathcal M(n',j)=n'p\sum_{l=0}^{j-1}\binom{j-1}l \mathcal M(n'-1,l)
$$

for positive indices. Divide $\mathcal M(N,k)$ by $t^k$ for $V$. Independently, for $m$ used positions the number of onto assignments to them is $\sum_{l=0}^m(-1)^l\binom ml(m-l)^k$ by inclusion and exclusion on omitted positions. Multiply by $\binom Nm p^m$ and sum to recover the same moment.

### Crossing, logarithms and rounding

Write $c_A,c_B$ for the old factors on the parameter page. On $q\ge1$ the first increases strictly and the second decreases strictly. Indeed the derivative of $q/(2q+1)^2$ has the sign of $1-2q$. For $0\le q\le1$ the minimum is at most $c_A(1)$. For each row the [squared comparison in Proofs §6](PROOFS.md#where-the-two-bounds-cross) brackets a crossing between consecutive integers below the end of the range. At the left integer test with the lower endpoint of $X$, at the right with the upper. The left branch there means $Xc_A$, which is independent of $X$ in that comparison, while $Xc_B$ increases in $X$. The real maximum is at the crossing. The maximum over integers is at one of its two neighbours. Both values lie between $c_A$ at the left and right integers, using the upper and lower endpoints of $X$ respectively. The grid comparison likewise needs only the two adjacent grid points. Four square roots of $2^e$ enclose $2^{e/16}$.

For a target baseline $2^{-l}$ take $q=(\sqrt{2^{-l}/X}-1)/2$. Evaluate the increasing and decreasing factors on opposite endpoints and take minima. Square roots use integer square root after scaling by $2^{400}$, returning adjacent multiples of $2^{-200}$ or an exact root. For binary logarithms extract the integer exponent and normalize to $[1,2)$. Square the mantissa. If the result is at least two, the next bit is one and we divide the result by two. Otherwise the bit is zero. Iterate for up to $60$ bits with outward rounding on the $2^{-200}$ grid, stopping before an ambiguous comparison. After $l$ determined bits the remaining interval has width at most $2^{-l}$. These rules use monotonicity of positive products and of squaring.

### Large signing quotas

The backward step is $(1-p)I+pA$ on column vectors, with $A$ given by §4 after removing the $1-p$ on the diagonal and dividing by $p$. The terminal vector before stepping has its only unit at $(0,0)$. The binomial theorem therefore reduces the calculation to successive powers $A^r$ applied to this vector, weighted by the same visit masses. This is an algebraic identity. It assumes no visit law for the actual adversary. The same transition rule is used at each step. Zero steps after completion have coefficient one.

Use rational upper coefficients for both choices before selecting the smaller. In particular $G_Q$ uses an upper square root. To check a decision, enclose both costs also from below and require the upper endpoint of the chosen cost to be below the lower endpoint of the other. If the intervals overlap the prescribed rounding rule still gives a valid bound, but this comparison cannot certify the exact smaller choice. Round matrix entries and each resulting vector upwards to multiples of $2^{-768}$. The power enclosures and visit masses also use the $2^{-768}$ grid, with the respective directions for lower and upper endpoints. All matrix entries are nonnegative. Let $B$ bound every row sum of the rounded matrix and let $J$ count retained coordinates with $i=k$. Then each exact coordinate at exponent $r$ is at most $B^r$ by induction. With $z=BNp<162$ the omitted total is at most

```math
J\,\frac{z^{161}}{161!}\frac{1}{1-z/162}.
```

Indeed the mass at $r$ is at most $(Np)^r/r!$, and the majorant has successive ratio at most $z/162$ in the tail. The finite sum uses the rounded vectors only as upper bounds. The tail applies to the unrounded powers. This avoids raising a rounded step to the full signing quota.

For a cross-check take the same rounded matrix $\bar A$ and expand the step as $I+p(\bar A-I)$. Start with the indicator vector of the $J$ coordinates and apply $(\bar A-I)^{\mathsf{T}}$ repeatedly, reading coordinate $(0,0)$ at each power. Weight the terms by $\binom Nr p^r$. This gives the same scalar by transposition and the binomial theorem. Entries can now be negative. The sum of absolute values of a vector grows by at most $B+1$ per step, since this bounds each absolute column sum of the transposed difference. Round each coordinate down. In grid units an error bound starts at zero and becomes at most $B+1$ times its old value plus the vector length at each step. Sum these errors with the same nonnegative weights. The preceding tail formula with $B+1$ in place of $B$ bounds the absolute remainder, since the initial sum of absolute values is $J$. This also checks the direction of the matrix indices and the visit-mass calculation.

### Independent calculation from the terminal states

The [second program](crosscheck.py) reconstructs the transitions by extending each reachable suffix. It bounds each candidate on both sides before choosing and rounds each chosen coefficient in both directions on the $2^{-448}$ grid. For the displayed shapes let $e$ indicate the coordinates with $i=k$. Set $v_{145}=e$ and compute

$$
v_{r-1}=e+\frac{(N-r+1)p}{r(1-p)} A^{\mathsf T}v_r,\qquad r=145,\ldots,1 .
$$

Each operation is monotone in the nonnegative coefficients and coordinates. By expansion, the initial coordinate of $(1-p)^Nv_0$ is the sum through 145 visits. Indeed the product of the first $r$ scalar factors is $\binom Nr(p/(1-p))^r$. Add the tail bound above to the upper endpoint with first omitted index 146, ratio bound $BNp/147$ and $B=2$. For a smaller test quota, start at $N$ and omit the tail.

For powers $(1-x)^N$ used in this calculation, $0\le x\le p$ and $Np\le2$. The alternating binomial expansion has decreasing term magnitudes after degree two since the ratio after degree $r$ is at most $Np/(r+1)$. Use degrees 133 and 134 for the initial mass and 132 and 133 for the powers in $X$, with the appropriate sign at each coefficient. This gives two-sided bounds without repeated squaring. The independent moment uses the partition count in [Proofs §6](PROOFS.md#a-tighter-comparison).

**CHECKED** At all the listed splits, the through-split factor intervals from this calculation have width below $2^{-135}$. At every reachable choice, one minus the ratio of the smaller to the larger cost exceeds 0.00016. Both calculations give the same upward rounding of the factors to nine places.

## 6. Finite tests

**CHECKED** The [finite program](finite.py) uses a single address, two binary trees, two keys per message and two messages in its query experiment. Three phase queries have masks $1,3,2$ with a Walsh transform after each. The first request follows the second query. Its reply determines the second message. The second request follows the third query. Require exactly the first tree newly supplied on the first draw and the remaining tree on the second, with a fresh output. Enumeration gives $7/128$ both directly and by sampling changed cells. It compares the expanded and unsplit amplitudes in 12288 components, and checks distinct input supports at a common last insertion. It also enumerates insertion slots for up to five queries and five prescribed positions.

A second calculation expands scalar histories of the public inputs. It groups orders with the same insertion slots and label set. In 4992 groups with distinct last labels the immediate input supports are disjoint. After mixing and final projection, comparing the squared sum with the sum of squares gives 2032 groups with destructive interference and 1904 with constructive interference. This tests the timing of the orthogonality step in §1.

**CHECKED** For two binary trees and one address bit the program enumerates 4096 rows of four keys. It compares the six positive and all lower count histograms with their binomial laws. It also checks nonempty tails of binomial counts at 32 and 64 keys. For three binary trees, one address bit and four independent disclosures the 20 successful size paths sum to $26767/65536$. The program checks each path mass, the sum after dropping zero steps and both independent calculations. It compares the backward calculation with explicit choices of prescribed tree sets on these paths, including ordinary steps with future reservations, and with the binomial matrix expansion. These are tests of small cases only.

### Real games with measured signing requests

**DESIGN** The [game tests](games.py) use one address and $Q=q$. A guess signs one message and outputs at another with no public query. For agreement, read the eventual output digest at a fixed pair, then search four different messages for that digest. Sign the measured message, keeping the output pair fresh.

For row search, mark a message if enough keys give the fixed digest. The binary example requires both keys. The rare examples require a count strictly above $U(L/t)+1$, the relaxed upper limit. Read and uncompute all $L$ entries to phase the message, so including the initial lookup there are $1+2L$ public calls. Sign the measured message with a uniform key. Even if the row is unmarked, some keys can win.

For these searches start with uniform amplitudes and reflect once about the uniform state after the phase. For $m$ candidates with phase signs $`s_b\in\{-1,1\}`$ the resulting amplitude at $b$ is $(2\sum_c s_c-ms_b)/(m\sqrt m)$ by the reflection formula. Sum squared amplitudes with the exact row multiplicities. A row with $c$ hits has $\binom Lc(t-1)^{L-c}$ realizations for a fixed target and conditional win probability $c/L$. The target message is separate. Direct enumeration of all bits gives the same binary result. The sign-first controls instead start with a signing reply and search 16 fresh inputs for a hit using a read and its inverse.

In the adaptive example, start uniformly on the four pairs and choose two phase masks, each followed by a Walsh transform. Sign message zero. Choose the last mask and the second message from the first reply. Apply the third query and transform, sign and measure. For each observed transcript maximize over fresh outputs after summing over compatible tables. Then maximize the later choices by first reply and the first masks unconditionally. The second version measures immediately after the third transform and chooses the second message using that measurement as well. Maximize the message choice separately for each measured value before summing over those values and optimizing the mask. Both optima are confined to these finite families. Repeated signing pairs keep their original digest.

**CHECKED** The table gives win probabilities rounded to nearest. The last three columns are raw probability upper bounds rounded upwards, including the assignment bound (6) and the square of replacement bound (2). Values above one show where these tests have little power. The [record](parameters.out) gives exact probabilities. The program compares the general recurrence against explicit progress sequences, using square-root enclosures on a $2^{-180}$ grid for the latter.

| Play | $L$ | $t$ | $k$ | $N$ | $q$ | $\tau$ | Win | (13) | Assignment | Replacement |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Guess | 2 | 4 | 1 | 1 | 0 | 12 | 0.250000 | 0.250412 | 0.250000 | 0.250000 |
| Agreement | 1 | 4 | 1 | 1 | 3 | 20 | 0.531250 | 336.694786 | 600.250000 | 35.396429 |
| Agreement | 1 | 2048 | 1 | 1 | 3 | 20 | 0.001951 | 0.657696 | 1.172364 | 6.781699 |
| Binary rows | 2 | 2 | 1 | 1 | 5 | 12 | 0.687500 | 735.346134 | 3941.099206 | 100.285055 |
| Rare rows | 4 | 16 | 1 | 1 | 9 | 4 | 0.062543 | 30370.546688 | 2256.250000 | 47.215044 |
| Rare rows | 8 | 262144 | 1 | 1 | 17 | 25 | 0.000004 | 0.422032 | 0.792269 | 4.536526 |
| Adaptive | 2 | 2 | 2 | 2 | 3 | 20 | 0.562500 | 5848.889486 | 37016.593919 | 59.282143 |
| Measure early | 2 | 2 | 2 | 2 | 3 | 20 | 0.585938 | 5848.889486 | 37016.593919 | 59.282143 |
| Sign first | 2 | 256 | 1 | 1 | 2 | 24 | 0.029241 | 0.878907 | 1.431334 | 2.981540 |
| Sign first | 65536 | 256 | 1 | 1 | 2 | 24 | 0.029241 | 0.099827 | 0.100732 | 0.102601 |

The binary row search wins with probability $11/16$. Measuring before choosing the second signing message increases the adaptive optimum from $9/16$ to $75/128$. Both sign-first controls give $3924713/134217728$. The rare-row thresholds are 4 and 6. For the first, the violation probability is $1/65536$ at a fixed row and $8589639683/140737488355328$ at the signing message found by the search. Both rare examples satisfy the search allowance in (12).

Across the table, the largest ratios of the real probability to (13), assignment and replacement are 0.998355, 1.000000 and 1.000000, respectively, at zero queries. With positive budgets the respective maxima are 0.292922, 0.290289 and 0.285004, all at the last row. Ratios use the unrounded bounds. These finite tests give no general tightness claim.
