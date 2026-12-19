# Counting accepted BPORS+FP signatures

How can one count coverage when the signer can spend a common authentication budget in different ways?
Selecting a signature by its total size can make the leaf subsets in its coordinates dependent. A calculation that multiplies their individual acceptance probabilities would lose this dependence.

For BPORS+FP, the bucket-thinned subset scheme with forced pruning, we count the cost of each signature separately. This gives the joint probability through four earlier signatures at the introductory parameters.
[The overview](README.md) gives the results. Use [§9](#9-published-parameters-and-signs) for the published tuples, [§13](#13-general-contractions-and-large-trees) for the orbit count, [§14](#14-tighter-bounds-for-an-incomplete-curve) for the certified routing intervals and [§18](#18-counts-and-reproduction) for the exact prefixes and commands. Sections 6–8 and 16 retain the earlier introductory calculation for comparison.

## 1. The fixed-key experiment

The signer can retry, whereas a fresh candidate gets one draw. The distinction determines the sample space in every denominator.

**DESIGN** Use positive integers $K$ for the number of coordinates and $B$ for the label length. The number of buckets in a coordinate is $D=2^B$. Write $t\ge2$ for the number of leaves per bucket, $1\le k\le t$ for the number opened and $m_{\max}$ for the global limit in nodes. The counts use the tuple order $(K,B,t,k,m_{\max})$ of Table 1 and the BPORS+FP columns of Tables 2 and 4 in [§9](#9-published-parameters-and-signs). All the displayed rows have $2k\le t$. We assume at least one encoding passes.

**CITED** Ren, Zhang and Yu, [*Shorter Hash-based Signatures via Bucket Thinning*](https://eprint.iacr.org/2026/1328.pdf#page=10), §3.3, PDF p. 10, state “Each bucket stores the public key of one child PORS instance.” They specify the size test. “It counts the $KB$ outer authentication nodes and all child Octopus authentication nodes across the $K$ selected children.” A candidate chooses one bucket and a subset $I_c$ of $k$ distinct leaves in each coordinate $c$.
Write $`[t]=\{0,\ldots,t-1\}`$ and let $\binom{[t]}k$ be the family of those subsets, of size $n=\binom tk$.
The Octopus set $\mathrm{Oct}(I_c)$ contains the sibling nodes needed to authenticate those leaves together.
The paper's candidate space $\Omega$ and test on the total node count $A_{\rm tot}$ are

$$
\Omega=\left([2^B]\times\binom{[t]}k\right)^K,\qquad
A_{\rm tot}=KB+\sum_{c=0}^{K-1}|\mathrm{Oct}(I_c)|\le m_{\max}.
$$

Section 3.3, PDF p. 11, states “Once an accepted counter is found, the signer outputs the selected child secrets, the child authentication nodes, the outer authentication paths, and canonical padding.” Algorithm 2, PDF p. 12, also includes the counter in the returned signature.
Section 3.3, PDF p. 10, states “Each selected child key opens $k$ leaves.” Section 3.3, PDF p. 11, adds “Signing hashes the digest with a counter until the selected $K$ child openings fit inside the global authentication budget.”

Write $T=m_{\max}-KB$ for the remaining child budget. A target requirement is the triple consisting of one coordinate, its chosen bucket and one selected leaf. We reserve $h$ for the address length and $R$ for the visit count. We write $X_r$ for the paper's child match count, $Y$ for its fresh encoding and $P$ for its child polynomial. The subset count $n$ is unrelated to its hash length.

**CITED** For one fixed key and $q_0$ earlier accepted signatures, §4.2, PDF p. 14, states “Let $\mathrm{Cover}(X)$ be the event that all child secrets required by $X$ have already appeared in the previous $q_0$ signatures.” With $\mathrm{Acc}$ denoting passage of the size test, the few-time signature (FTS) term there is

$$
p_{\rm FTS}^{\rm BPORS+FP}(q_0)
=\Pr_{Y\leftarrow\Omega}[\mathrm{Acc}(Y)\wedge\mathrm{Cover}(Y)]
\le \Pr_{Y\leftarrow\Omega}[\mathrm{Cover}(Y)].
$$

Section 2.4, PDF p. 8, specifies “where the probability is also over the random signing history that determines $I_q$.” Here $I_q$ in the quotation is the set of previously disclosed secrets. The authors explain the inequality in §4.2, PDF p. 14.

> “This step deliberately discards the acceptance event and does not use rejection sampling as an independent security gain.”

**DESIGN** A visit is one earlier signature at this key. Set $r=q_0$. Use fresh independent uniform trials for each visit up to the first success. Write $\tau_{\rm glob}$ for the chance of success on one trial, and $L$ for the number of passing encodings. A particular passing encoding comes first with probability

$$
\frac1{|\Omega|}\sum_{j\ge0}(1-\tau_{\rm glob})^j
=\frac1{|\Omega|\tau_{\rm glob}}=\frac1L.
$$

Thus the earlier encodings are independent and uniform among those passing. Draw the target independently and uniformly from $\Omega$.
Write $C(r)$ for the joint probability on the left and $H(r)$ for the probability on the right. For $C_{\rm raw}(r)$ draw histories uniformly from $\Omega$ as well and ignore the target test. All three vanish at zero visits.

**PROVED** A single history can cover only its own encoding. The bucket labels must agree and a subset of size $k$ containing a given $k$-subset must equal it. With an accepted history this match also passes the test. Consequently

$$
C(1)=H(1)=C_{\rm raw}(1)=1/|\Omega|,\qquad |\Omega|=(Dn)^K.
$$

**CHECKED** For the introductory row of [§9](#9-published-parameters-and-signs), the table shows the joint event, coverage with the target test dropped, unrestricted coverage, and the paper's bound curve $U$ defined next. The product is $\tau_{\rm glob}H(r)$.
Dividing $C$ by that product measures how much more likely an already covered target is to pass than a fresh target. All entries are rounded from exact fractions.

| $r$ | $C$ | $H$ | $C_{\rm raw}$ | Paper bound $U$ | $\tau_{\rm glob}H$ | $C/(\tau_{\rm glob}H)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4.06941582045986e-43 | 4.06941582045986e-43 | 4.06941582045986e-43 | 4.06941582045986e-43 | 6.59225002228686e-48 | 6.17303015920530e+4 |
| 2 | 1.83860997405995e-41 | 8.26815685525885e-41 | 8.23538229378871e-41 | 9.93789166048255e-41 | 1.33940004212182e-45 | 1.37271159940185e+4 |
| 3 | 2.77169114078919e-40 | 2.06103685327699e-39 | 2.04984140700325e-39 | 2.66603481731258e-39 | 3.33877658155216e-44 | 8.30151725666130e+3 |
| 4 | 2.07673279140317e-39 | 2.11165069991079e-38 | 2.09856447070753e-38 | 2.85187437383440e-38 | 3.42076848071424e-43 | 6.07095394824721e+3 |

The [record](selfcheck.out) gives the underlying fractions, including

```text
CHECKED intro r=2 exact 331204016538292953989929479813855930286460744780250845400155/18013826815425160722024294411877261123996246902143674349528467952818592957428979659717304022611263488
```

## 2. Bucket matches and the paper's bound

Only visits that selected the target bucket in a coordinate can contribute leaves there. The global test ignores bucket labels, so this part of the calculation is the same for accepted and raw histories.

**PROVED** Fix the target labels. For each history, acceptance depends only on the subsets, leaving its labels independent and uniform. In one coordinate the number of matches is $X_r\sim\mathrm{Bin}(r,1/D)$, where $\mathrm{Bin}$ denotes a binomial law. The counts are independent across coordinates. Their joint law is the same for every choice of target labels, so it also holds after averaging over those labels.

For $m$ unrestricted matches, a specified set of $j$ target leaves is absent from all of them with probability $[\binom{t-j}k/n]^m$. Inclusion and exclusion over the missing leaves gives the single-child probability $c_{t,k}(m)$. Independence of the raw coordinates then gives

$$
c_{t,k}(m)=\sum_{j=0}^k(-1)^j\binom kj\left[\frac{\binom{t-j}k}{n}\right]^m,
\qquad C_{\rm raw}(r)=\left(\mathbb E[c_{t,k}(X_r)]\right)^K.
$$

Here a binomial coefficient is zero when too few elements are available, and the zeroth power is one even for base zero.
Averaging a power $\theta^{X_r}$ replaces it by $[1-(1-\theta)/D]^r$ by the binomial theorem. [curves.py](curves.py) performs this average before applying the outer visit law.

**CITED** Section 4.2, PDF p. 14 and Theorem 1, PDF p. 15, use the maximum possible union in a matched child. With $\alpha$ the fraction of subsets fitting in that union and $\beta$ its average, the bound is

```math
\alpha(m)=\frac{\binom{\min\{km,t\}}k}{n},\qquad
\beta(r)=\mathbb E[\alpha(X_r)],\qquad
p_{\rm FTS}^{\rm BPORS+FP}(r)\le\beta(r)^K=:U(r).
```

Theorem 1, PDF p. 15, gives the power bound “$`p_{\rm FTS}^{\rm BPORS+FP}(q_0)\le\beta_{\rm PORS}(q_0;B,k,t)^K`$”. Its proof states “the global acceptance predicate depends only on the child subsets and not on the bucket labels.” The capacity is a cardinality ceiling. The accepted histories need not realize a union that large.

**PROVED** In fact $C(r)\le H(r)\le U(r)$. Dropping the target test gives the first inequality. For the second, condition on the labels and all history subsets. At most $`\min\{km,t\}`$ leaves can be available in a bucket with $m$ matches. Independent raw target subsets give a product of upper bounds, one per coordinate. Averaging that product uses only independence of the match counts. This works even with dependent accepted subsets, and it also bounds $C_{\rm raw}$.
Couple successive counts by adding one history. The counts cannot decrease, so $\alpha$, $\beta$ and $U$ are nondecreasing.
A single match gives capacity $k$, hence $U(1)=1/|\Omega|$ as well.

**CITED** The distinction between conditioning and multiplying marginals already arises for a single tree. Abri and Katz, [*Shorter Hash-Based Signatures Using Forced Pruning*, §4.1, PDF pp. 12–13](https://eprint.iacr.org/2025/2069.pdf#page=12), give the joint probability as “$`\Pr[\mathrm{Size}(J)\wedge\mathrm{Covered}(J)]=\Pr[\mathrm{Size}(J)]\cdot\Pr[\mathrm{Covered}(J)\mid\mathrm{Size}(J)]=\tau\cdot\Pr[\mathrm{Covered}(J)\mid\mathrm{Size}(J)]`$”.
Here $J$ is their random subset, $\mathrm{Size}$ its size test, $\tau$ its pass probability and $\mathrm{Covered}$ the event that previously disclosed leaves contain it. The second factor is conditional.

## 3. Counting the global budget

A generating polynomial records how many subsets have each authentication cost. Keeping the cost until all coordinates have been combined lets a cheap opening compensate for a costly one.

**CITED** Section 2.2, PDF pp. 5–6 of Ren, Zhang and Yu specifies “the left-filled full binary tree with exactly $t$ leaves”. Section 4.1, PDF pp. 13–14, states “Before applying the global threshold, the $K$ child Octopus sizes are independent.” With $[z^d]$ extracting the coefficient of degree $d$, the child polynomial and rate there are

$$
P(z)=\sum_{|I|=k}z^{|\mathrm{Oct}(I)|},\qquad
\tau_{\rm glob}=\frac{\sum_{d\le T}[z^d]P(z)^K}{n^K}.
$$

**PROVED** Start with the largest complete level having at most $t$ nodes and split its leftmost leaves until there are $t$ leaves. Each internal node contributes one authentication node precisely when one of its child subtrees contains selected leaves and the other does not. The inactive child's root must then be supplied. If both are active their roots are computed, and if neither is active the node is unused.

Thus [octopus.py](octopus.py) keeps a polynomial for each number selected up to $k$. At a leaf the empty choice and the selected choice each have cost zero. At a parent, multiply the two child polynomials, add their selected counts, and shift the degree by one in the single-active-child case. The restrictions to the children partition the subsets, which proves the recurrence. In particular an empty selection contributes no cost.
Use $[\le T]$ to sum coefficients through degree $T$. Then $A=[\le T]P^K$ counts accepted subset tuples. Each tuple admits all bucket labels, giving $L=D^K A$ accepted encodings.

**PROVED** Fix the target labels by symmetry. For a marked set $S$ of at most $k$ leaves in one child, let $F_S$ count target subsets containing $S$ by cost and $V_S$ count subsets disjoint from $S$ by cost. At marked leaves force selection for $F_S$ and forbid it for $V_S$. Use the same recurrence elsewhere. A history that misses every marked requirement either chooses another bucket or stays in the target bucket and avoids the marks. Its polynomial is $J_S=(D-1)P+V_S$.

For a tuple of marks $`\mathbf S=(S_c)_c`$, define the number of eligible targets $`f_{\mathbf S}`$ and the number of avoiding choices for one accepted history $\nu_{\mathbf S}$ by

$$
f_{\mathbf S}=[\le T]\prod_c F_{S_c},\qquad
\nu_{\mathbf S}=[\le T]\prod_c J_{S_c}.
$$

There are $n^K$ raw targets with labels fixed. For each eligible target, all $r$ histories avoid the marks in $`\nu_{\mathbf S}^{\,r}`$ ways. A target with any missed requirements contributes zero after summing alternating signs over all subsets of its missed requirements. One with none contributes one. Thus

```math
C(r)=\frac{1}{n^K L^r}\sum_{\mathbf S}(-1)^{\sum_c|S_c|} f_{\mathbf S}\,\nu_{\mathbf S}^{\,r}.
```

For $H$, replace $f_{\mathbf S}$ by $\prod_c F_{S_c}(1)$. No history budget changes.
[selection.py](selection.py) merges marks that give identical polynomial arrays at a subtree, retaining their multiplicities. At the root it groups signed target counts by $\nu_{\mathbf S}$ and uses integer powers. This makes many visit counts accessible on small trees.

## 4. Computing the first four visits

For large trees and few histories, it is cheaper to sum over marks in each coordinate first. The history budgets must remain separate during this rearrangement.

**PROVED** Give the target variable $x$ and each history its own variable $y_i$. The one-coordinate polynomial is

$$
Q_r(x,y_1,\ldots,y_r)=\sum_S(-1)^{|S|}F_S(x)\prod_{i=1}^r J_S(y_i).
$$

Expand $Q_r^K$ and cap the degree **in every variable separately** at $T$ before summing coefficients. This yields exactly the numerator of $C(r)$ in §3, by distributivity of the finite sums. Setting $x=1$ before capping gives the numerator for $H(r)$.
For a minimum child cost $a_{\min}$, each variable contributes at least $a_{\min}$ per coordinate. Factoring out this power reduces each cap to $T-Ka_{\min}$.

**PROVED** [contraction.py](contraction.py) sums coefficients in the history variables by integer interpolation. For a variable $z$ of degree at most $d$, take $d+1$ consecutive increasing integer points $z_i$ indexed from zero. Assign the value at $z_i$ the weight obtained by summing coefficients through the reduced cap in

$$
\prod_{j\ne i}\frac{z-z_j}{z_i-z_j}.
$$

Each basis polynomial is one at its own point and zero at the others. The interpolant agrees at every point, so its difference from the original polynomial has more roots than its degree unless it vanishes. The denominator is $(-1)^{d-i}i!(d-i)!$, which divides $d!$. Scaling by that factorial clears all denominators.
The implementation checks each monomial, groups permutations of the history variables with their multiplicities, and multiplies ordinary polynomials for the target. For the fourth power it squares once and sums over pairs of degrees fitting the cap.

**CHECKED** A second count in [direct_two.py](direct_two.py) gives the same acceptance rate, $C(2)$, $H(2)$ and $C_{\rm raw}(2)$ without inclusion and exclusion or interpolation.
For two matching labels, assign each leaf three selection bits, one per history and one for the target. Allow a target bit only when a history bit is set. Combine sibling subtrees by selected counts and costs as in §3. Each valid triple occurs exactly once because its leaf bits determine both restrictions at every split.
With just one match the target equals that history's subset. The other subset is arbitrary and its label has $D-1$ choices. With no matches a nonempty target subset cannot be covered.
Count pairs of coordinates by their three costs. For each first pair, a cumulative sum counts the second pairs fitting all remaining budgets. Removing the target cap gives $H$, and removing all caps and using the raw denominator gives $C_{\rm raw}$.

**CHECKED** For the introductory parameters the following counts describe the calculation. “Profiles” counts distinct nonzero signed terms after merging equal target and history polynomials. Grid multisets count the evaluations left after grouping permutations.

```text
CHECKED intro child costs 6 through 24, degree 72, profiles 3907
CHECKED intro at five histories dense cells 47045881 grid multisets 19757815
```

The dense array at five histories has one index per history plus one for the target. With $\omega$ possible cost indices and $d+1$ grid points, the two sizes are $\omega^6$ and $\binom{d+5}5$. The cost of that next computation leaves the exact higher values open here. Section 17 bounds some of their contributions separately.

## 5. Selection in small experiments

A small tree lets us list the outcomes directly. It also lets us vary the budget while holding the distribution of raw encodings fixed.

**DESIGN** Use $(K,B,t,k,m_{\max})=(2,1,4,2,5)$ from the [second-difference note, §4](../../../shared-certificate/second-difference/). The outer paths cost two nodes. A sibling pair costs one further node and any other pair costs two. At least one of the two selected pairs must therefore consist of siblings.

**CHECKED** [enumerate_small.py](enumerate_small.py) lists every ordered pair of accepted histories and every raw target. It checks containment by taking the union of the disclosed leaf positions, with the bucket and coordinate included in each position.

```text
CHECKED note raw 144 accepted 80 ordered experiments 921600
CHECKED note accepted and covered 31312/921600, accepted histories with target test dropped 43600/921600
CHECKED note product of marginals 545/20736 paper bound 1/9
```

At two visits, coverage with accepted histories and the target test dropped is $43600/921600=981/20736$.
The accepted-and-covered probability is $31312/921600$.
It exceeds the product of the marginals. It is smaller than coverage with the target test dropped and smaller than the raw value of $961/20736$.

The table gives reduced fractions. To exhaust longer ordered histories, the enumeration merges unions with the same intersection with a fixed target and keeps their multiplicities. This preserves the count because every next disclosure updates identical intersections in the same way. For the paper bound column it enumerates bucket choices and counts subsets in unions of the maximum permitted sizes.

| Visits | Accepted and covered $C$ | Accepted histories, target test dropped $H$ | Raw histories | Paper bound |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 0 |
| 1 | 1/144 | 1/144 | 1/144 | 1/144 |
| 2 | 1957/57600 | 109/2304 | 961/20736 | 1/9 |
| 3 | 381053/4608000 | 592829/4608000 | 375769/2985984 | 81/256 |
| 4 | 10648193/73728000 | 87668101/368640000 | 100300225/429981696 | 1225/2304 |
| 5 | 1237771609/5898240000 | 2106384409/5898240000 | 21768346681/61917364224 | 25921/36864 |
| 6 | 642438318277/2359296000000 | 44621200141/94371840000 | 4164664644001/8916100448256 | 841/1024 |

**DESIGN** The next controls compare budgets at fixed geometry and vary tree size at the tightest feasible pair budget. The left-filled examples include unequal depths. The rate is the fraction of raw candidates passing the test. Each group of ratios uses the visit count at its left.

**CHECKED** At two and three visits, every restrictive budget displayed gives joint coverage below raw coverage. The loose control accepts everything. In the tight pair examples, the excess of $H$ over raw coverage shrinks with increasing tree size. In the two unequal-depth examples, tightening the budget reverses the sign of this excess. These comparisons apply to the displayed instances.

| Row | $(K,B,t,k,m_{\max})$ | Rate | $C(2)$ | $C/C_{\rm raw}$ | $H/C_{\rm raw}$ | $C/U$ | $C(3)$ | $C/C_{\rm raw}$ | $H/C_{\rm raw}$ | $C/U$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| loose | (2, 1, 4, 2, 6) | 1.00000e+0 | 4.63445e-2 | 1.000000 | 1.000000 | 0.417101 | 1.25844e-1 | 1.000000 | 1.000000 | 0.397730 |
| note | (2, 1, 4, 2, 5) | 5.55556e-1 | 3.39757e-2 | 0.733111 | 1.020812 | 0.305781 | 8.26938e-2 | 0.657112 | 1.022312 | 0.261353 |
| tight | (2, 1, 4, 2, 4) | 1.11111e-1 | 2.12674e-2 | 0.458897 | 1.133195 | 0.191406 | 3.71365e-2 | 0.295099 | 1.148708 | 0.117370 |
| pair8 | (2, 1, 8, 2, 6) | 2.04082e-2 | 1.12105e-3 | 0.329213 | 1.066649 | 0.219727 | 2.22350e-3 | 0.174477 | 1.082754 | 0.086085 |
| pair16 | (2, 1, 16, 2, 8) | 4.44444e-3 | 6.51720e-5 | 0.285016 | 1.032405 | 0.234619 | 1.37711e-4 | 0.138009 | 1.041850 | 0.097928 |
| pair32 | (2, 1, 32, 2, 10) | 1.04058e-3 | 3.93874e-6 | 0.266521 | 1.015923 | 0.242249 | 8.58884e-6 | 0.123567 | 1.020913 | 0.104345 |
| left18 | (3, 2, 12, 3, 18) | 7.52457e-2 | 5.62765e-8 | 0.355543 | 1.023471 | 0.139648 | 5.36971e-7 | 0.253641 | 1.026037 | 0.060825 |
| left16 | (3, 2, 12, 3, 16) | 7.15853e-3 | 3.26284e-8 | 0.206139 | 0.988112 | 0.080966 | 2.33237e-7 | 0.110171 | 0.964692 | 0.026420 |
| mid32 | (3, 2, 32, 3, 32) | 4.98432e-1 | 1.68926e-11 | 0.670935 | 1.000602 | 0.480378 | 2.85467e-10 | 0.620717 | 1.000747 | 0.370563 |
| mid26 | (3, 2, 32, 3, 26) | 1.41882e-2 | 5.80709e-12 | 0.230644 | 1.010254 | 0.165137 | 6.67285e-11 | 0.145094 | 1.012750 | 0.086620 |
| mid20 | (3, 2, 32, 3, 20) | 1.15471e-5 | 1.38432e-12 | 0.054982 | 1.045288 | 0.039366 | 6.96283e-12 | 0.015140 | 1.056864 | 0.009038 |
| intro | (4, 7, 132, 5, 87) | 1.61995e-5 | 1.83861e-41 | 0.223257 | 1.003980 | 0.185010 | 2.77169e-40 | 0.135215 | 1.005462 | 0.103963 |

The [full tables](tables.md) give the raw and paper bound values alongside the exact ones. The [record](selfcheck.out) gives the fractions for the controls and the introductory joint counts.

## 6. Visits that miss every bucket

An extra visit may contribute nothing because none of its labels match. Separating those visits lets the known counts constrain some experiments with many more signatures.

**PROVED** Call a history active if it matches at least one target bucket. Its probability of inactivity is $q=(1-1/D)^K$.
Let $a_j$ be the probability of joint success **and** all histories being active in an experiment with $j$ histories. This includes the probability of being active.
Let $u_j$ be the expectation of the product of the capacity bounds from §2 times the indicator that all $j$ histories are active.
For $0\le j\le r$ put $\lambda_{rj}=\binom rj q^{r-j}$, and set this coefficient to zero outside that range. Then

$$
C(r)=\sum_{j=0}^r\lambda_{rj}a_j,\qquad
U(r)=\sum_{j=0}^r\lambda_{rj}u_j,\qquad
0\le a_j\le u_j.
$$

Indeed, choose which $j$ histories are active. The rest have independent labels, miss every target bucket, and have no effect on either coverage or the capacity bounds. The inequality follows by conditioning on labels and history subsets as in §2. The argument also works for $H$ with its own active coefficients.

The two triangular sums have diagonal entries equal to one. Subtracting earlier terms recovers each known coefficient exactly. For an unknown one, [partial.py](partial.py) uses the two endpoints of $[0,u_j]$ according to the sign of its multiplier.
Write $\Delta^2 C(r)=C(r+2)-2C(r+1)+C(r)$ for the forward second difference, the change in the gain from one more visit. Its multiplier is $\lambda_{r+2,j}-2\lambda_{r+1,j}+\lambda_{rj}$.
Using this multiplier retains dependencies between consecutive values.

**CHECKED** These introductory baseline bounds use [four.out](four.out) for the last known visit count. The [full tables](tables.md) refine them with §§14 and 17. Single entries are rounded from fractions. Ranges have outward-rounded rational endpoints. The same method bounds the diagnostic $H$.

| Visits | $C$ | $\Delta^2 C$ | $H$ | $\Delta^2 H$ |
|---:|---:|---:|---:|---:|
| 0 | 0 | 1.75722166e-41 | 0 | 8.18676854e-41 |
| 1 | 4.06941582e-43 | 2.40803856e-40 | 4.06941582e-43 | 1.89608066e-39 |
| 2 | 1.83860997e-41 | 1.54078066e-39 | 8.26815686e-41 | 1.70771149e-38 |
| 3 | 2.77169114e-40 | 3.749087e-39 to 7.328005e-38 | 2.06103685e-39 | 4.354342e-38 to 1.130744e-37 |
| 4 | 2.07673279e-39 | 6.712981e-39 to 4.146454e-37 | 2.11165070e-38 | 7.940686e-38 to 4.873393e-37 |
| 5 | 7.625384e-39 to 7.715635e-38 |  | 8.371539e-38 to 1.532464e-37 |  |
| 6 | 1.988701e-38 to 5.668813e-37 |  | 2.257211e-37 to 7.727155e-37 |  |

## 7. Routing from the known terms

To average over addresses, we use the same disclosure law at each visit count under both policies. The routing parameters here are common comparison parameters for every row.

**DESIGN** The draft uses $N=2^{40}$ signatures, $h=45$ address bits, $b=9$ shared prefix bits, groups of $20$ and a final group of $16$.
Independent routing draws independent uniform addresses. Grouped routing fixes the groups in advance, draws a uniform prefix for each group independently and uses independent uniform suffixes. Let $R$ count earlier signatures at the independent target address. Both policies have mean $N2^{-h}=1/32$.
For policy $s$ equal to $i$ (independent) or $g$ (grouped), put $\pi_s(r)=\Pr_s[R=r]$ and $\sigma_s=\mathbb E_s[C(R)]$.

**PROVED** The [note, §3](../../../shared-certificate/second-difference/) gives nonnegative [weights](../../weights/) $w_r$ with

$$
\delta=\sigma_g-\sigma_i=\sum_r w_r\Delta^2 C(r).
$$

For completeness, let $G_i,G_g$ be the probability generating polynomials of $R$. Their difference vanishes to order at least two at one because both laws have unit mass and the same mean. Taking $w_r$ as the coefficient of $z^r$ in $(G_g-G_i)/(1-z)^2$ gives the identity on multiplying back.

These coefficients are the differences of expectations of $\max(0,r+1-R)$. Condition first on the target address. The resulting visit laws do not depend on which address it is. For a function $f$ with nonnegative second differences and fixed other visits $v_0$, the expectation of $f(v_0+\mathrm{Bin}(l,\theta))$ is convex in the success probability $\theta$.

Differentiating the binomial sum twice gives $l(l-1)$ times the expectation of the second difference with $l-2$ trials for $l\ge2$. The expectation is affine for smaller groups. Replacing the constant match probability in each group by the random probability conditional on its prefix keeps its mean fixed. Convexity therefore increases or preserves the expectation by Jensen’s inequality. Apply this to the displayed maximum, group by group.

When $\delta\ne0$, a share is one summand divided by $\delta$. It can be negative. The same identity applies to any common curve. Applied to the paper's bound curve, it gives the change of that bound alone. A pointwise ceiling does not order second differences ([note, §6](../../../shared-certificate/second-difference/)).

For example, take two signatures with one address bit and let them share that bit under grouping. The curves $(0,0,1)$ and $(0,1,1)$ are ordered at every visit count. Independent routing gives probabilities $(1/4,1/2,1/4)$ for zero, one and two visits. Grouping gives $(1/2,0,1/2)$. The changes are $1/4$ and $-1/4$, respectively.

**PROVED** A ceiling on the values still controls the *size* of the missing terms. Both $C(r+2)+C(r)$ and $2C(r+1)$ lie between zero and $2U(r+2)$ because $0\le C\le U$ and $U$ is nondecreasing. Subtracting these two numbers gives

$$
|\Delta^2 C(r)|\le 2U(r+2).
$$

Let $\widehat{\sigma}_i$ be the sum for independent coverage through visit four and $\widehat{\delta}$ the weighted change through index two. The latter uses precisely the known differences. Nonnegative probabilities and weights give

$$
\widehat{\sigma}_i=\sum_{r=0}^4\pi_i(r)C(r),\qquad
0\le\sigma_i-\widehat{\sigma}_i\le\sum_{r\ge5}\pi_i(r)U(r),
$$

$$
\widehat{\delta}=\sum_{r=0}^2w_r\Delta^2 C(r),\qquad
|\delta-\widehat{\delta}|\le\sum_{r\ge3}2w_r U(r+2).
$$

**PROVED** In the finite calculation we retain visits through $59$ and weights through $57$. Only beyond those limits do we use the general unit bound. Indeed, a coverage curve is nondecreasing by coupling histories and takes values in $[0,1]$. Its increments lie in $[0,1]$, so their difference has magnitude at most one. The same applies to $U$.

For $G_s(z)=\mathbb E_s[z^R]$, the [note, §4](../../../shared-certificate/second-difference/) bounds both omitted tails by $\max_s G_s(512)/512^{60}$. Here is an integer allowance for this particular routing. Let $p=2^{-h}$, $v=2^{b-h}$ and let $`c_*=20`$ denote the largest group size. For a group of size $`l\le c_*`$ the binomial expansion gives

$$
(1+511v)^l\le 1+\frac{511lv}{1-511c_*v}.
$$

For the weight tail, equal means give $`w_r=\mathbb E_g[(R-r-1)_+]-\mathbb E_i[(R-r-1)_+]`$, where the subscript $+$ takes the positive part. Summing for $r\ge58$ gives at most $\mathbb E_g[\binom{(R-58)_+}{2}]$. For $j\ge2$, $\binom j2\le512^{j-2}$ by induction. Thus this tail is at most $G_g(512)/512^{60}$. The ordinary probability tails follow by Markov’s inequality.

The group estimate follows by bounding $\binom lj$ by $l c_*^{j-1}$ for $j\ge1$ and summing the geometric series. Its ratio is less than one.
Mixing with the prefix-match probability $2^{-b}$ replaces $v$ by $p$ in the numerator on the right. The same upper bound works for independent addresses since $p\le v$. Multiply over the groups and use $1+x\le\exp(x)$ to get

```math
G_s(512)\le\exp\!\left(\frac{511Np}{1-511c_*v}\right)<3^{16},\qquad
\frac{3^{16}}{512^{60}}<2\times10^{-155}.
```

Substitution gives $511Np/(1-511c_*v)<16$ and $\exp(1)<3$.
Thus each finite remainder sum gets one additional allowance of $2\times10^{-155}$ for the original omitted terms.

**NUMERICAL** [baseline.py](baseline.py) evaluates the introductory row at 220 and 280 decimal digits. “Known terms” uses $\widehat{\sigma}_i$, $\widehat{\delta}$ and $\log_2(1+\widehat{\delta}/\widehat{\sigma}_i)$. The independent remainder is one-sided. The change remainder is two-sided. Since even the lower change is positive, the lower log endpoint uses the lower change divided by the upper independent coverage, then adds one and takes the base-two logarithm. The upper endpoint uses the opposite choices.

| Quantity | Known terms | Remainder allowance | Lower | Upper |
|---|---:|---:|---:|---:|
| Independent coverage | 2.24734066597372e-44 | 4.52816803529311e-47 | 2.24734066597371e-44 | 2.25186883400902e-44 |
| Change | 1.08025938156271e-52 | 8.09526328393649e-54 | 9.99306748723344e-53 | 1.16121201440208e-52 |
| Log ratio | 6.93479574550108e-9 | via endpoints | 6.40221519893989e-9 | 7.45447646471786e-9 |

The remainder inequalities are mathematical bounds. The displayed endpoints round outward from numerical evaluations. Agreement at two precisions checks stability and does not certify floating-point rounding.

## 8. Routing with active histories

We can narrow the intervals by counting all visits that miss the target in every coordinate. This uses the same four nonzero values of the curve. This section gives the numerical baseline. The certified intervals in [§14](#14-tighter-bounds-for-an-incomplete-curve) optimize the ratio directly.

**PROVED** Use the bounds of §6 at each retained visit count and each difference index. For independent coverage, sum the lower and upper endpoints with weights $\pi_i(r)$. For the change, sum the difference endpoints with weights $w_r$. Nonnegativity preserves both inequalities. Add the far-tail allowance to the upper independent sum and to both sides of the change interval as in §7.
For positive numerators, divide the smallest possible numerator by the largest possible positive change for the lower share, and reverse the choices for the upper share. The combined share in the [original comparison](#16-the-original-introductory-comparison) uses the single known numerator $\widehat{\delta}$.

**NUMERICAL** The tighter method gives the following smaller allowances for the known terms in §7. Both calculations use the same two precisions.

| Quantity | Known terms | Absolute remainder at most |
|---|---:|---:|
| Independent coverage | 2.24734066597372e-44 | 1.92976515259955e-47 |
| Change | 1.08025938156271e-52 | 1.62804379356353e-54 |

The partial column below has a different meaning. It retains experiments with at most four **active** histories even when more signatures visited the key. Algebraically, it sets all unknown $a_j$ to zero, then takes differences of that partial curve. The lower and upper columns allow every omitted coefficient and the routing tail. They apply to the full introductory joint curve.

| Quantity | Partial | Lower | Upper |
|---|---:|---:|---:|
| Independent coverage | 2.24752673505802e-44 | 2.24752673505802e-44 | 2.24927043112632e-44 |
| Change | 1.08106752500834e-52 | 1.08106752500833e-52 | 1.09653981949835e-52 |
| Log ratio | 6.93940912522398e-9 | 6.93402950514298e-9 | 7.03872630831055e-9 |
| Share 0 | 6.79276742902226e-1 | 6.69692075187008e-1 | 6.79276742902227e-1 |
| Share 1 | 2.90893259723880e-1 | 2.86788724622122e-1 | 2.90893259723881e-1 |
| Share 2 | 2.90824553129837e-2 | 2.86720987485491e-2 | 2.90824553129837e-2 |
| Share 3 | 7.37130945887238e-4 | 7.26729949161297e-4 | 1.44080356132717e-2 |

```text
NUMERICAL intro exact partial sigma_i error at most 1.743696068297e-47 change error at most 1.547229449001e-54
```

For comparison, the following intervals apply to $H$, with the very same accepted histories and only the target test dropped.

| Quantity for $H$ | Lower | Upper |
|---|---:|---:|
| Independent coverage | 6.24495775944423e-44 | 6.24670145551254e-44 |
| Change | 6.25527447160519e-52 | 6.27074676609521e-52 |
| Log ratio | 1.44467499826426e-8 | 1.44865274757287e-8 |
| Share 0 | 5.45589833009537e-1 | 5.46939338391820e-1 |
| Share 1 | 3.94875862520543e-1 | 3.95852579954710e-1 |
| Share 2 | 5.55697327550122e-2 | 5.57071833615076e-2 |
| Share 3 | 1.47596187553130e-3 | 3.84228611236211e-3 |

**NUMERICAL** On the complete curves the direct difference of expectations and the weighted sum agree within the truncation allowances. The truncation bound is below one part per million of both sums on each such row.
Here “Log” means $\log_2(\sigma_g/\sigma_i)$ for the indicated curve. Each paper bound row gives the change of the paper's bound.

| Row | Curve | $\sigma_i$ | Change | Log | Share 0 | Share 1 | Share 2 | Share 3 |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| note | exact | 2.26830e-4 | 8.68017e-14 | 5.52081e-10 | 9.67065e-1 | 3.26281e-2 | 3.05920e-4 | 9.05416e-7 |
| note | raw histories | 2.32899e-4 | 1.40926e-13 | 8.72967e-10 | 9.62434e-1 | 3.71597e-2 | 4.04298e-4 | 1.64141e-6 |
| note | paper bound | 2.64502e-4 | 4.19518e-13 | 2.28822e-9 | 9.68473e-1 | 3.14808e-2 | 4.85554e-5 | -2.21968e-6 |
| intro | raw histories | 6.22461e-44 | 6.23616e-52 | 1.44537e-8 | 5.46419e-1 | 3.94859e-1 | 5.55219e-2 | 3.10372e-3 |
| intro | paper bound | 7.36442e-44 | 7.84518e-52 | 1.53688e-8 | 5.25040e-1 | 4.10780e-1 | 6.05670e-2 | 3.50086e-3 |

**OPEN** Neither baseline method reaches one part per million for the introductory joint curve. In particular, histories that all match at least one bucket can still require an unknown higher-order count.

## 9. Published parameters and signs

A positive second difference means strict convexity at that index. A negative one means strict concavity. The two curves built from independent coordinates have a single transition, while the joint curve can be harder to classify.

**CITED** The first three columns below transcribe the BPORS+FP columns of Ren, Zhang and Yu. The introductory tuple comes from [§1.1, Table 1, PDF p. 4](https://eprint.iacr.org/2026/1328.pdf#page=4). That table gives no rate.
The short-signature and fast-signing rows come from [§5.1, Table 2, PDF p. 16](https://eprint.iacr.org/2026/1328.pdf#page=16). The limited-use rows come from [§5.2, Table 4, PDF p. 18](https://eprint.iacr.org/2026/1328.pdf#page=18).
[parameters.py](parameters.py) preserves the factors of the printed leaf counts. Table 1 states “For BPORS+FP, $(K, B, t, k, m_{\max}) = (4, 7, 132, 5, 87)$.” The captions describe Table 2 as “Parameters for replacing the bottom FORS component in the SPHINCS+ 3.1 rows” and Table 4 as “Parameters for replacing the bottom few-time component in the NIST SP 800-230 IPD limited-signature-use rows.”

Section 5.1, PDF p. 15, says “The row labels 128s, 192s, 256s denote the short-signature rows, and the labels 128f, 192f, 256f denote the fast-signing rows.” For the limited-use sets §5.2, PDF p. 17, specifies “where the suffix records the signing limit.”

**CHECKED** Every printed rate agrees with the rational count to the precision shown.
For the raw and paper bound columns, the second difference is positive from zero through the index shown and negative at every later index.
The last two columns give the baseline initial and final ranges for $C$ from §11. The further counts support the additional prefix test in §14. See [§18](#18-counts-and-reproduction) for its results.

| Row | $(K,B,t,k,m_{\max})$ | Printed rate | Computed rate | Last positive, raw | Last positive, paper bound | Exact positive through | Exact negative from |
|---|---|---:|---:|---:|---:|---:|---:|
| intro | (4, 7, 132, 5, 87) | none | 1.619949967e-5 | 10100 | 3568 | 64 | 30107 |
| 128s | (5, 6, 132, 4, 96) | 2.37e-5 | 2.368484947e-5 | 6317 | 2213 | 6 | 18061 |
| 128f | (8, 1, 128, 5, 151) | 4.39e-3 | 4.388388526e-3 | 185 | 54 | 0 | 444 |
| 192s | (6, 8, 128, 5, 141) | 7.10e-6 | 7.097435048e-6 | 22259 | 7297 | 23 | 33576 |
| 192f | (9, 3, 112, 5, 178) | 1.01e-3 | 1.008956120e-3 | 678 | 208 | 0 | 1005 |
| 256s | (7, 7, 280, 5, 194) | 3.66e-6 | 3.661872992e-6 | 25470 | 7627 | 9 | 47099 |
| 256f | (9, 3, 232, 5, 218) | 2.93e-4 | 2.931970055e-4 | 1409 | 403 | 0 | 2175 |
| 128-24 | (2, 13, 736, 7, 77) | 2.20e-8 | 2.203038054e-8 | 2270447 | 829672 | 2397 | 5718748 |
| 192-24 | (2, 13, 8704, 8, 134) | 1.20e-8 | 1.201561529e-8 | 24709058 | 8662364 | 2397 | 45569121 |
| 256-24 | (3, 13, 3456, 8, 185) | 1.29e-8 | 1.291251554e-8 | 11245058 | 3475480 | 1597 | 17878153 |

**OPEN** The last two columns leave a gap. The additional exact initial differences in [tables.md](tables.md) can certify individual signs inside that gap. The location and uniqueness of the transition for the accepted curves remain open.

## 10. Why the raw and bound curves turn once

It suffices to find two consecutive second differences with opposite strict signs if the successive gains form a log-concave sequence. This section proves that property for the raw and paper bound curves used here.

**DESIGN** Write $g_r$ for a one-coordinate probability in the raw calculation or the one-coordinate term in the paper's bound. The corresponding curve is $g_r^K$. Throughout this argument $D>1$.
A nonnegative sequence is log-concave if its positive support is an interval and each interior term squared is at least the product of its two neighbors. Equivalently, on that support its successive ratios are nonincreasing.

### 10.1. Raw child openings

Consider only histories that matched the target bucket. The probability of completing the target on the next match depends on the number of leaves still missing.

**PROVED** Fix a target subset and assume $t\ge 2k$, as in all rows here. Given $u$ missing leaves, a uniform child opening leaves $v$ of them missing with probability

$$
\mathcal P_{uv}=\binom uv\binom{t-u}{k-u+v}\big/\binom tk,\qquad 0\le v\le u\le k.
$$

Choose which leaves stay missing and fill the remaining slots from outside the missing set. Denote this transition matrix by $\mathcal P$. All entries on and below the diagonal are positive. On the common support of successive rows,

$$
\frac{\mathcal P_{u+1,v}}{\mathcal P_{uv}}=\frac{u+1}{u+1-v}\frac{k-u+v}{t-u}
$$

is nondecreasing in $v$. The additional entry is to the right. Multiplying adjacent ratios on their common support shows that all ordered two-row, two-column minors are nonnegative. If a factor of the subtracted product is zero the inequality is automatic.

Write $x\preceq y$ for nonnegative row vectors satisfying $x_i y_j\ge x_j y_i$ for $i<j$. Then $x\mathcal P\preceq y\mathcal P$. Indeed the difference at columns $a<b$ is

$$
\sum_{i<j}(x_i y_j-x_j y_i)(\mathcal P_{ia}\mathcal P_{jb}-\mathcal P_{ib}\mathcal P_{ja})\ge0.
$$

Let $x_m$ be the law of the missing count after $m$ matches. Since $x_0$ is concentrated at $k$, we have $x_1\preceq x_0$. Induction gives $x_{m+1}\preceq x_m$.
Multiplication of both vectors by common nonnegative component weights preserves the order. For a nondecreasing function $\varphi$ and nonzero vectors $x\preceq y$, the normalized average under $y$ is at least the one under $x$. After clearing the two total masses, the difference is

$$
\sum_{i<j}(x_i y_j-x_j y_i)(\varphi(j)-\varphi(i))\ge0.
$$

Set $f_0=0$ and $f_u=\mathcal P_{u0}$ for $u>0$. The probability of first completion on the next match is $d_m=x_m f$. These gains are positive since one may stay at $k$ and then finish. For $u>0$,

$$
\frac{(\mathcal P f)_u}{f_u}=\sum_{v>0}\frac{\mathcal P_{uv}}{\mathcal P_{u0}}f_v
$$

is nondecreasing in $u$ by the minor inequalities. At zero both $f$ and $\mathcal P f$ vanish. Thus $d_{m+1}/d_m$ averages this increasing function with weights $x_m(u)f_u$. The order just proved makes the averages nonincreasing in $m$, proving log-concavity.

### 10.2. Bucket thinning and the outer power

The bound has a different child calculation. Once its gains are checked, the same argument handles both curves.

**CHECKED** For the paper bound take $d_m=\alpha(m+1)-\alpha(m)$. [shape.py](shape.py) checks positivity and every log-concavity inequality on the finite positive support for each parameter set, including the last clipped increment before the constant tail.

**PROVED** Let $\rho=1/D$. Adding a visit gives the one-coordinate increment $`e_r=g_{r+1}-g_r=\rho\,\mathbb E[d_{X_r}]`$.
Its successive ratio is $1-\rho$ plus $\rho$ times the average of $d_{m+1}/d_m$ with weights $\Pr[X_r=m]d_m$ on the positive support. A last ratio to zero is allowed.
Successive binomial rows increase in the order $\preceq$ because their ratio on the common support is $(1-\rho)(r+1)/(r+1-m)$, increasing in $m$, with new mass to the right. The function being averaged is nonincreasing. By §10.1 the averages are nonincreasing, so $e_r$ is log-concave.

All $e_r$ are positive at finite $r$ since $D>1$ and $d_0>0$. Since $g_0=0$, the ratio $g_r/e_r=\sum_{j=1}^r e_{r-j}/e_r$ increases. Each summand is a product of reciprocals of successive ratios and cannot decrease, and a new positive summand is added. Thus $g_{r+1}/g_r=1+e_r/g_r$ decreases for $r\ge1$.
Factor the gain after taking the outer power as

$$
g_{r+1}^K-g_r^K=e_r S_r,\qquad
S_r=\sum_{j=0}^{K-1}g_r^j g_{r+1}^{K-1-j}.
$$

For $r\ge1$, put $z=g_{r+1}/g_r$. Log-concavity gives $g_{r-1}\le g_r/z$ and $g_{r+2}\le z g_{r+1}$.
Termwise this gives $S_{r-1}\le z^{1-K}S_r$ and $S_{r+1}\le z^{K-1}S_r$. Multiplying proves $S_{r-1}S_{r+1}\le S_r^2$. The product $e_r S_r$ is therefore log-concave.
The ratio of consecutive gains can pass through one only once, possibly with an equality interval. Adjacent strict opposite signs rule out that interval.

### 10.3. Locating each transition

The large indices in the published rows make it costly to form all the rational powers in full. Integer intervals suffice to decide their signs.

**PROVED** For the bound, factor the probability of zero matches from the binomial expectation of $1-\alpha(X_r)$. The summand vanishes when $km\ge t$, so

$$
1-g_r=\left(\frac{D-1}{D}\right)^r
\sum_{m=0}^{\min(r,\lfloor(t-1)/k\rfloor)}
\binom rm\frac{1-\alpha(m)}{(D-1)^m}.
$$

**CHECKED** [shape.py](shape.py) brackets each transition and bisects. Repeated squaring uses a common integer grid, rounding down at the lower endpoint and up at the upper endpoint at every multiplication. Nonnegative factors preserve the inequalities. For the complement above the grid is refined before multiplication by the exact sum. For raw coverage, each signed coefficient in §2 chooses endpoints according to its sign. The outer power is increasing on nonnegative endpoints.
The code accepts a sign only when strict integer inequalities separate the sum of the outer terms from twice the middle term, and it checks both adjacent indices. The [tables](tables.md) give the last positive indices.

## 11. Signs with accepted histories

The global size test couples coordinates, so the preceding power argument is unavailable. On small controls the whole sequence of signs follows from the signed counts. On published rows we give separate sufficient tests at each end.

### 11.1. Complete controls

After clearing denominators, a single negative term eventually determines the sign.

**PROVED** Group the terms of §3 by the avoiding count $\nu$, writing $b_\nu$ for their signed target count. The second difference has the sign of

$$
\sum_{\nu<L} b_\nu(L-\nu)^2\nu^r.
$$

Indeed the common denominator is $n^K L^{r+2}$ and the term with $\nu=L$ cancels. Every avoiding count is at least $(D-1)^K A>0$ because a history may miss all target labels. Thus the largest remaining base, when present, is positive. Suppose its coefficient is negative and its term outweighs all positive terms together. Divide by its power. Every positive term then decreases or stays zero as $r$ grows. The sufficient inequality persists forever.

**CHECKED** The code tests dominance on each complete accepted control and evaluates all earlier signs exactly. The [record](selfcheck.out) includes the first index where this test succeeds.

### 11.2. An initial convex range

Two accepted histories can supply more accepted encodings than the ones they disclosed. Counting just one extra possibility can already imply strict convexity.

**PROVED** For the published rows there are at least two coordinates. Two independent histories coincide with probability $1/L$, so the expected number of distinct original encodings is $2-1/L$. A raw target is uniform over $|\Omega|$ encodings, so the contribution of exact copies is $(2-1/L)/|\Omega|$. Each copy passes. Dividing by $C(2)$ gives the share of joint coverage due to copies. The small experiment of §5 counts this event directly.

When the two histories' labels differ in both of the first two coordinates, swap their first coordinates, including the subsets. Both mixed candidates differ from both originals and are covered. Their combined cost is unchanged, so at least one passes. This label event has probability $(1-1/D)^2$.
Divide the resulting expected count by $|\Omega|$ to bound $C(2)$ below. Since $a_1=1/|\Omega|$ and $C(2)=2qa_1+a_2$, this gives

$$
a_2/a_1\ge 2(1-q)+(1-1/D)^2-1/L=:B_2.
$$

Set $x=(1-q)/q$. By applying Pascal's identity twice to §6, the multiplier of $a_j$ in $\Delta^2 C(r)$ is

$$
\lambda_{r,j-2}-2(1-q)\lambda_{r,j-1}+(1-q)^2\lambda_{rj}.
$$

For $j\ge3$ and $rx\le1$ the first term covers the negative term, since $\lambda_{r,j-1}/\lambda_{r,j-2}\le r/(2q)$ when the denominator is positive. Otherwise both terms vanish.
For $j=2$ the multiplier divided by $q^r$ is $\psi_r=1-2rx+\binom r2 x^2$. For $j=1$ it is $(1-q)(rx-2)$. The constant coefficient contributes nothing because $a_0=0$.
Thus $rx\le1$, $\psi_r\ge0$ and $\psi_r B_2+(1-q)(rx-2)>0$ certify strict convexity at that index.

**CHECKED** For the introductory row the bounds from §6 give a longer prefix. Each lower endpoint through the reported index is strictly positive by rational arithmetic, for both $C$ and $H$.

### 11.3. An eventual concave range

Late in the experiment, the event that two extra histories would each suffice alone can outweigh the event that both are necessary. To compare them we need only single-leaf and pair inclusion probabilities.

**PROVED** Fix an accepted target with $`s_*=Kk`$ required leaves. Let $`p_i`$ be the probability an accepted history supplies requirement $`i`$, including its label.
Let $`\ell`$ and $`u_*`$ be lower and upper bounds on these probabilities, and $v_*$ an upper bound on hitting two distinct required leaves in the same coordinate.
For marks $S$ of size one or two the relevant extrema come from

$$
\frac{[\le T]F_S P^{K-1}}{D A}.
$$

The numerator counts subset tuples containing the marks. Division by $A$ conditions on acceptance and the factor $1/D$ imposes the label.
The probability that a history hits $j$ while missing $i\ne j$ is at least $\eta=\min(\ell-v_*,\ell(1-1/D))$. In one coordinate subtract the pair probability. In different coordinates the label for $i$ independently fails to match with probability $1-1/D$, even given a hit on $j$.

Let $m_i=(1-p_i)^r$ be the probability of missing $i$ after $r$ histories. In one history the probability of missing both is at most $1-p_i-\eta\le(1-p_i)(1-\eta)$. Independence over histories therefore bounds the probability of missing both by $m_i(1-\eta)^r$.

Use the [two-addition identity, note §2](../../../shared-certificate/second-difference/). Indeed, take the indicator after both additions, subtract each indicator after one and add the original indicator. The result is one when both additions are necessary together, minus one when each suffices alone for an initially uncovered target, and zero otherwise. By a union bound, the chance that exactly $i$ is missing is at least $`m_i[1-(s_*-1)(1-\eta)^r]`$. Then the two new histories each suffice alone with probability $`p_i^2`$.
If both are necessary together, some ordered pair of missing requirements must be supplied by the respective additions. For each pair this probability is at most $`m_i(1-\eta)^r p_i p_j`$.
Sum the positive contributions over ordered pairs, subtract the lower bound for the negative contributions, and use $`p_j/p_i\le u_*/\ell`$. This bounds the conditional second difference above by

```math
\sum_i m_i p_i^2\left[(s_*-1)(1+u_*/\ell)(1-\eta)^r-1\right].
```

When $\eta>0$ a strictly negative bracket stays negative. The terms $m_i p_i^2$ are positive since $\ell>0$ and $p_i\le1/D<1$. Rejected targets contribute zero, and the acceptance rate is positive, so averaging preserves strict negativity.

**CHECKED** For the published rows [shape.py](shape.py) checks $\eta>0$ and rounds the power upward before testing the strict inequality. Neither endpoint of a certified range is claimed to be optimal.

## 12. Reproduction and data

The regular run recomputes the tables from live calculations and the long counts listed in [§18](#18-counts-and-reproduction). It tests parts of each saved calculation. Each exact joint probability beyond one visit has a separate `r=… exact …` record line for the [workload comparison](../../workloads/). The run checks that these lines form the full stated prefix.

**DESIGN** With Python 3.9 or later and assertions enabled, run `python3 -B check.py` for [selfcheck.out](selfcheck.out). The options `--summary` and `--tables` print [summary.json](summary.json) and [tables.md](tables.md).
Run `python3 -B check.py --verify` to recompute all three, check every quoted record line and compare the numerical statements and rows on both pages. The expected final line is `OK. The record and the page match the run.`

The summary gives an accepted comparison object for each published row alongside the baseline objects. Its fields `through` and `through_H` give the last exact visits. The arrays `C_bounds`, `H_bounds`, `second_C_bounds` and `second_H_bounds` start at index zero. A single string gives an exact rational number. A pair gives outward-rounded decimal bounds. Routing bounds include the omitted tail. A complete object's coverage and differences are rounded from fractions. Its status reflects numerical routing.
For the object marked `partial`, the values count at most four active histories. The `intervals` fields describe the full quantities. The fields `remainder_bound` and `change_remainder_bound` cover independent coverage and the change, respectively. The separate calculation from exact terms alone is in §7.

**CHECKED** The small experiments check the tree recurrence against explicit leaf positions and sibling paths, the signed counts against unions, and the interpolation calculation against enumerated cost arrays and complete encodings. Enumerating small address assignments checks the routing weights and both ceiling allowances.
For [four.out](four.out), the regular run compares the summed one-coordinate count with raw coverage, recomputes the minimum-cost cell and a mixed polynomial evaluation by summing over marks, and checks the two final fractions against the experiment denominator and coverage inequalities. These tests cover only part of the long calculation.

## 13. General contractions and large trees

Each coefficient of $Q_r$ counts covered local experiments by the costs of the histories and target. In particular all coefficients are nonnegative, even though one way of finding them uses signed terms. Two arrangements of this count cover different tree sizes.

**PROVED** In [contraction.py](contraction.py) the history interpolation of §4 works at any coordinate count. For each multiset of evaluation points, include its multinomial number of orderings. The integrand and the weights are symmetric in the histories. Start at $r!$ for $r$ histories. Each repeat of a point divides the running multiplicity by its new repetition count, so a run of length $s$ divides it by $s!$.

After the histories have been evaluated, let $v$ be the remaining polynomial in the target variable, with the minimum cost removed. Write $e=T-Ka_{\min}$ and $d=K(\deg P-a_{\min})$. The two results at these points are

$$
[\le e]v^K,\qquad v(1)^K.
$$

To find the former, split the power into two nearly equal factors. For every degree of one factor multiply its coefficient by the cumulative sum of the other through the remaining allowance. This pairs each admissible pair of degrees once. When the upper tail is shorter, reverse the full coefficient array of $v$, including zero endpoints.

Then subtract the cumulative sum through $d-e-1$ of its power from $v(1)^K$. Reversing replaces a total degree $j$ by $d-j$. Neither calculation assumes positive coefficients after interpolation.

For a cube the code can sum over sorted indices $i\le j\le l$ with $i+j+l\le e$. The largest index ranges from $j$ to $e-i-j$ within the array, so its coefficient sum is a prefix difference. When $i=j$, the multiplicity is one for $l=j$ and three otherwise. When $i<j$, it is three for $l=j$ and six otherwise. These are exactly the permutation counts. The ninth power uses the same calculation on the truncated cube. Removing terms above the cap before cubing cannot affect the answer.

Divide both weighted sums by $(d!)^r n^K L^r$ as in §§3–4.

**PROVED** [contraction.py](contraction.py) uses smaller evaluation arguments. Replace a monomial of degree $j$ in one history by $X^j Y^{d-j}$ after taking the coordinate power. Equivalently use degree $d/K$ per coordinate before the power. Choose $d+1$ primitive integer pairs $(u_i,v_i)$ representing distinct rational directions, including $(1,0)$. The basis form at direction $i$ is

$$
\prod_{j\ne i}\frac{v_j X-u_j Y}{v_j u_i-u_j v_i}.
$$

It has the prescribed unit value and vanishes on the other directions. A homogeneous form vanishing there is zero. Indeed vanishing at infinity removes its highest power of $X$, leaving a polynomial at $Y=1$ of degree below $d$ with $d$ distinct roots. Sum the coefficients through the cap in $X$ in each basis form, scale all weights by the least common denominator and replace $d!$ in the normalization by this scale. Testing every monomial checks the signs and the scaling.

**PROVED** For two visits [orbits.py](orbits.py) can instead stream representatives of marked sets without keeping the root list. An orbit consists of all sets related by interchanges of equal child trees. Recursively enumerate pairs of child orbits with the requested total number of marks.

At equal children enumerate unordered pairs, multiplying the product of the multiplicities by two for distinct orbits. For identical orbits the product already counts all ordered pairs of representatives. Unequal children use ordered pairs. Subtrees with the same leaf count have the same left-filled shape.

An automorphism either preserves or exchanges the root children and restricts to isomorphisms within them. Induction thus gives each orbit exactly once. The code checks both the number of orbits and the sum of their multiplicities at each mark count.

Carry $F_S$ and $V_S$ of §3 at every feasible subset size up to $k$. With both labels matching, add the outer product of the two copies of $V_S$ to each target cost, weighted by its coefficient of $F_S$, the orbit size and the inclusion-exclusion sign. Equal target polynomials can share a sum of outer products. At $k$ marks the containing polynomial is just a monomial. Finally add the single-match terms of §4. This gives the same $Q_2$ as the interpolation method starts with.

**PROVED** The packed products are exact substitutions of a power of two for a formal variable. During tree construction, the base exceeds the largest $\binom{t}{j}$ for $0\le j\le k$. Each nonnegative coefficient at any subtree counts a subfamily of choices of that size. During outer-product accumulation a wider base exceeds $n^2\binom{2k}{k}$.

There are at most $n^2$ history pairs and their union offers at most $\binom{2k}{k}$ target choices. This bound applies after cancellation, before adding the one-match terms. Intermediate signed fields may be larger. Evaluation at the chosen base still preserves sums and scalar products exactly because the integer accumulator is never rounded or unpacked during cancellation.

Whole-field shifts remove only entries of a nonnegative input vector after multiplying by its orbit size, which is at most $\binom{t}{m}\le n$ for $m$ marks because $m\le k\le t/2$. The largest digit after that multiplication is at most $n^2$. The two-visit code groups consecutive indices into blocks and retains some entries below the diagonal until decoding.

They too are complete ordered counts after cancellation. The final coefficients are nonnegative and strictly below the base, so decoding them gives the integer counts. History exchange supplies the other triangle.

The avoidance arrays omit the unavoidable leading zero coefficients for each subtree size and selected count. Each join shifts by the two removed minimum costs plus the local charge less the new removed minimum. This is nonnegative by minimality. At the root no minimum is removed until after the join.

For $K=2$ [orbits.py](orbits.py) performs the global contraction by cumulative sums along all three cost axes. Summing a line replaces each cell by the sum through its index. After all axes the result counts the whole box below the index. For each first coordinate, look up the box allowed to the second coordinate after subtracting each first cost. A negative allowance gives zero. Dropping the target test sets that allowance to the largest index. The normalization is unchanged.

**PROVED** [orbits.py](orbits.py) uses the same stream for three visits at two coordinates. In this case include the nonmatching terms in every history vector, using $J_S$ from §3. For sorted first and second history indices $i\le j$, accumulate the third history vector starting at index $j$.

Each update multiplies that suffix by the two scalar entries, the signed orbit size and the relevant target coefficient. This is exactly the corresponding portion of $Q_3$. The field base now exceeds $(Dn)^3\binom{3k}{k}$. Indeed, each labelled history triple can supply at most that binomial number of distinct targets.

As in the two-visit calculation, the shifted input is nonnegative with every field at most $n(Dn)$ and hence below the base, and only the final sum is decoded. Permuting the three history indices restores the array. For the two coordinates, take prefix sums along all four axes, then pair complementary boxes. Summing only sorted triples with their permutation counts gives the full answer because the complementary boxes have the same symmetry.

## 14. Tighter bounds for an incomplete curve

**PROVED** Two refinements to §6 require only the single-child size distribution. First, a success with all histories active stays a success if an independent active history is appended. Conditional on the target, the new label event has probability $1-q$ and is independent of the earlier successes. Thus $a_{j+1}\ge(1-q)a_j$. Second, consider label assignments in which every coordinate matches exactly one history and every history is used. On these assignments the covered target is forced, so the capacity bound for coverage is exact. For the joint curve we still need its cost.

For $s$ coordinates assigned to a particular history, let $E_s$ record their combined cost while imposing the full budget on that history. Its coefficient at cost $i$ is

```math
[z^i] E_s=([z^i]P^s)\,([\le T-i]P^{K-s}).
```

The two factors count the assigned and remaining choices separately. Sum the products of these polynomials over all assignments onto $j$ histories, choosing each next block of $s$ from the coordinates remaining. Let $W_j$ be this sum and $b_j$ the number of such assignments. The total joint mass and capacity mass of these label patterns are respectively

$$
\frac{(D-1)^{(j-1)K}}{D^{jK}n^K}
\left(\frac{[\le T]W_j}{A^j},\ b_j\right).
$$

Each assignment fixes the matches and leaves $D-1$ choices at every other label. Histories are independent conditional on those labels. Exactly one of the $n^K$ target subset tuples is covered. These facts prove the formula. [patterns.py](patterns.py) uses the first mass as a lower bound and subtracts the difference between the two masses from $u_j$ for the upper bound. For $H$ the masses coincide. This refinement applies only to unknown active counts. When it and the extension rule apply to the same mass, use the larger lower bound. Adding the two could count an outcome twice.

**PROVED** [enclose.py](enclose.py) also keeps the same unknown active mass in both routed sums. Use the retained indices from §7. Put

$$
I_j=\sum_{r=j}^{59}\pi_i(r)\lambda_{rj},\qquad
D_j=\sum_{r=j}^{59}(\pi_g(r)-\pi_i(r))\lambda_{rj}.
$$

Reordering §6 gives the retained independent mean and change as the dot products of these two rows with the same active masses. The omitted independent sum is between zero and the tail allowance in §7. The omitted change is a difference of two sums each in that range, so one allowance in either direction suffices. No ordering of second differences is needed.

For each group, mix a point mass at zero with the binomial law on the suffixes, with match probability $2^{-b}$ for the latter component. Setting $b=0$ gives independent routing. Multiply group polynomials by repeated squaring, retaining only degrees below $60$. Higher nonnegative degrees cannot return to this range. On a grid of step $10^{-190}$, round every retained coefficient down for the lower product and up for the upper product. All factors are nonnegative. Use opposite endpoints in a subtraction. Round the transformed rows and the active intervals outward on the same grid. These operations give rational enclosures by induction. The code checks a strictly positive lower bound for the change before taking ratios.

All active masses are nonnegative. Since the lower change and lower independent mean are strictly positive over the entire box, increasing the numerator increases the ratio and increasing the denominator decreases it. For the lower ratio of change to independent mean, use the lower change coefficients and upper mean coefficients, including the unfavorable tails. For the upper ratio reverse these choices. At fixed coefficients each problem has the form

$$
\frac{\gamma+\sum_j d_j x_j}{\sum_j i_j x_j},\qquad i_j>0,\quad l_j\le x_j\le u'_j.
$$

Here $x_j$ ranges over an active interval, and a constant denominator correction can be included as a fixed coordinate. The minimum occurs at a corner obtained by starting at all lower endpoints and raising a prefix in increasing order of $d_j/i_j$. Indeed, subtract the minimum times the denominator from the numerator.

The resulting linear form has minimum zero, so choose the upper endpoint exactly where its coefficient is negative. Ties can use either endpoint. The maximum uses decreasing order. Checking these prefixes retains the common unknowns even when the separately bounded sums span many orders of magnitude.

The code also checks the answer without the ordering argument. If the proposed optimum is $z$, the extremum of $\gamma+\sum_j(d_j-zi_j)x_j$ in the same direction must equal zero. Each term is linear, so this test picks the corresponding endpoint for each coefficient separately. This checks that the resulting ratio is attained in the common box.

Finally for $0<x<1$, integrating $1-t\le1/(1+t)\le1-t+t^2$ gives lower and upper limits $x-x^2/2$ and $x-x^2/2+x^3/3$ for $\ln(1+x)$. Integrating the geometric series for $2/(1-t^2)$ from zero through $1/3$ gives $\ln 2$. Sum its first $25$ terms and bound the remaining positive tail by $9/8$ times the first omitted term, since successive ratios are below $1/9$. Dividing opposite endpoints gives rational bounds in bits. The [tables](tables.md) round them outward.

**PROVED** The same active intervals yield bounds for each second difference using its multiplier in §6. Combine the three coefficients first and take the favorable or unfavorable endpoint just once for each unknown. For a positive ratio of bounded quantities we divide opposite endpoints. For $r\ge1$, a copy of the first history shows $H(r)>0$. For $C/H$ we may also cap the upper endpoint at one. For $C/(\tau_{\rm glob}H)$ divide the resulting bounds by the exact pass rate.

### 14.1. A longer test for positive second differences

**PROVED** The extra active counts also give a finite test for a convex prefix. Use $x=(1-q)/q$ as in §11.2 and put binomial coefficients outside their index range equal to zero. Divide the second difference in §6 by $q^{r+2}$. The result is

$$
\sum_{j=1}^{r+2} q^{-j}a_j
\left(\binom r{j-2}-2x\binom r{j-1}+x^2\binom rj\right).
$$

For a cutoff $m_0\ge2$, discard all $j>m_0$ if $r+2\le m_0$ or $2rx\le m_0$. In the first case the discarded sum is empty. In the second it is nonnegative. Indeed $(j-1)\binom r{j-1}=(r-j+2)\binom r{j-2}$, and $j-1\ge m_0$ in the discarded range, so the first term in parentheses covers the negative term. All active masses are nonnegative.

Take the lower endpoint of each retained active mass for a positive multiplier and the upper endpoint for a negative one. Strict positivity of the sum certifies the sign. The same argument applies to $H$. The [inventory](#18-counts-and-reproduction) uses $m_0=8$ and stops at the first uncertified index. [shape.py](shape.py) clears denominators before scanning the indices. Failure to certify a positive sign says nothing about a change of sign.

## 15. Counting positional choices on the widest tree

Two accepted histories can choose overlapping subsets of a child. The number of target subsets available from the union depends on the overlap size. This gives a smaller exact calculation when the target test is dropped. It also limits the error made by counting positions for the target.

For the positional comparison assume $2k\le t$. The ceiling then credits a double match with exactly $\binom{2k}k$ choices before dividing by $n$. If $2k>t$, a count of positions would exceed that capacity and the excess subtraction below would need to change.

**PROVED** Let $E$ and $G$ be the two history subsets when both labels match in a coordinate. For $a$ from zero to $k$, count pairs containing a common marked $a$-set $S$, retaining the two history costs. Their polynomial is $\sum_{|S|=a} F_S(y_1)F_S(y_2)$. In a pair of overlap size $l$ this gives multiplicity $\binom la$. The identity

$$
\binom{2k-l}{k}
=\sum_{a=0}^k (-1)^a\binom la\binom{2k-a}{k-a}
$$

follows by excluding one redundant copy of each shared leaf among the $2k$ labelled positions. It therefore gives the exact number of covered targets for the pair. Restore the one-match terms from §4 and apply the two history caps. This computes $H(2)$. The code evaluates one axis by the interpolation in §4 and caps the remaining univariate power directly. This also gives an independent count of $H(2)$ for the other limited-use rows.

**PROVED** The overlap calculation in [projection.py](projection.py) needs only containing polynomials. A nonempty marked set has a frontier of empty sibling subtrees, exactly the authentication nodes for the marks. Every extra selected leaf must occur inside one of them. When $j>0$ additional leaves enter such a subtree, its old contribution of one node is replaced by the cost of those leaves there.

Thus to count fillings by the number of extra leaves and cost, use a factor with constant term one and coefficient $z^{j-1}P_{u,j}(z)$ at extra count $j$, where $P_{u,j}$ counts $j$-subsets by cost on its $u$ leaves. The shift adds one per extra leaf to keep exponents nonnegative. Multiply the factors through extra count $k-a$, then add the original cost of $S$ and subtract $k-a$ in the exponent.

This gives $F_S$. The recursion merges equal cost and filling arrays with their multiplicities. When both children have marks their frontiers concatenate. When only one does, add the opposite subtree to its frontier. With no marks the containing polynomial is $P$. With $k$ marks each containing polynomial is a monomial, and $P$ gives the multiplicity at each cost. Fields wider than the number of extra choices suffice for the packed products by the argument of §13.

**PROVED** For a two-match coordinate choose $a$ of the first history's positions and $k-a$ of the second's. The projected counts needed for each piece are already available. For example, a piece of cost $c$ and first-history cost $i$ occurs

$$
\sum_{|S|=a,\ |\mathrm{Oct}(S)|=c}[z^i]F_S(z)
$$

times. Multiply the two histograms since the histories are independent before capping. For a positional choice that yields $k$ distinct leaves, let $d'$ be the cost of the second piece. If one piece is empty, the target cost is $c+d'$. Otherwise it lies in

$$
[\max(a_{\min},c-(k-a),d'-a),\ \min(a_{\max},c+d'-2)],
$$

where $a_{\min},a_{\max}$ are the minimum and maximum child costs at size $k$. To see this, a nonempty opening of $j$ leaves has cost equal to its number of active internal nodes minus $j-1$. Indeed its branching nodes number $j-1$ and the other active internal nodes are precisely the charged ones.

Adding a leaf loses at most one unit of cost. For two nonempty pieces the internal-node sets share at least the root, giving the upper endpoint. Impossible positional choices need no valid cost. For a genuine representative, projecting either estimate into $[a_{\min},a_{\max}]$ preserves its direction because the true cost belongs to this interval. Invalid choices can be placed anywhere in this range and are charged to the excess.

Use the smaller costs to get an upper bound after applying the target budget. Every covered passing target has at least one positional representation counted there. For the lower bound use the larger costs, then subtract $U(2)-H(2)$. Indeed, with all target costs ignored the positional mass is exactly $U(2)$, as $2k\le t$.

Designate one representative of each genuine target. Only the excess mass can consist of invalid choices or additional copies, and any designated representative passing the more expensive test gives a true success. This argument applies to the full tuple, without assuming independence after the history tests. Intersect the resulting interval with §14, removing the contribution from inactive histories when bounding the active coefficient.

**PROVED** [projection.py](projection.py) makes two improvements. First fix the two local history costs and consider just the two-match case. Restore the single matches at their known costs after both improvements. At each threshold, clip the upper cumulative count to the exact number of genuine targets in this cost pair.

Subtract the entire local excess from the lower cumulative count and clip at zero. Both resulting cumulative histograms have the correct total. Replacing any coordinate by a larger cumulative histogram increases the count through the global budget, since for every choice elsewhere it increases the count through the remaining allowance. Apply this successively on each side, then sum over the permitted history costs.

More explicitly, at a fixed history-cost pair let $E_{\rm excess}$ be the number of positional choices minus the number of genuine targets. Let $F_{\rm dear}$ and $F_{\rm cheap}$ be the two positional cumulative counts and let $G_{\rm total}$ count all genuine targets at the pair. For the true cumulative count $F_{\rm true}$ we have

$$
\max(0,F_{\rm dear}-E_{\rm excess})\ \le\ F_{\rm true}\ \le\ \min(G_{\rm total},F_{\rm cheap}).
$$

Each inequality holds at every threshold. Take differences of these nondecreasing endpoints to obtain two nonnegative arrays. For fixed costs in the other coordinates, their contributions are cumulative counts at one remaining threshold. This proves the replacement for the product of coordinates even after restricting each history's total cost.

Second, a large saving from combining pieces requires shared internal nodes. When both pieces are nonempty, the actual cost of a genuine representative is $c+d'-1$ minus the number of shared internal nodes. The root is shared. We can count some additional shared nodes exactly.

**PROVED** Record the subtrees that each piece meets at depth $d_0$ below the root. Use $d_0=2$ on the published rows and reduce it if the tree has a shallower leaf. In the top $d_0$ joins of the frontier recursion, keep the children ordered and concatenate their occupancy masks. Below this cut only emptiness matters. The masks determine the occupied ancestors at every level through $d_0$. For a valid choice the two pieces cannot share a leaf. Thus their common occupied nodes at these levels are internal.

If there are $s'$ such nodes excluding the root, use $c+d'-2-s'$ as the expensive estimate before clipping. It is exact when the masks are disjoint, since no deeper node can be shared. To combine the cost histograms for two masks, multiply their polynomials and shift by the known saving. The code first adds a constant to every shift to make it nonnegative and removes that constant after unpacking.

The field bound in §13 still suffices, since at most $n^2\binom{2k}{k}$ positional choices occur. Removing powers of two from factors and restoring them in their product is exact. For the cheap estimate, a threshold $u\ge a_{\min}$ permits costs $c\le u+k-a$ and $d'\le u+a$. Multiply the two cumulative counts. Empty pieces use their exact cost throughout.

For an integer depth $b_0>d_0$, subtract from the expensive estimate a further

$$
\sum_{l=d_0+1}^{b_0-1}\min(2^l,a,k-a)
$$

and clip at the minimum child cost. Call this the adjusted cost. Each summand bounds the number of shared nodes at that level. Therefore any excess of the adjusted cost over the true cost is at most the number of shared nodes at depths at least $b_0$. The implementation clips the expensive estimate before subtracting this allowance.

Upper clipping can only decrease the excess. Lower clipping, before or after subtraction, cannot give positive excess over a genuine cost. Single-piece choices and disjoint masks need no adjustment.

For an internal node $v$ and history cost $i$, let $J_v(i)$ count history subsets of cost $i$ with a distinguished selected leaf below $v$. This is obtained by the §3 join with the distinguished leaf confined to that subtree. For two history costs $i,j$, an upper bound on the sum of shared-node counts at depth $l$ is

$$
\binom{2k-2}{k-2}\sum_{v\text{ at depth }l} J_v(i)J_v(j).
$$

Each shared node admits at least one cross pair of chosen positions. Distinguish that pair, then choose the other positions freely. Only double matches contribute. Once every subtree at a level is perfect, its distinguished counts divide equally between its children by symmetry. Thus the next sum of products is at most half the previous sum.

At a cut containing both leaves and internal nodes, including the leaves in the bound at that level is conservative. At the next level they contribute zero. The code finds the first layer consisting of perfect subtrees, allowing any depth needed by the tree. Sum the earlier levels and bound the perfect-subtree tail by a geometric series, rounding up to get an allowance $Z$ for the aggregate saving below the cut.

If $F_*(t')$ counts adjusted costs at most $t'$, the count of real targets through $t'$ is at most

$$
\left\lfloor\frac{Z+\sum_{l=0}^{s-1}F_*(t'+l)}s\right\rfloor
\quad(s\ge1).
$$

Indeed each designated passing target with adjusted cost $u$ contributes at least $s-\min(s,\max(0,u-t'))$ to the sum, and its saving covers the deficit. Take the minimum of these upper bounds and the earlier upper count. On the published rows the checks use cuts from the next depth through depth four and powers of two through thirty-two for $s$ whenever the whole window fits.

Every fixed-length window sum is nondecreasing in the threshold. Raising the threshold can remove eligible windows but cannot add one, so the minimum also remains nondecreasing. The preceding coordinate replacement argument therefore still applies.

### 15.1. An independent check on the history effect

**PROVED** A short alternating sum already constrains $H(2)$ without the frontier calculation. Label both occurrences of each shared leaf, and require the positional target to omit the second occurrence. For each history pair, consider all forbidden positions across the two coordinates together. A single match gives a forced target with no forbidden positions. A double match gives the exclusions at the start of §15.

For a positional target using $d'$ forbidden positions, truncate inclusion and exclusion after order $e'$. Its weight is one if $d'=0$, and otherwise $(-1)^{e'}\binom{d'-1}{e'}$ by Pascal’s identity. This is a lower bound at odd order and an upper bound at even order. Sum over targets and accepted histories. To combine the coordinates, retain only pairs of orders whose sum is at most $e'$. The two history budgets are applied to the product as in §13. [projection.py](projection.py) obtains the containing polynomials by forcing marked leaves directly in the original tree recursion.

**CHECKED** At 192-24 the first two corrections put the ratio of $H(2)$ to unrestricted coverage in 9.999728247e-1–9.999970658e-1. The exact ratio rounds to 9.999969576e-1. The [record](selfcheck.out) gives the fractions. On the small trees the alternating bounds are compared with exhaustive unions.

### 15.2. Three and four active histories on two coordinates

**PROVED** In the two limited-use rows with $K=2$, keep the patterns with at most two matches per coordinate. Consider only positive match counts, since otherwise the capacity is zero. For three active histories the two counts are one and two with no shared history, or two and two with one shared history.

For four active histories they are two and two with no shared history. Each class has six assignments. In the first class choose the singleton coordinate and its history. In the second choose the shared history and order the other two. In the third choose the first coordinate’s pair. The respective numbers of misses are three, two and four.

For each matching history of local cost $i$ used in only this coordinate, multiply by $[\le T-i]P$ and sum over $i$. This counts its unconstrained subset in the other coordinate subject to acceptance. A single match forces equality with the target. For a double match use the exact cost array from §13 or the two bounding arrays from §15, with both one-match terms removed.

If a history is shared, keep its cost index in both arrays until the coordinates are paired. Sum through the target budget and through any shared history budget by prefix sums. With $j$ active histories and $m'$ misses, multiply by $6(D-1)^{m'}/(n^2 L^j)$. Dropping the target cap gives the exact covered mass on these patterns even for the bounding arrays, since their totals agree at each history cost pair.

The cumulative ordering from §15 is preserved by all these sums. This class gives a lower mass on its own. In the upper bound replace its capacity contribution by its upper mass. Intersect with other bounds on the same active count. [projection.py](projection.py) performs these contractions. It compares them with an enumeration of ordered accepted histories on the small tree, merging equal unions and match counts.

## 16. The original introductory comparison

The table retains the introductory comparison using the active-history bounds of §8. The tighter intervals in [the full tables](tables.md) also use §14.

**CHECKED** The first four visit columns, ratios and initial second differences use exact fractions. “Through” refers to the baseline in §§6–11. Section 18 gives longer positive prefixes for the accepted curves.

**NUMERICAL** The last two columns report the log ratio and share of the change from indices zero through two under the reference routing at both precisions of §7.

| Curve or ratio | $r=1$ | $r=2$ | $r=3$ | $r=4$ | $\Delta^2$ at 0 | Through | $\log_2(\sigma_g/\sigma_i)$ | Share 0–2 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Exact $C$ | 4.069416e-43 | 1.838610e-41 | 2.771691e-40 | 2.076733e-39 | 1.757222e-41 | 64 | 6.9340e-9–7.0388e-9 | 0.98515–0.99926 |
| Target test dropped $H$ | 4.069416e-43 | 8.268157e-41 | 2.061037e-39 | 2.111651e-38 | 8.186769e-41 | 64 | 1.4446e-8–1.4487e-8 | 0.99603–0.99850 |
| Raw $C_{\rm raw}$ | 4.069416e-43 | 8.235382e-41 | 2.049841e-39 | 2.098564e-38 | 8.153994e-41 | 10100 | 1.44537e-8 | 0.996800 |
| Paper bound $U$ | 4.069416e-43 | 9.937892e-41 | 2.666035e-39 | 2.851874e-38 | 9.856503e-41 | 3568 | 1.53688e-8 | 0.996387 |
| $C/C_{\rm raw}$ | 1.000000 | 0.223257 | 0.135215 | 0.098960 |  |  |  |  |
| $H/C_{\rm raw}$ | 1.000000 | 1.003980 | 1.005462 | 1.006236 |  |  |  |  |
| $C/U$ | 1.000000 | 0.185010 | 0.103963 | 0.072820 |  |  |  |  |
| $C/H$ | 1.000000 | 0.222372 | 0.134480 | 0.098346 |  |  |  |  |
| $\tau_{\rm glob}H$ | 6.592250e-48 | 1.339400e-45 | 3.338777e-44 | 3.420768e-43 |  |  |  |  |
| $C/(\tau_{\rm glob}H)$ | 61730.30 | 13727.12 | 8301.52 | 6070.95 |  |  |  |  |

## 17. More active histories at the introductory parameters

Even an active history may matter in only one coordinate. Its budget then couples no two target coordinates and can be applied before the coordinates are combined.

**PROVED** Fix the matching labels of each of $j$ active histories. Let $s$ histories match only a particular coordinate. For marks $S$ in that coordinate, the number of ways for one such history to avoid them is $v_S=[\le T] V_S P^{K-1}$, with all labels fixed. Suppose another $d'$ histories match this coordinate and also match elsewhere. The local factor for this label pattern is

$$
\sum_S (-1)^{|S|}F_S(x)v_S^s\prod_{i=1}^{d'}V_S(y_i).
$$

This is §4 with the single-coordinate histories already summed under their own budgets. The variables $y_i$ refer to the same histories wherever they recur. Each such history matching $b'$ coordinates also needs $P(y_i)^{K-b'}$ for its other openings. Multiply all factors and apply each remaining budget as before. Set $x=1$ for $H$.

For an ordered matrix of matches multiply by $(D-1)$ for each miss, and divide by $n^K L^j$. Indeed each miss can use any other label and each match fixes the label. On the same matrix the capacity contribution uses the product of §2's $\alpha$ values times the label probability alone. For any disjoint family of matrices we may add its joint mass to a lower bound starting at zero, and subtract its capacity mass less its joint mass from the ceiling. Use the larger of this lower bound and the extension bound of §14. The diagnostic works the same way.

**DESIGN** [patterns.py](patterns.py) sums the cases with only single-coordinate histories by grouping identical coordinate counts. The same module also allows exactly one history matching several coordinates, choosing its matched coordinates and grouping the remaining counts separately inside and outside that set. In both cases multiply by the number of assignments of the remaining labelled histories, the corresponding multinomial coefficient. These classes are disjoint. When $j=K$ and each history matches once, coverage requires one match per coordinate. This is the same class as in §14 and is counted only once.

**PROVED** [networks.py](networks.py) takes a further disjoint class. It requires at least two histories matching several coordinates. Make them vertices. Each coordinate, after its single-coordinate histories are removed, has zero, one or two incident vertices. For zero the factor is a scalar at fixed $x$.

For one it is a vector at that vertex. For two it is a matrix on an edge joining distinct vertices. Keep match matrices in which every component has at most one cycle, allowing parallel edges. Each vertex occupies at least two coordinates and there are at most $2K$ incidences, so there can be at most $K$ such vertices. The preliminary mask filter discards a column as soon as its third incidence appears. Ignore other matrices of matches in this refinement and retain their capacity ceiling.

To sum a tree, eliminate a vertex with only one edge to the rest. Multiply its incident vectors, including messages already received and its unmatched-coordinate factors. For each cost on the remaining edge sum through the remaining budget, then multiply by the edge matrix to pass a vector to the next vertex.

This is ordinary finite summation conditional on the one shared index. At an isolated vertex take the full capped sum. A tree component is thereby exhausted. In a connected component with exactly one cycle, removing pendant trees leaves a connected graph with equal numbers of edges and vertices and minimum degree two.

The sum of degrees is twice its edge count, so every remaining vertex has degree two. The remainder is one cycle. At a cycle vertex the remaining allowance subtracts both edge costs. Its matrix therefore has an entry for each pair of costs, computed by the same cumulative sum. The trace of the alternating product of vertex and edge matrices sums over every consistent choice of the cycle indices exactly once, including a cycle of two edges.

At fixed target evaluation, the history budgets of distinct components are disjoint. Multiply their totals and apply the target budget by §4 interpolation. Enumeration uses multisets of nonempty match masks with their multinomial multiplicities. A component description keeps the incident singleton counts, the attached trees and the cyclic order of successive edge factors.

Relabelling histories or rotating a cycle preserves the finite sum. Thus equal descriptions can be merged by adding multiplicities. The local matrices are symmetric in their two history costs, so the implementation fills one triangle and reflects it.

**CHECKED** The [tables](tables.md) give the resulting two-sided bounds for visits five and six, including contributions from inactive histories. Only the introductory row uses all three refinements. The other rows with small subsets use the first when it applies. The exact curve is never extrapolated.

## 18. Counts and reproduction

**CHECKED** The exact columns give the last visit count with an exact value. The positive columns give the last second-difference index in the prefix certified by §14.1. The next column identifies the calculation at two visits. The last identifies the inputs retained from longer runs. At 256-24 the regular check recomputes $H(2)$ by the overlap formula even though the saved run also contains that fraction.

| Set | Exact $C$ through | Exact $H$ through | $C(3)$ | Positive $C$ through | Positive $H$ through | Two visits | Saved input |
|---|---:|---:|---:|---:|---:|---|---|
| intro | 4 | 4 | 2.7716911e-40 | 125 | 125 | Direct leaves and interpolation | Fourth visit |
| 128s | 3 | 3 | 5.8334733e-42 | 48 | 48 | Orbits and interpolation | None |
| 128f | 3 | 3 | 1.2010117e-48 | 1 | 1 | Orbits and interpolation | Third visit |
| 192s | 3 | 3 | 6.9802624e-62 | 168 | 168 | Orbits and interpolation | Third visit |
| 192f | 3 | 3 | 7.7858759e-65 | 1 | 1 | Orbits and interpolation | Third visit |
| 256s | 3 | 3 | 7.6509112e-81 | 51 | 52 | Orbits and interpolation | Third visit |
| 256f | 3 | 3 | 4.7549860e-79 | 1 | 1 | Orbits and interpolation | Third visit |
| 128-24 | 3 | 3 | 2.2000651e-40 | 9823 | 11330 | Orbits and complementary boxes | Third visit |
| 192-24 | 1 | 2 | 2.1796372e-61–7.7483529e-61 | 8275 | 11327 | Positional bounds and exact overlap | None |
| 256-24 | 2 | 2 | 4.7932745e-82–5.1327491e-81 | 3480 | 3493 | Orbits and exact overlap | Second visit for $C$ |

**DESIGN** [calculations.py](calculations.py) runs the small controls and introductory comparison. [published.py](published.py) combines counts and bounds for each row. [enclose.py](enclose.py) encloses the reference sums and their ratio. [routing.py](routing.py) is a local copy of the [shared module](../../routing.py) used for the numerical baseline.

In the regular run, [contraction.py](contraction.py) uses a grid of rational directions for three histories at intro and 128s. The longer three-visit runs use an integer grid at 192s, rational directions at 128f, 192f, 256s and 256f, and the orbit stream with two complementary coordinates at 128-24. At 256-24 the two-visit calculation uses the orbit stream and an integer grid. The four-visit calculation uses the integer grid.

**CHECKED** For every saved calculation in [counts.py](counts.py), the regular run recomputes the minimum-cost cell, checks the total against unrestricted coverage, checks divisibility by the two reduced denominators and checks the probability ordering. The minimum-cost recursion splits the histories and target only along cost-minimizing child choices.

This suffices because at a fixed split the two child costs add, with a fixed charge for a single active child. At a leaf, one target bit requires at least one matching history bit. Nonmatching histories contribute their own minimum-cost counts and have $D-1$ label choices. The sum over the number of matching histories includes the binomial choice of their positions. The fourth-visit check in §12 instead obtains the minimum cell and a mixed evaluation directly from the signed marks.

**CHECKED** The small controls include complete enumeration of the cost array, comparisons between both interpolation grids and direct unions, the positional bounds at every history cost pair, and exhaustive label patterns on small trees for the partial counts. At the introductory parameters the two-visit orbit array agrees in every cell with the marked-set recursion.

All three limited-use rows also have a separate count of $H(2)$ by the overlap identity. For the grid with rational directions the monomial tests also hold at the large degrees used by the long runs. The positional calculation is also compared with exact counts on a 33-leaf tree, which reaches perfect subtrees only after five levels. Small address laws are checked against all address assignments. The ratio calculation is tested by listing the points in a small integer box.

**DESIGN** To regenerate one entry, run the indicated command. It prints the three original record lines and exits with an error on a mismatch. [counts.out](counts.out) holds one three-line block per set, in the order below. The introductory [four.out](four.out) also carries a mixed evaluation on its first line. Each block gives an uncapped one-coordinate total and minimum cell, then the two normalized probabilities. A matching probe does not establish the final numerator. Only the separate command repeats the full count.

**NUMERICAL** These are approximate reported times for the individual calculations. The regular check computes 128s at three visits directly. The remaining counts together would exceed its time budget.

| Set | Visits | Regeneration command | Reported time |
|---|---:|---|---:|
| 256-24 | 2 | `python3 -B counts.py 256-24` | 18 min 23 s |
| 128f | 3 | `python3 -B counts.py 128f` | 2 min 18 s |
| 192s | 3 | `python3 -B counts.py 192s` | 85 s |
| 192f | 3 | `python3 -B counts.py 192f` | 4 min 31 s |
| 256s | 3 | `python3 -B counts.py 256s` | 12 min 2 s |
| 256f | 3 | `python3 -B counts.py 256f` | 22 min 23 s |
| 128-24 | 3 | `python3 -B counts.py 128-24` | 2 min 41 s |
| intro | 4 | `python3 -B counts.py intro` | about 6 min |

**CHECKED** The final group of marks is also the largest in each limited-use row. The counts below give the number of orbits for each mark count, starting at zero. They follow from the ordered or unordered child pairs in §13.

```text
CHECKED 128-24 orbit counts by number of marks 1 5 44 248 1532 8189 43730 219377
CHECKED 192-24 orbit counts by number of marks 1 5 62 465 4049 30793 237746 1750529 12738324
CHECKED 256-24 orbit counts by number of marks 1 5 54 362 2767 18466 124782 802172 5092948
```

**OPEN** The tree method for the widest row still has to accumulate two history cost axes for every marked-set class. A third history adds another axis and increases the cost per class. The exact three-visit sum was feasible for 128-24. On the other two limited-use trees the three-visit results remain intervals.

The separate overlap calculation can discard the target cost, which is why it determines $H(2)$ even when $C(2)$ is an interval. At the introductory parameters, the dense calculation in §4 grows too large at the fifth visit. The network sums leave out matrices with too many incident histories or cycles. The uncounted cases retain a capacity allowance, even when their label probability is small.
