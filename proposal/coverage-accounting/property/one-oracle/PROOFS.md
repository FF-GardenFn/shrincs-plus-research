# Proofs and finite checks

Use the [game and notation](README.md#the-game) of the main page. The host sees at most one selected cell per request. A selected digest can be supplied for free in §§1–6. A guessed output may be a rejected signing input. All probability upper bounds can be capped at one.

## 1. Hidden trials

**PROVED** Fix the entire table and the requested message. Suppose $v>0$ keys pass the slot's tests. For each eligible key the probability of being the first hit on draw $i$ is $(1-v/K)^{i-1}/K$. Summing over $i$ gives $1/v$. A cap of $\ell$ draws gives failure probability $(1-v/K)^\ell$ and the same uniform choice conditional on success. When $v=0$ the request loses. A fresh independent uniform permutation per request also gives a uniform eligible key conditional on success, by symmetry, even with a fixed cutoff. This conclusion need not hold for a permutation continued across requests.

Call the label of a cell its **category**. There is one category per passing prefix and one for encoding failure. A leader chooses a passing prefix proportionally to its count. A follower requires one particular passing category. Given the category, choose a uniform cell in it. A cutoff can be implemented by testing for failure first using the eligible count. For an upper bound we can also drop the cutoff, coupling on the same keys until exhaustion. Every capped win then persists.

The sampling rule is exact conditional on the table. Since future decisions see no hidden draws, applying it at each request preserves the joint law of the observable transcript and table. This is why a guessed private rejection can be handled without assigning it a fresh digest. We have summed out the hidden trials, including those that might have read that very cell.

**PROVED** Prepare $N+q+1$ independent row count vectors. On first mention of a message by either party, including the output, give it the next unused vector. Assign categories by uniform permutations within rows given these counts. This construction has the original law because the choice of a new message has no access to its unused row. Conditional on the categories, passing cells have independent **marks**. A mark is the uniform address suffix together with the independent encoding conditioned on acceptance. Failed cells use their own conditional distribution.

Call the counts good if every passing category of every prepared row has count in $[L,K\rho(1+\eta)]$. We condition on the prepared counts, leaving the assignment of rows to message names adaptive. For $\rho=1$ all counts are good. Otherwise each individual passing count is binomial of mean $K\rho$. The following two tails and a union bound over the prepared rows and $B$ prefixes give $\delta$ from the [private bound](README.md#private-trials).

For a binomial variable $Z$ of mean $\mu$, independence and $1+y\le e^y$ give $\mathbb E[e^{wZ}]\le\exp(\mu(e^w-1))$ for real $w$. For relative deviation $0<\epsilon<1$, apply Markov's inequality with $w=\log(1+\epsilon)$ above the mean and $w=\log(1-\epsilon)$ below it. In the latter case smaller values of $Z$ give larger exponentials. The negative log bounds divided by $\mu$ are respectively

```math
\int_0^\epsilon\log(1+y)\,dy\ge\epsilon^2/2-\epsilon^3/6\ge\epsilon^2/3,\qquad
\int_0^\epsilon-\log(1-y)\,dy\ge\epsilon^2/2.
```

Differentiation gives $\log(1+y)\ge y-y^2/2$ and $-\log(1-y)\ge y$ on the integration interval. Here $\log$ is natural. For $y\ge0$, $e^{-y}\le 2^{-\lfloor y\rfloor}$.

**PROVED** Fix good counts and a target prefix in advance. Expose cells only when selected or read publicly, including the final guess. Unexposed categories remain uniformly arranged conditional on exposed cells. To see the induction for a signing call, first choose the category. If its count is $v$ and $v_0$ of these cells have already been exposed, each such cell has probability $1/v$. With probability $(v-v_0)/v$ choose a uniform unexposed key and give it this category. A specified newly selected key has the same likelihood in every compatible arrangement, since the probability of selecting it given the entire arrangement is $1/v$ whenever eligible. Public reads simply reveal the next requested label. Exposing a mark imposes no new constraint on unused labels. This also covers repeated messages.

Three estimates hold conditional on the past.

* A **first exposure** by a public call or guess has probability at most $\theta$ of passing with the fixed prefix. At least $\max(1,K-N-q)$ cells remain when a new cell is read. At most $K\rho(1+\eta)$ have the desired label. A repeated read uses its old value and needs no new probability estimate.
* The next leader matches the prefix with probability at most $\lambda$. Its numerator is at most $K\rho(1+\eta)$ and its denominator at least $BL$. Without cutoffs the opposite bounds give match probability at least $s(1-\eta)/(1+\eta)$.
* After choosing a matching category, any specified earlier public cell is picked with probability at most $1/L$ in this slot. In a different row or category it has probability zero. This estimate uses separate fresh randomness for the key choice, also for a leader.

## 2. Which public answers can help?

**PROVED** Fix one of the $q$ public positions or the final guess and keep the prefix fixed. Count it as a possible target only if it first exposes a cell. A winning public repeat is counted at its first exposure. A pair first exposed by selection is excluded. Hidden trials have already been integrated out.

Prepare independent uniform random numbers on $[0,1]$ for each public position, the final guess and each group. For a new public exposure draw the required category event by comparing its number with the conditional probability in §1. The event implies that the number is at most $\theta$. Call the latter event a public flag. Likewise a matching leader implies a group flag of probability $\lambda$. Use separate coins for all remaining choices, in particular the within-category key draws.

Prepare independent marks for each potential public position, the final guess and every planned signing slot. Use its mark if the position first exposes a cell of the fixed category. A return to an exposed cell uses the original mark. Generate other categories separately. Repetition, failure and stopping can leave some randomness unused.

Keep all slots in flagged groups, requested or not. Given the group flags, let $m$ be the number of retained slots and let $F(m)$ be the probability that an independent passing target mark is covered by $m$ independent slot marks. A supplier still needs the same suffix as the target. A cell first exposed publicly and subsequently selected is called a donor. On a win the target itself is never a donor.

Fix the preassigned flag uniforms and potential marks. Do not fix the realized transcript. For a prescription of $j$ distinct public positions into $j$ different specified slots, consider the event that each slot selects the cell first exposed at its prescribed public position. At a required slot, if it runs, the specified cell must already be known or the prescription fails. Its identity is determined by then. Even with the arrays fixed, conditional on the past and the chosen category the fresh key lottery succeeds with probability at most $1/L$. Applying conditional expectation in chronological order bounds the prescription by $L^{-j}$. The host may use earlier key choices to decide which message to sign or whether to run a later slot. Those decisions precede its fresh lottery.

For a win, choose one slot where each distinct donor of this category was selected. Start from the $m$ slot marks and replace the marks at those slots with the respective donors. Every actual contribution is present. A cell first exposed in a signing slot keeps that original position, and duplicates add nothing. Choose an inclusion-minimal subset of replacements that still covers, restoring the original marks elsewhere. Each retained position is **essential** in the resulting list. If deleting it left coverage, putting its original mark back would also leave coverage by monotonicity. This contradicts minimality.

Every essential position belongs to every witness, so at most $d$ positions are essential. For each fixed assignment of marks from distinct other public positions to distinct slots, the resulting list and target have the independent mark law before imposing the key selections. The list is exchangeable. For $0\le j\le\min(m,d)$ the probability of coverage with all $j$ specified positions essential is at most

$$
F(m)\frac{(d)_j}{(m)_j}.
$$

Indeed sum the indicators over all ordered choices of $j$ distinct positions. On coverage their sum equals the falling factorial of the number of essential positions. The ratio for $j=0$ is one, including at $m=0$. We use the witness hypothesis on lists of up to $N$ entries, including these auxiliary lists.

There are at most $\binom qj$ sets of other public positions. For each set in a fixed order there are $(m)_j$ assignments. The donor and target flags have probability $\theta^{j+1}$ independently of the marks. Apply the conditional key bound first and then average the indicator of the necessary mark and flag events. Given the group flags, the sum for this target position and prefix is at most

$$
\theta F(m)\sum_{j=0}^{\min(m,d,q)}\binom qj(d)_j(\theta/L)^j
\le\theta F(m)D_d(q,\theta/L).
$$

The identity $\binom qj(d)_j=\binom dj(q)_j$ gives the polynomial. The inequality $(q)_j\le q^j$ gives the power bound in the statement. The exchangeability argument applies to each fixed assignment separately. It says nothing about exchangeability after conditioning on a win.

## 3. Counting and stopping

**PROVED** Let $f(\nu)$ average $F(m)$ when each group is retained independently with probability $\nu$. Then $\sigma_\pi=\alpha f(s)$. An independent raw target passes with probability $\alpha$. Given its prefix, reference groups match independently with probability $s$. Conditioning a fresh trial on the separate address and encoding tests gives the common mark law. Earlier failures use other independent draws.

Independently keep each group flagged at rate $\lambda$ with probability $s/\lambda$. Given coverage before thinning, choose a witness by a fixed rule before drawing the thinning coins. At most $d$ groups supply it. Its survival probability is at least $(s/\lambda)^d$. Consequently $f(\lambda)\le(\lambda/s)^d f(s)$. Sum §2 over $B$ prefixes and $q+1$ positions and use $B\theta/\alpha=\theta/\rho$. Different prefixes may use different couplings since we only add probabilities. Charge the bad-count event once outside the sum. This proves the [private bound](README.md#private-trials).

An early answer is tested against all potential slots, without conditioning on when the host stops. Committing messages in advance and releasing a complete group together only restrict this host. Moving a follower to another group after a preview would change the set of slots attached to a leader flag.

**PROVED** There are two useful refinements. A public target has at most $q-1$ other public positions that can become donors. The final guess can never be a donor. In the main bound replace $(q+1)D_d(q,z)$ at $z=\theta/L$ by

$$
D_d(q,z)+qD_d(q-1,z),
$$

omitting the second term when $q=0$. Also, for any counts, even bad ones, take $\theta=\lambda=L=1$ and omit $\delta$ in this upper bound. The public category and leader match probabilities are at most one and a category used successfully has at least one cell. An empty eligible set loses. Thus the same proof applies conditional on every count vector. One can take the smaller of the resulting bounds. The unit choices are only for this upper bound.

**PROVED** For comparison with the [actual mean](../README.md#a-classical-counting-bound), suppose all $N$ slots are requested barring failure, with independent private draws and no cutoffs. Let $\bar\sigma$ be the mean coverage of an independent raw target conditional on successful completion in this real game. Completion has positive probability since all cells in the prepared rows could pass with the same prefix. Set $\xi=\max(0,1-(N+q)/L)$. Then

$$
\bar\sigma\ge(1-\delta)
\left(\frac{1-\eta}{1+\eta}\xi\right)^d\sigma_\pi.
$$

On good counts completion is certain. Condition on target passage and fix its prefix. Use the same independent group uniforms at thresholds $s$ and $s(1-\eta)/(1+\eta)$. The first threshold gives reference matches. The second independently thins those matches and forces real matches by §1. In each matching slot at most $N+q$ exposed cells can be eligible. Use a separate uniform to decide first whether the selected key is unexposed. A value at most $\xi$ forces a new cell and hence the independent slot mark.

A reference witness needs at most $d$ retained groups and $d$ new slots. The two stages preserve it with probability at least the displayed power, taking an empty product as one. Average over target prefixes and multiply by $\alpha$. The probability of good counts is at least $1-\delta$. Dividing the joint lower bound by the probability of completion can only increase it. When positive, the multiplier allows substitution of $\bar\sigma$ divided by that multiplier for $\sigma_\pi$ in the upper bound.

**PROVED** For a stopped or capped execution write $P$ for the probability that all requests made succeed. Since a win implies success, divide the unconditional win bound by $P$ for a conditional upper bound when $P>0$. For unlimited private loops $P\ge1-\delta$. With replacement and at least $\ell$ trials allowed per request, each draw succeeds with probability at least $L/K$ on good rows, even conditional on the table. Multiply the successive conditional bounds, counting skipped slots as certain successes, to get

$$
P\ge(1-\delta)\big[1-(1-L/K)^\ell\big]^N.
$$

For public pruning as in §4, suppose the same $\ell$ distinct initial counters are available on every request. It suffices that all prepared rows have a pass in that range. Their independence before assignment gives

$$
P\ge\big[1-(1-\alpha)^\ell\big]^{N+q+1}.
$$

**CHECKED** A stopped mean can be too small even for disjoint rows. Use one public query and one possible signature with two public counters. Of four equiprobable symbols only one passes and opens a single common value. Request the signature on another message only if the public answer passes. Output the public pair. Without a request there is no coverage. Of $64$ equiprobable triples, $7$ win and $55$ avoid failure. The win probability is $7/64$, or $7/55$ given successful signing. The conditional mean raw coverage of the stopped history is $7/220$. Doubling it gives only $7/110$. The full reference mean is $1/4$.

## 4. Public counters

**PROVED** Use the [counter experiment](README.md#public-counters). A message $x$ fixes the representative and a key $u$ is a counter. A raw digest comprises a complete trial. The signer stops at the first passing encoding. The target need only pass at the supplied cell and meet the usual freshness and coverage tests.

Assign an independent raw digest on every first evaluation. Repeated inputs read the same table. Reserve one raw draw per public position and one for a new final output. Within each signing slot, generate the pass bits of new evaluations first and use independent conditional draws for their contents. There is at most one newly evaluated passing cell in a slot. Use an independent preassigned accepted digest for it. This samples the random table exactly, since a new cell always has the raw law and the decision to read it precedes its evaluation.

A pair first evaluated by the signer either fails the verifier or is selected. Every winner therefore has a first evaluation among the public positions or the final output. Fix one such position and reserve its independent draw as target. On a win the actual disclosures are contained in a pool consisting of the $N$ preassigned accepted digests and all passes among the other raw draws. Indeed a reused signing pass came either from a signing slot or from a public position other than the target. Duplicates do not matter. Pad unused positions independently. The potential pool is independent of the fixed target draw before any condition on the transcript.

Let $X_j$ count the passes among $j$ independent raw draws and put $S_j=\mathbb E[\sigma_i(N+X_j)]$. Given the pass indicators, passing entries are independent accepted digests. The probability that a fixed target draw passes and is covered by such a pool is $S_j$. For the final draw take $j=q$. For a public position take $j=q-1$, since the final guess cannot be a supplier. Monotonicity and a union bound give

$$
\Pr[\mathrm{win}]\le S_q+qS_{q-1}\le(q+1)S_q.
$$

Omit the middle term $qS_{q-1}$ at $q=0$. This proves the main formula with $X=X_q$. The proof also works for private keys with only the encoding test.

**PROVED** If the verifier can accept some signing rejections, impose a total trial cap $T$. Require both a fixed verifier test on the raw target and a fixed eligibility predicate on raw suppliers containing every selectable digest. Extend the monotone rule to the enlarged eligible sets. Make a single independent stream in order of first evaluation, padded to $q+T+1$ entries. Use any one entry as target and give coverage every eligible entry among the others. A fresh pair was never selected, so this pool contains all actual suppliers on a win. If $V(n)$ denotes the resulting probability for one independent target and $n$ raw potential suppliers, the union bound gives $(q+T+1)V(q+T)$. Add the probability of exceeding the cap if it was imposed only for the analysis. For pure prefix selection with FORS, $V(n)=\sigma_i(n)$.

## 5. Charging every trial

**CITED** [Barbosa et al., ePrint 2024/910, §2, Figure 2, PDF p. 5](../QUOTES.md#itsr) give these instructions for the key-returning ITSR oracle.

```text
k ←$ U(K)
T ← T || (k, x)
return k
```

Their $k$ is our key $u$, their $K$ is our key space $\mathcal K$ and their $T$ is the transcript. We read the coverage test as inclusion, following [§4, PDF p. 16](../QUOTES.md#the-m-fors-reduction), “the set CM(m′c , i′ ) is contained in the union of the analogous sets for the key/message pairs corresponding to the issued signature queries.”

**PROVED** Consider private independent uniform key draws with replacement for prefix-only FORS. In our shared random-oracle model, simulate the selector by requesting a uniform ITSR key for the current message on every trial, even for repeated messages. Query $H$ at the returned pair. Forward the first selection and answer public calls with the same $H$. Abort before exceeding a total trial cap $T\ge1$. This is exact through the cap and uses at most $T$ uniform requests and $q+T$ digest calls.

A winning output that was never tried gives a win in ordinary ITSR. Its selected suppliers belong to the larger union and the pair is still fresh. For this branch, §§1–3 give $(q+T+1)D_k(q+T,1/K)\sigma_i(T)$ for key-only requests. A stronger uniform game can return the digest with each key, leaving only $q$ public calls. Neither argument gives ordinary ITSR freshness for a tried pair.

**CHECKED** Take three distinct signing messages, a group of two followed by a singleton, two keys, one address bit used as prefix and one tree with two leaves. Without public queries, output key zero of the follower. Consider the event that the first follower draw is zero, this cell misses the leader prefix, key one matches it and the singleton has exactly the digest of the missed cell. With unlimited retries the follower eventually selects key one on this event. The event has probability $1/32$. The output is covered and fresh in the selected game but already in the simulation's trial list.

**PROVED** The first three conditions each cost a factor $1/2$ and the independent singleton matches a fixed digest with probability $1/4$. To complete by a total cap $T\ge4$, reserve the two leader draws and the first follower miss. Key one must appear among at most $T-3$ more follower draws. Thus the event completed by the cap has probability $(1-2^{-(T-3)})/32$.

**CHECKED** At $T=4$ this gives $1/64$ by enumeration of all six cells and the four key draws.

**PROVED** Repair the simulation by bounding a relaxed uniform game. Allow an output on a tried pair and delete **every copy of that pair** from the trial disclosures before checking inclusion. Every win simulated through the cap survives, since none of its selected suppliers is that pair. Give the simulator both key and digest on each uniform request. The relaxed game satisfies

$$
\Pr[\mathrm{win}]\le
(q+1)D_k(q,1/K)\sigma_i(T)
+T D_k(q,1/K)\sigma_i(T-1).
$$

Assign independent potential raw digests to each public position, the final guess and the $T$ trial slots. Use each only on first evaluation. Classify the winning pair by that first evaluation.

* For a public position or the final guess, keep all $T$ potential slot marks. Ignore every later selection of the target itself. Its slots can retain their independent padding. The other donors and the fresh suppliers are counted by §2 with $\theta=\lambda=1$ and $L=K$.
* For a trial position $i$, its potential mark is the target. Omit slot $i$ and ignore every later return to that pair, including public reads of it as a possible source of donors. The other $T-1$ slot marks and all $q$ public marks are independent of that potential target. Do not condition on $i$ actually being the first evaluation. For each fixed donor prescription the chronological argument of §2 still gives $K^{-j}$ for $j$ prescribed choices, even before $i$. Being the first evaluation of the target at $i$ is a further restriction on the event being bounded. Apply the same essential-position count with $T-1$ slots and sum over $i$.

Public positions and the final guess give the first summand and the trial cases give the second. By monotonicity $\sigma_i(T-1)\le\sigma_i(T)$. Add the probability of exceeding $T$ without conditioning on the realized trial count. This proves the [comparison bound](README.md#reference-comparison). For pure private size pruning one could simulate with uniform requests and retain only passing entries in a filtered union. Rejections then fail the verifier. Independent uniform requests do not in general reproduce a fixed counter order.

## 6. Reference calculation

**PROVED** Let $J$ be the number of groups, $c_j$ the size of group $j$ and $f_0=N-J$ the number of followers. For prefix selection alone, a leader costs one draw. A follower with fresh digests has mean $1/s$ by the geometric tail sum. The ideal full-quota mean is $T_0=J+f_0/s$.

On good prepared rows each actual follower draw succeeds with probability at least $s(1-\eta)$, even conditional on the rows and the past, by fresh key randomness. Couple from below with independent Bernoulli draws at this rate. Exceeding $T$ implies fewer than $f_0$ such successes among the first $T-J$ follower draws. Otherwise all followers would be finished and the leaders would fit. Pad unused draws independently. Stopping early cannot cause excess. For $\mu=(T-J)s(1-\eta)>f_0>0$ the lower tail in §1 gives

$$
\Pr[\text{more than }T\text{ trials}]
\le\delta+2^{-\lfloor(\mu-f_0)^2/(2\mu)\rfloor}.
$$

If $f_0=0$ the tail vanishes for $T\ge J$. Even with unbounded retries a request uses only one message row.

**CHECKED** There are $54975581388$ full groups and $J=54975581389$ leaders in total, so $f_0=1044536046387$. For the [illustration](README.md#reference-comparison) the row-category exponent is $682$ and the excess-trial exponent is $2155$. Even after the union bound $\delta\le2^{-512}$. Both $A$ and $D_k(q,1/K)$ lie in $[1,1+2^{-48})$. The full-execution lower multiplier of §3 exceeds $1-2^{-48}$.

**PROVED** For the reference forest each tree of height $a$ has $t=2^a$ leaves. Leaf fields are independent uniform across trees and visits. At $r$ visits each required leaf is missed with probability $(1-1/t)^r$. Thus $C(r)=(1-(1-1/t)^r)^k$. For the probability generating function $G(z)=\mathbb E[z^R]$, expansion gives

$$
\sigma_\pi=\sum_{j=0}^k(-1)^j\binom kj G((1-1/t)^j).
$$

With $n$ independent slots, $G(z)=(1+p(z-1))^n$. A reference group matches the prefix with probability $s$, after which each slot independently hits the remaining address with probability $p/s$. Independence between groups gives the [grouped polynomial](../../../shared-certificate/second-difference/#3-fixed-groups-of-arbitrary-sizes)

$$
G(z)=\prod_{j=1}^J\left[1-s+s(1+(p/s)(z-1))^{c_j}\right].
$$

The direct bound pays the row allowance once. The all-trials comparison pays the row and additional trial allowances for its cap. With the chosen allowances the last two table rows evaluate

$$
2^{-512}+(q+1)A\sigma_g,\qquad
2\cdot2^{-512}+(q+1+T)D_k(q,1/K)\sigma_i(T).
$$

**NUMERICAL** [Direct evaluation](bounds.py) combines equal factors by exponentiation. At 140 and 210 decimal digits the relative differences between the two runs are below $10^{-70}$ for all reported positive quantities. The independent enclosures in §8 establish the displayed rounding.

**CHECKED** The grouped factor gains $42.7062947774$ bits over the independent factor at $T_0$ and $42.7070576774$ bits at $T$. The main comparison additionally includes the different numbers of possible targets, the multipliers and the allowances.

## 7. Exact games

**DESIGN** The [five games](README.md#exact-games) return only the key. A single selected cell with the same address and leaf as the target suffices. Uniform and pruning rows have no address bits and one signing slot. For pruning, the extra invalid symbol represents an over-budget encoding. Prefix sharing uses a leader and a follower with one prefix bit, each prefix having $t$ possible leaves. Private selectors draw until a pass, losing on an empty eligible set. Public counters scan in increasing order. All cells are independent and uniform on the indicated alphabet.

**PROVED** The reference factors are $1/t$ for uniform selection, $1/(t+1)$ for pruning and $[1-(1-1/t)^2]/2$ for prefix sharing. For pruning only one raw symbol equals the accepted leaf. For prefix sharing the target needs a matching prefix and at least one leaf match.

**PROVED** The key-only games with one tree obey the additional upper bound

$$
1-\frac{(t)_q}{t^q}\left(1-\min(1,N/t)\right).
$$

Take $(t)_q=0$ for $q>t$. Condition on all validity and prefix labels. Key lotteries within a row use only those labels and independent coins. Each first public read of a valid cell therefore reveals an independent uniform leaf, even if that key was selected earlier. Pad that sequence to $q$ draws. A repeat among the observed leaves has probability at most $1-(t)_q/t^q$.

On an actual transcript without a repeated observed leaf, a successful comparison between the output and a selected cell must involve an unobserved leaf since the two cells differ. Given the transcript and categories, unobserved valid leaf labels are still independent uniform. Each comparison costs at most $1/t$. Take a union bound over selected cells and combine with the repeat bound. Free selected digests would invalidate this proof.

**PROVED** Count equally weighted worlds. A world fixes all cells and a uniform key preference per private signing slot. With at most two keys, use the preferred key if eligible, otherwise the other eligible key if available. This gives the first-hit law of §1. Public counters need no preference coin.

At transcript $\tau$ let $U(\tau)$ be the largest number of compatible worlds won by one final pair. For each available action $\chi$ and reply $y$ write $\tau(\chi,y)$ for the extended transcript. The optimal count $W(\tau)$ satisfies

```math
W(\tau)=\max\left\{U(\tau),\ \max_\chi\sum_y W(\tau(\chi,y))\right\}.
```

Omit the inner maximum when no action remains. The classes of replies partition the compatible worlds, except for signing failures with zero reward. Backward induction proves the recursion. Randomization mixes available choices and cannot improve the maximum. Divide by the initial world count. A repeated public read reveals nothing and can be omitted. Every signing message, including a repeat, is considered.

[The first solver](games.py) records public observations by cell and selected cells in order. Without repeated public queries these determine both budgets. Signing likelihood on a table depends only on the ordered selections. Rename observed leaves by first appearance in cell order, separately at each prefix. This bijection preserves the game, and every reply is still counted with its multiplicity. To score an output, complete the signed rows. An unknown cell elsewhere contributes a factor equal to the alphabet size. If it is the output, replace that factor by the number of distinct selected digests. Sum over completions before maximizing over outputs. Unused preference coins retain their multiplicities.

[The second solver](posterior.py) instead sums over possible category vectors. Weight each by the number of unseen leaf assignments times the likelihood of the returned keys. This likelihood is a product of reciprocal eligible counts for eligible private replies and indicators of the first pass for public counters. Ineligible replies have weight zero. Under a private cap use the first-hit probability of §1 including failure. Common denominators per slot make the weights integral.

For a valid output, let $l$ be the number of different known supplier leaves in its category and $\beta$ the number of distinct unknown supplier cells there. If its leaf is unseen, the probability of missing all suppliers is

$$
(1-l/t)(1-1/t)^{\beta}.
$$

Indeed the first factor misses the known leaves, and conditional on that leaf each unseen supplier independently misses it. If the output is known, replace the first factor by the indicator of no known hit. This integrates the unseen leaves before the same maximization. Public observations branch on already seen labels and one new label with its multiplicity. Unused message rows are symmetric.

**CHECKED** The two solvers give identical optimal values in the five games. In [games.py](games.py), `optimum(*case, policy=True)` returns the value, state count and a callable choosing a maximizing action. The cases are `CASES` in [small.py](small.py). Pass the selected cell indices in order and the array of public observations to the callable. The function's documentation gives the cell and digest encodings. The second solver also plays these policies without maximizing and obtains the same values. Smaller full-table runs of the first solver agree with its factored runs for every selector.

The policies illustrate the role of a public answer in choosing a disclosure.

* With one key, query four messages. If two leaves agree, sign one of those messages and output the other. Otherwise sign one and guess on the fifth message. This attains the leaf bound $1313/2048$.
* With two uniform keys and $16$ leaves, probe both cells of the first message and one of the second. If all three leaves differ, sign a third message, query its returned cell and use any matching probe. In the other branch, complete the second row. Sign the probed row with the most cells having a matching partner among the other probes. Use a partner for the returned key. In either branch guess on the fourth message if needed. This attains $5359/16384$.
* In the prefix game, probe both cells of the first row. On identical digests, sign there once and output its other cell. On equal prefixes with different leaves, sign that message twice and guess in the second row. On different prefixes, start in the second row, follow in the first and output the unselected cell of the second. This attains $61/288$, above both fixed lengths.
* With public pruning and $10$ valid leaves, probe the first counter of every message. For a duplicate valid answer, sign one corresponding row and output the other cell of the matching pair. Otherwise sign an observed valid first counter and guess an unused second counter. If all first counters failed, sign one row and guess the second counter of another. This gives $836450/1771561$, above $5/11$ but below the optimal policy.

**CHECKED** [Further games](stress.py) include the five rows. For each selector take one or two keys, one to three messages, $`t\in\{2,17\}`$ and $0\le q\le2$. Use a prefix pair with or without a following singleton, or one or two independent slots for the other selectors. Add two-slot games with two messages, three keys, $`t\in\{3,31\}`$ and the same query budgets. Finally add two-slot games with two messages, two keys, $t=97$ and $q=2$.

Of $321$ games, $3$ beat the bare count and $35$ gain from optional stopping over requiring every slot. None exceeds the applicable bound. In the two-key, two-message counter game with two leaves, one slot and one query, the optimum is $32/81$ against $8/9$ from the main formula and $7/9$ from §4. For prefix sharing at $t=97$ the optimum is $531/37636$ against $2702/9409$ using both refinements of §3. At $\eta=1/2$ the original allowance $\delta$ equals one for all prefix games here.

**CHECKED** A separate uniform game uses two keys, two messages, two signing slots, two public queries and two trees of eight leaves at one address. Here $d=2$ and different cells may supply the two leaves. For each fixed output the hidden fields of the two trees remain independent, so multiply their conditional hit probabilities before maximizing over outputs. The same recursion gives $22289/262144$ against $4725/8192$ for the main formula and $3375/8192$ with the public and final positions counted separately.

The tests also cover $24$ games with free digest feedback, two keys, two messages, eleven leaves, two slots, zero to two queries and caps of one or two trials per request. The $24$ relaxed trial games give the digest with each key and use two messages, one or two keys, $`t\in\{2,17\}`$, zero or one query and one to three trials.

The conditional tests cover $359$ combinations of good counts and ordered labels exposed through length three, allowing every order consistent with the counts, even if a schedule cannot produce it. They use $K=12$, $\alpha=2/3$, $B=2$, $\eta=1/4$, $N=2$ and $q=1$. The largest probabilities for a new cell of the desired category, a matching leader and a specified eligible cell are $5/9$, $5/8$ and $1/3$. The witness tests use all $20$ monotone predicates on sets of three marks, with lists through length three. [Additional finite sums](small.py) check trial laws, tails, completion, replacements, thinning, the public pools, the forest curve and the generating functions.

## 8. Rational enclosures for the table

**PROVED** A calculation with positive coefficients can bound the rounding error of §6 independently of the alternating sum. In [certificate.py](certificate.py) use scale $\Omega=10^{100}$ and retain visit counts through $160$. For each group of size $c_j$, take a binomial distribution with $c_j$ trials and success probability $p/s$, weight it by $s$ and add mass $1-s$ at zero. For independent slots use $s=1$ and groups of size one. These are precisely the laws of §6.

Round coefficients down to multiples of $1/\Omega$. Multiply the polynomials by convolution, truncating and rounding down after each product. Use repeated squaring for identical groups. All coefficients are nonnegative, so by induction every retained value $\omega_r$ is a lower bound on the corresponding probability. Set $\underline{C}(r)=\lfloor \Omega C(r)\rfloor/\Omega$. With both sums over retained counts,

$$
\sum_r \omega_r \underline{C}(r)\le \sigma_\pi\le
\sum_r \omega_r(\underline{C}(r)+1/\Omega)+1-\sum_r \omega_r .
$$

Indeed all missing probability, including truncation and roundoff, contributes at most its mass. The multipliers and allowances in §6 are rational. Apply them directly to the endpoints, using opposite endpoints for division of positive intervals.

For a positive endpoint $x_0$, choose an integer $e_0$ with $y_0=2^{e_0}x_0\in[1,2)$. Then $-\log_2 x_0=e_0-\log(y_0)/\log(2)$. To bound the natural logarithm of $y\in[1,2]$, put $z=(y-1)/(y+1)\le1/3$. Integration of the geometric series for $2/(1-z^2)$ gives

$$
0\le\log(y)-2\sum_{j=0}^{m_0-1}\frac{z^{2j+1}}{2j+1}
\le \frac{2(1/3)^{2m_0+1}}{1-1/9}.
$$

For the upper bound drop the remaining odd denominators and sum the geometric tail. The partial sum is increasing. Round $z$ outwards on the same grid, intersect with $[0,1/3]$ and evaluate the finite sum exactly at both endpoints.

**CHECKED** With $m_0=32$ terms, the lower and upper endpoints give the same rounding for every displayed table entry, bit difference and ratio. The script rejects a rounding tie and checks that both endpoints lie in the same rounding interval. It also compares the results with the two decimal evaluations. The rounded bounds are approximations to the expressions in §6. The expressions themselves give the inequalities.
