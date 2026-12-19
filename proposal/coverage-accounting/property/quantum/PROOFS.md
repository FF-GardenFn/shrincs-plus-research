# Proofs and finite checks

Use the [experiment on the main page](README.md#experiment). All domains are finite. The number of queries is bounded. Computation between calls is unrestricted, so a whole table can be sampled in advance. The classical signing interface receives a measured message and processes each draw and table read before releasing its reply. Public calls may occur before and after a request. The searcher has no access to private oracle registers. An early stop may be padded with inert steps.

## 1. What remains random

**PROVED** Use [hypotheses 1–5](../README.md#a-classical-counting-bound), with quantum public access during search. Preliminary evaluations are classical. The policy is fixed before evaluation and uses only permitted signing feedback and independent coins. Public answers cannot affect the signing inputs or policy choices. Public calls, including preliminary ones, count towards $q$. Signing success has positive probability and is determined by signing alone. The single final output must be eligible, pass the fixed test and be covered by the selected digests. No other source supplies information on eligible values.

Fix a successful execution up to search, including coins, private evaluations, public evaluations and everything supplied to the searcher. Write $d$ for the list of selected digests and $E$ for the complement of all inputs examined so far. Fixing only $d$ need not fix $E$. For every assignment of values on $E$, induction along the classical execution gives the same next action and answer at each step.

Thus the probability of this execution is constant over those assignments. The conditional law on $E$ is still a product of uniforms. Any initial search state conditioned this way is independent of these entries. One may even give the searcher the entire fixed record. If $E$ is empty there is no win.

For a fixed quota of uniform signing reads, if each read is at a previously unevaluated pair and there is no further success filter, the same argument at each read gives independent uniform digests. If a read repeats an earlier signing pair, keep the old digest in the history.

A fixed-group starter sets its group's prefix and each follower keeps the first match. Under pruning the signer keeps the first trial passing its size test. In either case put every preliminary trial outside $E$. The target test checks the supplied encoding. It does not require a particular group's prefix. The search bound averages over the actual successful histories.

The signing policy restrictions identify the distribution to average. For untouched entries it is enough that preliminary access is classical and nothing else depends on these entries. An earlier superposition query can correlate the search state with many table entries even if its measured output is classical.

For [hypotheses 1–4, 6 and 7](../README.md#a-classical-counting-bound), fix the independently sampled complete signing data instead. The separate search table retains its law. The disclosure interface uses only these data, coins and public information. It can be simulated between queries. Test against the complete list $d$ even after early stopping. By monotonicity this includes every win. Do not condition on the stopping time or the schedule.

## 2. From marks to digests

**PROVED** For fixed $d$ let $A_d$ consist of all raw digests passing verification and coverage, and write $\lambda=s(d)=|A_d|/|\mathcal Y|$. On each eligible input $z$ independently draw a Bernoulli bit $f(z)$ of mean $\lambda$. Independently of the bits and each other, sample tables $H_1,H_0$ of independent uniforms on $A_d$ and $\mathcal Y\setminus A_d$, respectively. The second set includes invalid encodings. Use

$$
H(z)=H_{f(z)}(z).
$$

When $0<\lambda<1$, for $y\in A_d$ its probability is $\lambda/|A_d|=1/|\mathcal Y|$. Off that set the probability is $(1-\lambda)/|\mathcal Y\setminus A_d|=1/|\mathcal Y|$. Different inputs use independent triples, so this gives the whole function law, including repeat consistency.

At $\lambda=0$ or $1$ use just the nonempty side and a dummy table for the unused side. On excluded positions use the fixed answers for both tables and independent bits of the same mean. Pad the domain to bit strings if necessary and sample the bits on unused positions independently too. The reduction runs the digest algorithm with this oracle and forwards its output. A win gives a marked output. An invalid output can be replaced by any bit string for the search problem.

Encode digests injectively as fixed-length bit strings. In a bit operation a digest denotes its encoding. The public oracle adds this string by bitwise exclusive or to an arbitrary response register. For a response in the Hadamard basis indexed by $v$, translation by $y$ gives the sign $(-1)^{v\cdot y}$, with the dot product modulo two. This follows by changing the summation variable in the uniform superposition with coefficients proportional to $(-1)^{v\cdot\gamma}$ at strings $\gamma$. Apply the known sign for $H_0(z)$ and compute the bit

$$
e=v\cdot(H_0(z)\oplus H_1(z)).
$$

Prepare the bit oracle's answer qubit in $(|0\rangle+(-1)^e|1\rangle)/\sqrt 2$. One call adding $f(z)$ gives the phase $(-1)^{ef(z)}$ and leaves the qubit otherwise unchanged. Undo its preparation and all workspace, then undo the response basis change. The product of the signs is exactly $(-1)^{v\cdot H(z)}$. This works on every basis vector, hence also on an entangled superposition. At excluded inputs $e=0$. The auxiliary tables are fixed independent randomness for the bit algorithm.

The [quoted Theorem 4](#10-source-passages) for the common marking probability gives $8(q+1)^2\lambda$. Here is a self-contained sharper bound. It also permits bits with individual means at most $\lambda$. Purify all coins and measurements by retaining private copies of classical outcomes and controlling later actions on them. These copies keep different classical paths orthogonal, so tracing them out gives the original probabilities. Pad unused query positions with calls on a translation-invariant answer. In a direct sum over bit tables, weight each state by the square root of its table probability. Squared norms are then mean probabilities.

Compare the final state with the one using the zero bit oracle. Telescope the difference over query positions, with the zero oracle before the changed call and the true oracle afterwards. Before that call the state is independent of the bits. If its squared input weights are $\omega_z$, the squared norm of the change in the direct sum is at most

$$
4\sum_z \omega_z\Pr[f(z)=1]\le 4\lambda.
$$

Indeed the two operations agree on unmarked inputs and differ by norm at most two on the others. Later isometries preserve this bound. Project both final states onto outputs marked by the true table. The zero run has projected norm at most $\sqrt{\lambda}$ by independence, including a guess without a query. The projection is a contraction. The triangle inequality bounds the true projected norm by $(2q+1)\sqrt{\lambda}$.

This argument uses just the marginal bound on the marks and independence of the zero run from their table. The simulation of independent digest cells uses independent marks. The constant here comes from adding $q$ changes of norm at most $2\sqrt{\lambda}$ and a final guess of norm at most $\sqrt{\lambda}$ before squaring. Both comparisons charge one bit query per public call. The cited upper bound need not be tight.

Square first and then average over the successful executions from §1. With $\mathcal D$ the selected digest list, this gives

```math
\Pr[\mathrm{win}\mid\mathrm{signing\ succeeds}]
\le (2q+1)^2\,\mathbb E[s(\mathcal D)\mid\mathrm{signing\ succeeds}]
=(2q+1)^2\sigma_\pi\le 4(q+1)^2\sigma_\pi.
```

The same linear averaging applies to the cited bound. One can cap probabilities at one. For classical search, conditional on all answers so far each first look at a remaining input hits with probability $s(d)$. Repeats add no event. A union bound over the queries and final guess gives $(q+1)\sigma_\pi$.

## 3. Replacing secret trials on one table

**PROVED** Allow adaptive classical requests between public quantum queries. There are at most $T$ signer trials, counting rejected ones. Once the message and all other prior classical decisions are fixed, the signer draws the trial input $z$ with fresh coins independent of the entire previous state. On each such record its sampling law gives any one pair probability at most $1/\ell$ for a fixed $\ell>0$.

There is no intervening public query or leakage between draw and read. The signer accesses the table only at that pair and processes the result classically. The key and digest can both be released afterwards. Public access, trial processing, failure and the win test have the same rules in both games below.

In the real game use the original random table throughout. In the replacement game, on the first trial at each pair, replace its current value with a fresh uniform digest immediately before reading it. Before this change, public calls used the original value on that input. Public queries do not count as trials. Later trials at the same pair keep the stored value. If $P_{\rm real}$ and $P_{\rm new}$ are the respective win probabilities, then

$$
\sqrt{P_{\rm real}}\le\sqrt{P_{\rm new}}+\sqrt{2Tq/\ell}. \tag{1}
$$

To prove this, represent each table cell by a register initially in the uniform unit vector $|+\rangle$ over digests. Use its computational basis value as a control for reading the table. This purifies random sampling since distinct tables are orthogonal.

Allocate an independent $|+\rangle$ register for each trial. At a first trial the replacement game swaps that cell with the fresh register and keeps the old register inaccessible. The real game leaves both in place. Conditional on the classical record this permutes basis labels reversibly. Keeping all registers and an immutable copy of each classical outcome therefore realizes the stated classical table distributions even for coherent public access.

More explicitly, condition on a record of outcomes, including the locations and which trials were first uses. For that record the sequence of swaps is fixed. In the computational basis each initial table and sequence of spare values has a different final register string. Thus tracing out the registers gives the mixture over classical tables and replacement values with the correct branch weights. Distinct records have orthogonal copies. The caller cannot erase the copies or cause different records to interfere.

In each record branch call a cell unused until its first trial. Put $J_z=|+\rangle\langle+|$ on cell $z$ and $Q_z=I-J_z$, where $I$ is the identity. In a product basis extending $|+\rangle$ at every unused cell, the state in either game has support on at most $q$ nonuniform unused cells per basis term.

Initially there are none. Each public query, expanded by input, acts on just one cell per term. A trial retires its cell and accesses only that cell of the table. Other operations act off the unused table. Keeping the record makes this induction valid even if the set of retired cells varies between branches. Thus the sum of the expectations of $Q_z$ over unused cells is at most $q$, using the unused set in each branch.

Align the runs just before each successive trial. Between these points use the same isometries in both runs, controlled on their respective records. Keep stopped paths with dummy trials. A branch can use a different number of public calls between two trials from another branch. Each path uses at most $q$ in all.

Just after a draw, let $Q$ act as $Q_z$ for a first trial at $z$ and as zero for repeats or dummy steps. In either game let $\tau_c$ be the unnormalized vector before this draw on record $c$, $\mathcal U_c$ the unused cells there and $\mu_c(z)$ the conditional sampling probability. The record includes the chosen message, even if chosen using earlier quantum measurements. The fresh draw is independent of $\tau_c$ on this record. The expectation of $Q$ is

```math
\sum_c\sum_{z\in\mathcal U_c}\mu_c(z)\|Q_z \tau_c\|^2
\le \frac1\ell\sum_c q\|\tau_c\|^2\le q/\ell .
```

This averages over the draw. No pointwise estimate on the particular cell after seeing the key is needed. The two games need not have the same distribution of records.

Write $\psi,\phi$ for the real and replacement states before the optional swap, omitting the fresh register. Taking the matrix element of a swap against $|+\rangle$ on that register gives $J_z$ on the cell, since the vector $|y\rangle|+\rangle$ becomes $|+\rangle|y\rangle$ and contraction of the second register gives $|+\rangle\langle+|y\rangle$. Thus their inner product changes from $\langle\psi|\phi\rangle$ to $\langle\psi|(I-Q)|\phi\rangle$. The change in squared distance is

```math
2\operatorname{Re}\langle Q\psi\mid Q\phi\rangle
\le 2\|Q\psi\|\,\|Q\phi\|\le 2q/\ell.
```

The trial read, copying and returning a key or digest, and all subsequent common isometries preserve the distance. Starting from equal states, add the upper bounds on the increments of squared distance over the $T$ trial positions, allowing an increment to be negative. The resulting distance is at most $\sqrt{2Tq/\ell}$. The common final projection onto wins, evaluated on each run's current table and record, contracts distance. The triangle inequality gives (1). Summing a separate norm bound for each swap would give the weaker $T\sqrt{2q/\ell}$.

**PROVED** For the uniform selector let $T=N$ and let $\ell=L$ be the size of the key space, sampling with replacement on every request. Assume a fixed target test and coverage monotone under adding entries and insensitive to duplicate entries and order. Set inclusion in a union satisfies these conditions.

In the replacement game pre-sample $N$ independent raw digests, one per possible call. At first trial inputs store that call's digest. At repeats keep the stored answer and ignore that call's sample. Every disclosure is in the pre-sampled list. The entire list suffices for coverage even if the adversary stops early.

Fix the list. Simulate public access from an independent base table, overriding all stored positions. This costs one base query per call. Reversibly compute the override flag and stored value. On flagged inputs swap the caller's response register with a spare in uniform superposition. Make the base query and undo the controlled swap. Translation leaves the spare invariant, so adding the stored value on flagged inputs gives the right answer. Uncompute the lookup.

The override decisions can depend on the classical transcript. A fresh winning output still reads the base table. For the fixed full list the search may ignore the freshness constraint and test every base output against this list. This enlarges success without conditioning on the adaptively overridden set. By §2 and averaging, $P_{\rm new}\le(2q+1)^2\sigma_i$. Combining with (1) gives

$$
\sqrt{P_{\rm real}}\le (2q+1)\sqrt{\sigma_i}+\sqrt{2Nq/L}. \tag{2}
$$

Here $\sigma_i$ uses the full independent list. There is no assumption of distinct messages or keys. Uniform sampling without replacement at each message allows $\ell=L-N+1$ when $N\le L$.

## 4. Giving the target in advance

**PROVED** In the uniform game give the adversary both key and digest after each draw. Either restricted interface can be simulated by ignoring part of the reply. Fix a raw target $y$ and let $P_{\rm known}(y)$ be the supremum probability of covering it with the same budgets, given $y$ from the start. There is no output requirement in this auxiliary game. Include acceptance of $y$ in the event. For a uniform independent $Y$,

```math
P_{\rm real}\le (2q+1)^2\,\mathbb E_Y P_{\rm known}(Y). \tag{3}
```

Here pair freshness excludes every trial. To see why that matters, take a direct sum over independent $H,Y$ with probability weights as in §2, and over possible output pairs $z$ with counting measure. In component $z$ use the table $H^{z\gets Y}$ obtained by changing just cell $z$. Project at the end onto output $z$, no signing at $z$, and coverage and acceptance of $Y$. The squared norm summed this way is exactly $P_{\rm real}$.

For each fixed $z$, sampling the changed table and $Y$ has the law of sampling a uniform table and reading its cell $z$. The original output events are disjoint.

In component $z$ discard a branch as soon as a signing draw equals $z$. This changes no projected term because the signing record is classical and permanent. On surviving paths all signing reads can now use $H$ in both runs. Only the public queries need changing. Group the common operations, including classical requests, into intervals separated by the $q$ padded public queries. The discarded paths make the interval maps contractions. Expand the product by telescoping as in §2, using $H$ up to a changed call and the modified table after it.

Write $U$ for a public call to $H$, $U^{(z)}$ for a call to $H^{z\gets Y}$ and $\Pi_z$ for projection onto input $z$. In the term changing call number $i$, use the unchanged run up to that call and the changed run afterwards, keeping the same interval maps in this component. The middle factor is

$$
U^{(z)}-U=U^{(z)}\Pi_z-U\Pi_z.
$$

This identity also holds on inert queries with a translation-invariant response. On such a query the two projected terms cancel.

The term with all public calls to $H$ has squared projected norm at most $\mathbb E_Y P_{\rm known}(Y)$. Run normally, read $z$ from the final output, then discard failures. For each changed call the oracle difference is zero away from query input $z$. Insert the projection onto this input immediately before the difference and split it into its two signed terms. Each of the two direct sums again has squared projected norm at most $\mathbb E_Y P_{\rm known}(Y)$, for the following reason.

Run the unchanged prefix and measure the query input at that call to obtain $z$. Checking the earlier record for signing at $z$ now gives the same surviving vectors as discarding those paths earlier. All earlier steps preserved copies of the record. The counting sum over $z$ is exactly the sum over measurement outcomes, with their probabilities already in the squared norms.

Answer that call using either the changed or unchanged table, as prescribed by the term. Use the changed table on later public calls, simulated by the one-position override of §3. The auxiliary algorithm can see the signing keys. If a later signing draw equals $z$, simply drop that path from the count. On all counted paths ordinary signing gives exactly the required answers. This uses at most $q$ public calls to $H$ and at most $N$ ordinary signing calls.

Dropping the output and disqualification tests can only increase the probability of covering the supplied target. Thus the triangle inequality for the base term and two terms per call proves (3).

## 5. Several prescribed disclosures

**PROVED** In the uniform game, fix in advance $m$ different signing positions and a test at each, numbered $j=1,\ldots,m$. The test is membership in a fixed digest set of uniform mass $\lambda_j$. Count success only if each such call occurs, is the first signing occurrence of its pair and passes its test. Messages and timing can be adaptive. With uniform keys sampled with replacement the probability is at most

$$
(1+2q/\sqrt L)^{2m}\prod_{j=1}^m\lambda_j. \tag{4}
$$

The proof tracks how much a public query can change the chance of a later successful read at a random key. Use the table registers of §3 in the real game. Retire a cell on its first signing read, whether prescribed or ordinary. At prescribed calls project away repeats and failures. These projections can be applied immediately since the history is classical. A zero mass makes success impossible, so take all masses positive.

Let $F_{j,z}$ be the computational-basis projector onto the passing digest set for test $j$ on cell $z$. On that cell,

```math
F_{j,z}=F_{j,z}J_z+F_{j,z}Q_z,\qquad
\|F_{j,z}J_z\|=\sqrt{\lambda_j}.
```

The norm follows by applying $F_{j,z}$ to the uniform vector. Expand the successful state into terms indexed by subsets $W$ of the prescribed tests. At test $j$ use the second summand when $j\in W$ and the first otherwise, immediately before copying out the digest. Sum amplitudes at the end. Individual summands need no probabilistic interpretation.

Fix $W$. Divide out a factor $\sqrt{\lambda_j}$ at each completed test, and also a factor $1/\sqrt L$ for each completed member of $W$. Keep the amplitudes of the classical branches, including all sampling weights. The scaled, unnormalized vector on each branch is denoted by $\xi$. Define

$$
B_{j,z}=F_{j,z}Q_z/\sqrt{\lambda_j}.
$$

For $S\subseteq W$ define the nonnegative potential $a_S$ by the following squared sum. On a branch let $D$ be the members of $W$ already completed. Contribute zero unless $D\subseteq S$. Otherwise sum

```math
\left\|\left(\prod_{j\in S\setminus D} B_{j,z_j}\right)\xi\right\|^2
```

over ordered assignments of distinct unused cells $z_j$ to the remaining labels in $S$. Sum over branches and take the square root. The empty product has one assignment. Initially $a_\varnothing=1$ and all other $a_S$ vanish since $Q_z|+\rangle=0$.

Between public queries no $a_S$ increases.

* Ordinary computation and classical branching preserve the sum of squared norms or discard paths. An ordinary signing read keeps only assignments avoiding the retired cell. For those assignments it commutes with the displayed operators. A repeat reads only retired data.
* A prescribed test outside $W$ also applies $F_{j,z}J_z/\sqrt{\lambda_j}$, a contraction on the newly retired cell.
* At a test $j\in W$, branches after it count only for $j\in S$. Take the entire step from just before the independent key draw. The normalized operation for the drawn pair is $`\sqrt L\,B_{j,z}`$ followed by the classical read. Its squared factor $L$ cancels the probability $1/L$ of each possible key on the chosen message. The remaining assignments avoid $z$. Summing over keys therefore uses a subset of the previous assignments, with $z_j=z$. The copies of the keys keep the summands orthogonal.

These comparisons work separately on each incoming record before summing. A missed required call gives no final contribution. In particular, between the same two public queries different branches may complete different sets of tests.

At a public query $U$ to the real table, with a separate input register left unchanged by the read, the bound is

```math
a_S^{\rm after}\le a_S^{\rm before}
+2\sum_{j\in S}a_{S\setminus\{j\}}^{\rm before}. \tag{5}
```

Indeed $F_{j,z}$ commutes with the read controlled by the digest. On the part querying $z$, the commutator $[B_{j,z},U]=B_{j,z}U-UB_{j,z}$ has norm at most two. Use $B_{j,z}=(F_{j,z}-F_{j,z}J_z)/\sqrt{\lambda_j}$ and the contraction above. In fact $[B_{j,z},U]=-[F_{j,z}J_z/\sqrt{\lambda_j},U]$ is a difference of two contractions. Off that input the commutator is zero.

Move $U$ to the left through the product. Its main term preserves the norm. In the difference for label $j$, the query input must be $z_j$, so all other factors commute there by distinctness.

For each assignment of the other labels, let $\chi$ be the vector with just those other factors applied. Use the input projections $\Pi_z$ of §4. The sum of squared norms of the commutator terms over eligible $z_j$ is at most $`4\sum_{z_j}\|\Pi_{z_j}\chi\|^2\le4\|\chi\|^2`$ by orthogonality. Here $j$ was still pending, so $`D\subseteq S\setminus\{j\}`$. Take the triangle inequality in the direct sum over branches and assignments to get (5).

After $q$ queries, induction gives

$$
a_S\le 2^{|S|}|S|!\binom q{|S|}.
$$

In (5) there are $|S|$ terms of size $|S|-1$. Their factor of two and their multiplicity turn $2^{|S|-1}(|S|-1)!$ into $2^{|S|}|S|!$. Pascal's identity gives the displayed bound, with binomial coefficients zero above $q$. For the empty set the sum is zero. Discard paths missing any required call. On the retained paths $D=W$, so $a_W$ contains exactly the norm of the scaled vector with no pending operators. Restoring the factors and using $|W|!\binom q{|W|}\le q^{|W|}$ bounds its norm by

$$
\left(\prod_j\sqrt{\lambda_j}\right)(2q/\sqrt L)^{|W|}.
$$

Summing over $W$ by the binomial theorem and squaring gives (4). Empty products and zeroth powers are one.

## 6. FORS on a shared oracle

**PROVED** Use the uniform interleaved game and the independent uniform fields of [FORS](README.md#interleaving-on-one-oracle), with $k\ge1$ trees and $t=2^a$ leaves in each. For a fixed target, a witness assigns each of its $k$ trees to a signing position supplying the required leaf at the target address. Choose only first occurrences of pairs. This is always possible because a repeat supplies the same digest.

If $m$ positions are used and position $j$ supplies $n_j$ trees, the test there has mass $p/t^{n_j}$, where $p=2^{-h}$ and $t$ is the number of leaves per tree. A single slot pays for the address only once, even when it supplies several trees. Since $\sum_j n_j=k$, the product is $p^m/t^k$.

The tests for each assignment are fixed once the target is given. Apply (4), use $m\le k$ and take a union bound over assignments.

Overlapping witnesses only increase the union bound. To sum its coefficients introduce an independent route list purely for counting. Let $R$ count visits to the target address. It has the binomial law with $N$ trials and parameter $p$. Given the visiting positions, exactly $R^k$ assignments use only visits. Each particular assignment using $m$ positions is counted with probability $p^m$. Thus the sum of the products above is $\mathbb E[R^k]/t^k$. This calculation does not assign a binomial law to actual adaptive visits. The bound is uniform in the given target. Applying (3) gives

$$
P_{\rm real}\le (2q+1)^2(1+2q/\sqrt L)^{2k}\frac{\mathbb E[R^k]}{t^k}. \tag{6}
$$

For the independent disclosure list, fix the visiting positions and the target leaves. A given leaf is missed on all $r$ visits with probability $(1-1/t)^r$. The trees are conditionally independent, and the product depends only on the count. Thus

$$
C(r)=[1-(1-1/t)^r]^k,\qquad
\sigma_i=\mathbb E[C(R)]=X.
$$

Here $X$ is the [caption reading in §10](#10-source-passages). The same conditional curve applies whenever the leaf fields remain independent and uniform given the routes. For comparison with (6) take $N\ge1$ and $t\ge2$. Bernoulli's inequality gives $(1-1/t)^{-r}\ge1+r/(t-1)$, hence $1-(1-1/t)^r\ge r/(t+r-1)$.

Weight the visit law proportionally to $r^k$, denoting its expectation by $\mathbb E_{\rm w}$. Under this law the mean is at most $k+Np$. Indeed expand $R^k$ over the assignments above. Weighting by one assignment indicator conditions on visits at its $m$ positions, leaving $N-m$ independent trials and mean $m+(N-m)p$. The weighted law is a mixture of these conditional laws with weights proportional to $p^m$. Consequently

$$
\sigma_i\ge \frac{\mathbb E[R^k]}{t^k}
 \mathbb E_{\rm w}[(1+(R-1)/t)^{-k}]
\ge \frac{\mathbb E[R^k]/t^k}{(1+(k-1+Np)/t)^k}. \tag{7}
$$

The last step first applies Jensen’s inequality to the convex inverse power, then uses that this function decreases on the positive axis.

**PROVED** Use the [independent reference law](../../README.md#notation-and-the-reference-routing) with $N=2^{40}$, $h=45$, $k=10$, $a=13$ and $L\ge2^{128}$. Hence $Np=1/32$ and $t=8192$. For $q\le 2^{53}$, (6) and (7) give a multiplier on $(2q+1)^2X$ bounded by

$$
(1+2^{-10})^{20}\left(1+\frac{9+1/32}{8192}\right)^{10}<21/20.
$$

For larger $q$, retaining just one and two visits gives

```math
X\ge (1-Np)\left[Np\,C(1)+\binom N2 p^2 C(2)\right]>2^{-131}.
```

This uses $(1-p)^{N-r}\ge1-Np$. In (2) the squared ratio of the second term to the first satisfies

$$
\frac{2Nq}{L(2q+1)^2 X}\le\frac{N}{2LqX}<2^{-11}<1/44^2.
$$

We used $(2q+1)^2\ge4q^2$. The multiplier is at most $(1+1/44)^2<21/20$ here too. Both ranges give $P_{\rm real}\le(21/20)(2q+1)^2X\le(21/5)(q+1)^2X$.

### A tighter comparison

**PROVED** The same hypotheses give a multiplier of $103/100$. Write $V=\mathbb E[R^k]/t^k$. Let $\mathsf S(j,m)$ count partitions of $j$ labelled trees into $m$ nonempty unlabelled classes. Start with $\mathsf S(0,0)=1$ and zero for impossible indices. Inserting the last tree into a previous class or a singleton gives $\mathsf S(j,m)=m\mathsf S(j-1,m)+\mathsf S(j-1,m-1)$ for $j,m\ge1$. Assign distinct slots to the classes. Writing $(N)_m=N(N-1)\cdots(N-m+1)$, the witness count gives

$$
V=t^{-k}\sum_{m=1}^k \mathsf S(k,m)(N)_m p^m .
$$

In particular $V\le t^{-k}\sum_{m=1}^k \mathsf S(k,m)(Np)^m$. For $k=10$ the row in increasing order of $m$ is

$$
(1,511,9330,34105,42525,22827,5880,750,45,1).
$$

Retaining five visit counts in $X$ and substituting the row in this upper bound gives the rational comparisons

$$
X\ge(1-Np)\sum_{r=1}^{5}\binom Nr p^r C(r)>\frac{6227}{10^{43}},
\qquad V<\frac{6237}{10^{43}}.
$$

Take $q_0=125\cdot10^{14}$. For $q\le q_0$ use (6), and for $q>q_0$ use (2). The respective comparisons are

```math
(1+q_0/2^{63})^{20}\frac{6237}{6227}<\frac{103}{100},
\qquad
\frac{N\,10^{43}}{2\cdot 2^{128}q_0\cdot6227}<\frac{1}{68^2},
\qquad (1+1/68)^2<\frac{103}{100}.
```

The middle expression bounds the squared relative error in (2). All the displayed comparisons can be made by clearing positive denominators. Both split points suffice. Neither needs to coincide with the exact crossover.

### Where the two bounds cross

**CHECKED** At $L=2^{128}$ the smaller uncapped upper bound switches from (6) to (2) between $q=12698226620087487$ and $q=12698226620087488$. This is the switch for positive integer budgets. At $q=0$ the replacement error vanishes. Both upper bounds are nonincreasing in $L$ at fixed $q$.

Divide each probability bound by $(2q+1)^2$ and put

$$
\Gamma(q)=(1+2q/\sqrt L)^{2k}V,\qquad \Lambda(q)=\frac{2Nq}{L(2q+1)^2}.
$$

The first bound $\Gamma(q)$ increases, while $(\sqrt X+\sqrt{\Lambda(q)})^2$ decreases for $q\ge1$ since the derivative of $q/(2q+1)^2$ has the sign of $1-2q$. The first is larger exactly when

$$
\Gamma(q)>X+\Lambda(q)\quad\text{and}\quad (\Gamma(q)-X-\Lambda(q))^2>4X\Lambda(q).
$$

For $0\le r<32$ enclose $(1-p)^{N-r}$ by the partial sums of $\sum_j(-p)^j\binom{N-r}{j}$ through degrees 17 and 16, respectively. The terms decrease in magnitude because the successive ratio is at most $Np<1$. Multiply by $\binom Nr p^r C(r)$ and sum. For the upper endpoint also add $\binom N{32}p^{32}$, the expected number of visiting subsets of size 32, which bounds the omitted probability. The conjunction fails with the lower endpoint at the smaller integer and holds with the upper endpoint at the larger one. Thus rounding does not decide the switch.

## 7. Secret trials with selection

**PROVED** Commit to $N$ slots, a total cap $T$ and first-passing selection. The adversary must complete the requests or lose. Signing failure within the quota also loses. Each trial uses a pair unused by earlier trials, with fresh conditional probabilities bounded by $1/\ell$ as in §3. Uniform draws without replacement per message with $L\ge T$ allow $\ell=L-T+1$. The message may be chosen adaptively before a request. Keep it fixed for that request's trials.

Tests and slot order are determined by earlier selected digests and independent policy coins alone. The signer keeps only the flag from a rejected digest. Sampling and feedback may use such flags, selected entries, earlier trial locations, messages and independent coins. The signer provides no other channel for rejected values. The adversary can still learn them through public queries. The tests and policy coins must define a complete trial stream up to success or the cap even if the adversary stops.

Let the auxiliary policy $\pi_0$ run this stream with independent uniform raw trials. Let $\rho>0$ be the probability of completion within the cap. Let $\sigma_{\pi_0}$ use this stream conditioned on completion. For each completed stream with $s(d)>0$ and each rejection of positive failure mass, require $\alpha$ to bound the ratio

$$
\frac{\Pr_Y[Y\in A_d\mid Y\text{ fails that trial's test}]}{s(d)}.
$$

Use $\alpha\ge1$ even if there are no rejections. For $s(d)=0$ the numerator is zero. Then

$$
\sqrt{P_{\rm real}}\le (2q+1)\sqrt{\rho\alpha\sigma_{\pi_0}}+\sqrt{2Tq/\ell}. \tag{8}
$$

In the replacement game sample the auxiliary stream independently of the base table, before running the adversary. At trial number $i$ use stream digest $i$. Distinct trial pairs make this exactly the law of the fresh replacements. An incomplete stream cannot yield a win. Fix the policy coins, flags and selected values $d$ of a complete stream. Do not condition on the adversary's messages, chosen locations, public outcomes or decision to continue.

With these data fixed, each trial test is fixed. The constraints on a stream specify a singleton at each success and its failure set at each rejection. Any unused suffix is unrestricted. Thus the rejected values are independent uniforms on their respective failure sets, also independent of the base table. The signer can simulate the flags and all permitted feedback without reading any rejection value.

Keep a classical lookup indexed by trial pairs. Route a public query to its base cell before the first trial there, to a separate cell indexed by trial number after rejection, or to the known selected digest after acceptance. Compute and uncompute the lookup reversibly, using the bypass from §3 for a known value. The base and rejection cells form one disjoint union of random inputs. The mark construction of §2 on each cell's own alphabet takes one bit query for the whole superposition.

For a winning output, forward the final cell index. It is either a base cell or a rejection cell, including a rejected position that was publicly queried before replacement. Every cell's mark probability is at most $\alpha s(d)$. Section 2 applies even when later locations depend on public answers. The bound conditional on these flags, selected values and policy coins is $(2q+1)^2\alpha s(d)$. Average with the completion indicator to get $P_{\rm new}\le(2q+1)^2\rho\alpha\sigma_{\pi_0}$ and apply (1). This proves (8) unconditionally. To condition on real completion, divide the probability bound by the real completion probability, provided it is positive.

For the same encoding test in every slot and at verification, rejections cannot win, so $\alpha=1$.

For fixed groups the first accepted digest of each group sets the prefix. Use a uniform $b$-bit address prefix on each raw trial and require any common encoding test also at verification. Then a follower passes the prefix test with probability $2^{-b}$. If $b\ge1$, a rejection has probability at least $1-2^{-b}$ even with an added encoding test. Its conditional winning probability is at most $s(d)/(1-2^{-b})$. A starter's encoding rejection cannot win. Thus $\alpha=(1-2^{-b})^{-1}\le2$ suffices. With no prefix test and only this encoding test, use $\alpha=1$.

For example, let a digest consist of an address bit and a leaf bit. Take a group of two followed by a singleton. On four distinct trial pairs the stream $00,11,01,11$ rejects its second value, then covers it at the singleton. The second pair remains eligible. This is why excluding selected pairs does not dispose of rejected trials.

With independent uniform keys with replacement, (8) for these policies also bounds the probability of winning without a repeated trial pair, using $\ell=L$. Abort both games on such a repeat. The ideal simulation above can simply discard paths that repeat, without conditioning the stream on avoiding repeats. To bound total success add $\binom T2/L$ to the squared bound. Each trial hits any particular earlier pair with conditional probability at most $1/L$.

For pure encoding rejection with positive acceptance probability, one can omit even this extra term by replacing the whole product $\rho\alpha\sigma_{\pi_0}$ in (8) by mean coverage for $N$ independent accepted draws. Require coverage invariant to order and duplicates and monotone under adding disclosures.

In the replacement game supply each new pair from a stream split into independent pass flags, passing values in order and failing values in order. For each new pair take the next flag and consume the next value on its indicated side. Repeated pairs keep their old flags and values. A repeated failure cannot win and a repeated success supplies no new disclosure. There are at most $N$ distinct passing pairs on a completed path. Thus the first $N$ passing values suffice.

Given these values, simulate the flags and failing values independently of the base table. A winning output must still use the base table. Apply §2 and (1) directly. Predictable counters have no such large $\ell$ merely because the complete inputs are distinct.

## 8. Reduction to uniform challenges

**PROVED** Use a key-returning uniform challenge game. The public oracle is the same $H$. Each classical challenge on a message draws an independent uniform key with replacement, records the pair and returns the key. The output must be a pair absent from this challenge history, and its mapped set must be contained in the union from this history. Write $\mathcal I(T,q')$ for the supremum probability of this event with at most $T$ challenges and $q'$ public calls.

The selector makes at most $T\ge1$ trials. Each draws an independent uniform key with replacement after fixing its message, reads the digest once and has no other hash access. Only tried pairs can be selected. The selector sees the sampled key, with no other information about its generation. Messages and tests can be adaptive. For a fixed $w\ge1$, every win must imply inclusion witnessed by at most $w$ selected pairs. The pairs differ from the output by freshness. For FORS take $w=k$, one supplier per tree before removing duplicates. A stronger verification predicate is allowed.

If a winning pair cannot have been tried, request one challenge per trial and query its digest publicly. This reproduces the transcript, and inclusion can only improve when the challenge history includes rejections. The win probability is at most $\mathcal I(T,q+T)$. For a prefix test, a rejected pair can win. Forwarding every trial then destroys freshness. The following simulation allows this case, including repeated draws.

Choose $0<\theta<1$. For each message remember the keys already used in the simulated trials. Draw a local uniform key. If seen for that message, use it without any challenge. If new, with probability $\theta$ ask for a challenge on that message. Use the challenge key if new and otherwise keep the local draw. In the other cases keep the local draw as well. Mark the resulting key seen and read its digest with one public call. Reveal only what the selector would reveal. Pass through all the adversary's public calls unchanged.

Suppose $\delta$ keys have been seen for this message. A seen key has probability $1/L$ as before. When a new local draw is possible, the simulated key given such a draw is uniform among the $L-\delta$ new ones by symmetry. Thus the simulation is exact. If $\delta=L$ there are no new keys and no challenge is made. Conditional on any particular new simulated key when $\delta<L$, the challenge outcomes have probabilities

| Outcome | Conditional probability |
|---|---:|
| No challenge | $1-\theta$ |
| Challenge records that new key | $\theta(1-\delta/L)$ |
| Challenge records a specified old key | $\theta/L$ |

For a fixed new key the joint probabilities before conditioning are $(1-\theta)/L$, $(1-\delta/L)\theta/L$ and $\theta/L^2$ respectively. In the last case the local draw is that fixed key and the challenge returns the specified old one. Divide by the marginal $1/L$. Repeats make no challenge.

Fix the table and the simulated execution, including simulated keys, measurement results and output, excluding the simulator's private draws and challenge list. At each step the conditional distribution just computed depends only on the simulated prefix and its next key. Given that key, all downstream operations on the adversary's state and all selector actions are identical for compatible hidden choices. Future challenges use fresh randomness regardless of the challenge history.

Consequently the joint likelihood of the execution and the hidden outcomes factors into the simulated likelihood and the product of these hidden conditional probabilities. This remains true with adaptive stopping and quantum public calls.

Fix any winning execution and one witnessing set of distinct pairs chosen without reference to hidden draws. Require a matching challenge at each witness's first occurrence, even if that occurrence was rejected. Each match costs a probability factor at least $\theta\beta$, where $\beta=1-\min(T-1,L-1)/L$.

If the output was ever tried, require no challenge at its first occurrence. Before that occurrence a challenge returning it would have made it the simulated key. At later new draws for the same message avoid a challenge recording this old key. There are at most $\min(T,L)-1$ such positions and the avoidance probability at each is $1-\theta/L$.

At witness positions the required match already ensures avoidance. Charging the extra avoidance factor there can only lower the product. If the target was never tried it cannot occur in the challenge list. Thus the joint probability of coverage and freshness, conditional on this win, is at least

$$
\eta=(1-\theta)(\theta\beta)^w(1-\theta/L)^{\min(T,L)-1}>0.
$$

Forward the adversary's output without trying to identify the witnesses. On the event just counted this wins the uniform game. If there are fewer than $w$ witnesses, raising the match factor to $w$ only weakens the bound. There is at most one challenge and one added public query per trial. Consequently

$$
P_{\rm real}\le \mathcal I(T,q+T)/\eta. \tag{9}
$$

One may take $\theta=w/(w+1)$. This uses the same trial budget and pays for the simulator's digest reads. It requires the key-returning interface. A response containing only mapped leaves does not in general supply the key needed by the selector. Predictable trial keys do not have the simulated law. A general coverage predicate also needs its own implication to inclusion.

## 9. Numerical and finite checks

**PROVED** Use an independent raw target with uniform address and independent encoding. Require the same local target test and coverage rule at each address. For fresh independent trials with positive pass probability, condition on the slot's tests and on the first passing index. The earlier failures concern independent values. If address and encoding fields are independent and tested separately, the passing law is the product of their respective conditional laws.

Fix the slot count. Choose each address test before the slot's trials from earlier routes and independent coins alone. Use the same encoding test in all slots. Multiplying the conditional laws then leaves independent accepted encodings given the routes. Given the routes and target address, coverage and acceptance thus have probability $C(r)$ when there are $r$ visits. Averaging gives $\sigma_\pi=\mathbb E_\pi[C(R)]$.

For a finite cap one must also preserve that law under completion. For fixed groups and a fixed encoding test the pass probabilities depend only on slot type, so the waiting times are independent of the selected fields. Completion within a fixed trial budget then leaves the route and encoding laws unchanged.

Let $\Phi_i,\Phi_g$ be the probability generating functions of $R$ for independent routes and fixed groups. Write $\zeta$ for the argument and $c_j$ for the size of group $j$. Conditional on the target address, the groups are independent. Each group matches the target prefix with probability $2^{-b}$ and then each suffix hits independently with probability $2^b p$. The conditional law is the same for every target address. Thus

$$
\Phi_i(\zeta)=(1+p(\zeta-1))^N,\qquad
\Phi_g(\zeta)=\prod_j[1+2^{-b}((1+2^bp(\zeta-1))^{c_j}-1)].
$$

Expanding the power in the FORS curve gives a second calculation for either law, indexed by $`\nu\in\{i,g\}`$,

$$
\sigma_\nu=\sum_{j=0}^k(-1)^j\binom kj \Phi_\nu((1-1/t)^j).
$$

The visit sum through $r=59$ omits at most $\Phi_\nu(512)/512^{60}$ by bounding the event $R\ge60$. At the reference parameters write either generating function at that argument as a product of factors $1+\epsilon_j$, one per signature or group. Since $1+\epsilon_j\le\exp(\epsilon_j)$, the following rational comparisons bound the truncation error before scaling.

**CHECKED** For both laws $\sum_j \epsilon_j<16$ and $3^{16}/512^{60}<2\times10^{-155}$. This checks the omitted mass for each unscaled probability. The exponential bound uses $\exp(1)<3$, which follows by summing the reciprocal factorials and bounding the terms from the second factorial on by a geometric series with ratio one half, strictly after the second term.

**CHECKED** For two untouched inputs and four raw digests, each of the 16 winning sets gives every one of the 16 functions probability $1/16$. The [script](check.py) checks 1024 response matrix entries, including the final workspace bit. Two adaptive signing calls on a binary table with two messages and two keys give squared distance changes $1/2$ and $15/32$ in (1). The test keeps the old cell after a swap. The overlap calculation compares pure states on the same enlarged space.

**CHECKED** In a separate test of (3), two phase queries use four keys and two binary leaves per digest. The direct and resampled success probabilities both equal $33/128$. For (4) the script adds the split vectors back together and checks (5) across each query. For (9) it enumerates all 81 simulated key transcripts with three keys and four trials, including repeats. The [record](selfcheck.out) also gives the routing, acceptance and conditional challenge checks. These examples do not establish the general bounds.

**CHECKED** In the example of §7, 192 of 256 streams complete. Of the 64 completions containing a rejection, 16 cover that rejected value. The checker also compares direct table sampling with the separate flag and value streams for repeated trials.

## 10. Source passages

**CITED** Hülsing and Kudinov, ePrint 2022/346, §8, Table 1, PDF p. 22, give the budgets for the [ITSR row](README.md#the-published-estimate).

```text
bound for a quantum adversary A that makes q quantum queries to the function and p classical
queries to the challenge oracle.
```

**DESIGN** Use $N$ for the caption's challenge count $p$ and for the challenge count called $q$ in Definition 11. We use $q$ only for public queries and $p=2^{-h}$ for an address hit. Following the [parent calculation](../README.md#the-factor-in-the-quantum-estimate), we read the caption's $X$ as

$$
X=\sum_{r=0}^{N}\binom Nr p^r(1-p)^{N-r}
\left[1-(1-1/t)^r\right]^k .
$$

Section 6 identifies this expression with the independent mean. We use the inclusion and fresh-pair reading of Definition 11 on PDF p. 30, also supported for inclusion by the case distinction in ePrint 2024/910, §4, PDF p. 16.

**CITED** Hülsing and Kudinov, ePrint 2022/346, §8.2, Definition 9 and Theorem 4, PDF p. 23, describe the marking probability $\lambda$, the average search problem and the reported upper bound.

```text
Define a family of distributions Dλ on F such that f ←$ Dλ satisfies
                                           (
                                             1 with prob. λ
                                   f :x→
                                             0 with prob. 1 − λ

for any x ∈ {0, 1}m .
```

```text
We follow the same approach as in [HRS16] and define Avg − Searchλ to be the problem that
given oracle access to f ← Dλ , finds an x such that f (x) = 1.
```

```text
Theorem 4 ( [HRS16]). Succqλ (A) ≤ 8λ(q+1)2 holds for any quantum algorithm A with q queries.
```

We read the upper bound as $8\lambda(q+1)^2$ for the success probability defined immediately above Theorem 4 on that page.

**CITED** Hülsing and Kudinov, ePrint 2022/346, Appendix A, Definition 11, PDF p. 30, map a digest to leaves with a common address and return the mapped value. Here $x_i,u_i$ denote their message $M_i$ and key $K_i$. We use $u$ for the output key in the pair and in the test.

```text
to a set of k indexes. We denote those indexes as ((I, 1, J1 ), . . . , (I, k, Jk )), where I is chosen from
[0, 2h − 1] and each Ji is chosen from [0, t − 1].
```

```text
Let G =
MAPh,k,t ◦ H. Let O(·) be an oracle which on input of an α-bit message Mi samples a key Ki ←$ K
and returns G(Ki , Mi ). The adversary A is allowed to query the oracle with messages of its choice.
```

**CITED** Barbosa et al., ePrint 2024/910, §2, Figure 2, PDF p. 5, record the pair and return the key. We use $u$ for their key $k$ and call their $T$ the challenge history.

```text
1:      k ←$ U(K)
2:      T ← T || (k, x)
3:      return k
```

**CITED** Their §4, PDF p. 16, uses containment in the proof's covered case.

```text
Alternatively stated, the set CM(m′c , i′ ) is contained in the union of the analogous
sets for the key/message pairs corresponding to the issued signature queries. As
m′ is fresh, it follows that the pair (mk′ , m′ ) can be used to break ITSR.
```
