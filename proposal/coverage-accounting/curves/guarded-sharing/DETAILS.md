# Guarded sharing at a fixed bottom key

How much does a new visit help cover a target that earlier visits left incomplete? The answer depends on which openings a single route supplies together. When a route supplies a guard before the final layer, it also determines which tree it enters next.

The calculation below keeps this dependence. Counting ordered pairs settles whether the second visit adds more coverage than the first for every legal choice of parameters. The full recurrence gives exact probabilities at small counts, and a separate estimate proves eventual concavity. The [overview](README.md) collects the results for the published sets.

## 1. The coverage experiment

Fix one bottom key. A history is an earlier signature at this key. A target is a fresh trial, so a rejected target contributes zero even if its proposed openings would have been available.

**DESIGN** Take $r$ independent histories drawn from successful signing trials, with repeats allowed. Draw the target independently before either acceptance test. Write $C(r)$ for the probability of acceptance and coverage. Use $C_{\rm exact}$ when distinguishing it from other curves. Every target needs a private opening called a guard, which is unavailable with no histories, so $C(0)=0$.

**CITED** [Ren and Yu, *Shorter Hash-Based Signatures via Guarded Sharing in a DAG Model*](https://eprint.iacr.org/2026/2502.pdf#page=6), §2.3, Eq. (1), PDF p. 6, give exactly this probability. For history list $H$ and target $Y$, their formula is $\Gamma_q=\Pr[\mathrm{Acc}(Y)\land\mathrm{Cov}(H;Y)]$. Here $\mathrm{Acc}$ means that the trial passes and $\mathrm{Cov}$ means that all its openings are computable. Their workload probability $\rho$ also averages over the random count at the target address.

**DESIGN** Here the paper’s history count $q$ becomes $r$, its layer count $r$ becomes $\ell$, and its rank width $\ell$ becomes $\omega$. When restricting to a child graph in one bucket, use $n$ for the history count there and $F$ for the child curve the paper calls $C$. For an integer $s\ge0$, write $`[s]=\{0,\ldots,s-1\}`$.

**CITED** A directed acyclic graph (DAG) records each hash operation, with edges from all its inputs to its output. In §2.4, PDF p. 7, “For few-time use, we first pool all values disclosed by the historical signatures, including authentication nodes, and then take their closure together with the public values.” Forward closure evaluates a hash only when every input is known. “This rule neither creates secret sources nor inverts hashes.”

### Routes and openings

Several routes can use the same tree. To see why a shared root alone cannot cover a route, consider the guard that binds a particular leaf to that root.

**CITED** In plain guarded sharing (GS), an *owner* is a binary tree of height $L\ge1$ with $t=2^L$ leaf slots. The first layer has $O$ owners, a power of two, and each later layer has $t$. A route chooses an initial owner $o_0$ and a slot $x_i$ in each layer $i$. Its slot becomes the next owner (§3.2, PDF pp. 9 and 11, Eq. (2)).

$$
(o_0,x_0,\ldots,x_{\ell-1})\in[O]\times[t]^\ell,\qquad
o_{i+1}=x_i\quad(0\le i<\ell-1),\qquad \ell\ge2.
$$

Each nonfinal leaf hashes a separately addressed secret guard together with the successor root. The final leaf hashes its guard alone (§3.3, PDF p. 11, Eqs. (3)–(4)). The signature supplies the guard at each $(i,o_i,x_i)$, the siblings along the path inside that owner and the initial-owner authentication path. The verifier recovers the roots backward, starting at the final layer (§3.4, PDF pp. 11–12, Eq. (6)). In §3.5, PDF p. 12, “Each guard must be supplied by at least one history” and that history also supplies its authentication path. A shared successor root cannot replace the private guard.

**CITED** BGS-CC combines bucket thinning, guarded sharing, chain encoding and compression by rejection sampling (§1, PDF p. 3). In each of $K\ge1$ independent coordinates, the encoding selects one of $B$ buckets, each holding a separate child graph. The bucket count is a power of two. Within the selected child it chooses a route and one depth vector $e$ per layer. In root-to-leaf order, the first $L$ entries give the remaining hashes on sibling edges. The last entry gives the remaining hashes on the guard.

Let $k=L+1$ count the openings per layer. The vector $c$ lists the nonnegative integer chain capacities. Fix an integer total depth $E$ between zero and their sum. Each codeword belongs to the set $\mathcal L$ of size $N$. The legal encoding space $\Omega$ has size $U$. Write $[X^E]$ for coefficient extraction in the variable $X$. Sections 4.1–4.3, PDF pp. 13–15, give the spaces and counts in Eqs. (11)–(12).

```math
\mathcal L=\{e\in\mathbb Z_{\ge0}^k:e_j\le c_j\ (j\in[k]),\ \sum_j e_j=E\},
\qquad N=[X^E]\prod_j(1+X+\cdots+X^{c_j}),
```

$$
\Omega=\left([B]\times[O]\times([t]\times\mathcal L)^\ell\right)^K,
\qquad U=\big[B O(tN)^\ell\big]^K.
$$

**CITED** The signature carries a counter, bucket and initial-owner paths, and each guard and sibling opening at position $c_j-e_j$ (§4.2, PDF pp. 14–15 and §4.4, Eq. (14), PDF p. 17). An earlier point supplies later points on the same chain. A path through a sibling subtree reconstructs its raw root. A hit on the initial guard also supplies the required outer paths.

For this guarded graph, §5.3, PDF p. 21, states “Induction from leaves to root therefore reduces the availability of the target’s private requirements to the union of individual disclosures and their forward chain successors.” A history that supplies a guard can already reconstruct its link leaf. Without a visit inside a private subtree, an external path supplies at most its root or a later chain point. The reduction to individual supplies is specific to this graph.

### Which trials survive

The encoder filters a binary representation. To compare laws on routes we need to distinguish a rejected bit string with no route from a legal route whose independent threshold test failed.

**CITED** In §4.4, Eq. (13), PDF p. 16, the trial fields are independent and uniform. They are a 32-bit value $y$, a bottom address and a rank $z$ of $\omega=\lceil\log_2 U\rceil$ bits. For threshold $\Delta$, the tests and the threshold, rank and joint pass probabilities $p,\eta,\tau$ are

$$
y<\Delta,\quad z<U,\quad 1\le\Delta\le2^{32},
\qquad p=\Delta/2^{32},\quad \eta=U/2^\omega,\quad \tau=p\eta.
$$

“The independent rejection-sampling test multiplies raw coverage by $p$, as shown in Section 5.3.” This refers to the threshold alone. “The rank test removes unused binary encodings when $U$ is not a power of two, so accepted ranks are uniform on $[U]$.”

**CITED** The signer tries up to $2^{32}$ successive counters and can return failure (§4.4, Algorithm 2, PDF p. 18). On PDF p. 17, “The verifier rejects malformed lengths, failed rejection-sampling tests, and inconsistent repeated addresses. It checks the supplied counter, not whether it was the first accepted one.” For a standalone key, recovery must return the expected address and root (§4.4, PDF pp. 17 and 19, Algorithm 3). Every nonfailure honest signature passes these checks (§5.1, PDF p. 19).

The proof size gives no further filter. Section 4.5, PDF p. 17, says “Thus every encoding has the same signature length, leaving no shorter candidates for proof-size pruning to select. We therefore omit forced pruning.”

**DESIGN** The *raw histories* curve $C_{\rm raw}$ draws both histories and target uniformly from $\Omega$ and ignores acceptance. This removes the threshold and the binary representation of ranks. An unused rank has no route or openings to include in the comparison.

**PROVED** Acceptance scales the entire raw curve by a single factor.

$$
C_{\rm exact}(r)=\tau C_{\rm raw}(r).
$$

Fix any legal rank. Its probability of being the first success at counter $\kappa$, starting from zero, is $(1-\tau)^\kappa p/2^\omega$. Independent earlier failures give the first factor. The rest is the probability of that rank and a passing threshold at the current trial. Summing over the finite range of counters gives the same mass to every legal rank. Conditioning on success therefore leaves each history uniform on $\Omega$. The independent address field remains uniform, so fixing the address does not change this law.

The fresh target has just one trial. It passes with probability $\tau$ and, conditional on passing, has the same uniform law. This proves the formula even when only the rank test discards trials.

## 2. Calculating the curves

A visit to the target owner can help even when it selects a different slot. First count the openings it supplies locally. Then carry the number of histories that enter the next target owner along the route.

### Coverage inside one owner

A same-slot history can supply a target chain opening when it starts at or before that opening. A different-slot history also reconstructs the root of the sibling subtree it enters.

**CITED** Fix a target codeword $e$. Let $S\subseteq[k]$ index requirements to avoid, with $L$ indexing the guard. Write $A_e(S)$ for the number of same-slot codes avoiding all of $S$ and $D_e(S)$ for the number of different-slot and code pairs doing so. Section 5.3, Eqs. (21)–(22), PDF p. 21, gives

```math
A_e(S)=\#\{e'\in\mathcal L:e'_j<e_j\ \text{for every }j\in S\},
\qquad
D_e(S)=\sum_{j\in[L]\setminus S}2^{L-j-1} A_e(S\cap[j]).
```

A first divergence at depth $j$ supplies sibling $j$ and can help above it. It misses the lower openings and the guard. There are $2^{L-j-1}$ slots with that divergence. Above it, avoidance requires the history to leave fewer hashes than the target on every listed chain.

**CITED** Let $m$ histories visit this owner and $v$ select the target slot. The local coverage probability is $f(m,0)=0$ because the guard requires a slot hit. For $1\le v\le m$, inclusion–exclusion over missing requirements and averaging over $e$ give §5.3, Eqs. (23)–(24), PDF p. 21.

$$
f(m,v)=\frac1N\sum_{e\in\mathcal L}\sum_{S\subseteq[k]}(-1)^{|S|}
\left(\frac{A_e(S)}N\right)^v
\left(\frac{D_e(S)}{(t-1)N}\right)^{m-v}.
$$

For counts $(a,d)$ put $`h_{a,d}=\sum_{(e,S):\,(A_e(S),D_e(S))=(a,d)}(-1)^{|S|}`$. Grouping equal counts gives

$$
f(m,v)=\frac{\sum_{a,d} h_{a,d}a^v d^{m-v}}{N^{m+1}(t-1)^{m-v}}.
$$

### From one layer to a whole key

All histories that match the slot will visit the next target owner. A history at a different owner can rejoin the target route there. Keeping both contributions preserves the dependence across layers.

**CITED** Condition on $n$ histories in the target bucket. Write $P_{m,\theta}(v)=\Pr[\mathrm{Bin}(m,\theta)=v]$ for a binomial mass, zero outside its support. Here $m$ is the number of trials and $\theta$ the success probability per trial. The initial owner has count distribution $b_n(m)=P_{n,1/O}(m)$. For $1\le m,m'\le n$, $M_n(m,m')$ is the joint probability of covering the current layer and sending $m'$ histories to the next target owner, given $m$ visits at this one. Lemma 1, §5.3, Eqs. (25)–(26), PDF p. 22, gives

$$
M_n(m,m')=\sum_{v=1}^m P_{m,1/t}(v) f(m,v) P_{n-m,1/t}(m'-v),
\qquad F(n)=b_n^\top M_n^\ell\mathbf 1,\qquad F(0)=0.
$$

Only positive counts are kept, since zero visits cannot cover the guard. The $v$ matches enter the next target owner automatically. The $m-v$ wrong slots at this owner cannot enter it. Each of the other $n-m$ histories enters it with probability $1/t$. Fresh, independent slot and code choices give the same transition at each layer. In the last transition the outgoing count is auxiliary, so the column of ones sums it out.

**CITED** The one-coordinate probability $D_B(r)$ averages over matching-bucket counts. With $Q$ earlier signatures under the complete key and $h$ address bits, §5.3, Eqs. (27)–(28) and Corollary 1, PDF pp. 22–23, give

$$
D_B(r)=\sum_{n=0}^r P_{r,1/B}(n)F(n),\qquad
\rho=\tau\sum_{r=0}^Q P_{Q,2^{-h}}(r) D_B(r)^K.
$$

At a fixed count, $C_{\rm raw}(r)=D_B(r)^K$ and $C_{\rm exact}(r)=\tau D_B(r)^K$. On PDF p. 23, “The power is taken before averaging over the common history count, and target acceptance is counted once.” For plain GS, $K=B=N=1$, $c=\mathbf 0$, $E=0$, $\tau=1$ and $f(m,v)=1$ for $v\ge1$ (§3.6, PDF p. 13, §5.2, PDF p. 20 and §5.3, PDF p. 22).

### The paper’s bound curve

The paper also specifies a less costly way to evaluate an upper bound. It changes only the local test at owners with many visits.

**CITED** Section 6, PDF p. 27, states “The evaluator computes $f(m,v)$ exactly for $m\le24$ ($m\le28$ for 256f) and grants all local coverage for larger counts with $v\ge1$, while retaining $f(m,0)=0$.”

**DESIGN** Call this cutoff $d_0$. The *paper’s bound curve* uses this local grant in the same fixed-count calculation, including $\tau$. This isolates the bound before workload truncation and upward rounding. For the small examples we use the ordinary cutoff unless specified.

**PROVED** The grant can only add successes, since local coverage always needs a guard hit. The bound equals the exact curve through $r=d_0$ because $m\le r$. For plain GS the grant changes nothing and all three curves coincide. The [routing note, §6](../../../shared-certificate/second-difference/) explains why a pointwise bound on coverage does not order second differences. A change computed from the paper’s bound curve belongs to that curve alone.

## 3. Exhaustive experiments

The smallest examples let us check the count without assuming the transition formula. We can build the graph, pool the actual disclosures and test whether every target opening is reachable.

**CITED** In the running example $(O,t,\ell)=(4,2,3)$, the target route is $(2,1,0,1)$. Its three guards require matches of the adjacent pairs $(2,1)$, $(1,0)$ and $(0,1)$ at their respective layers. Ren and Yu, §3.5, PDF pp. 12–13, give Eq. (7) on PDF p. 13.

$$
C(r)=1-(7/8)^r-2(3/4)^r+(11/16)^r+(21/32)^r+(5/8)^r-(9/16)^r.
$$

**CHECKED** Direct enumeration, Eq. (7) and the recurrence agree through three histories. Here “need” counts ordered pairs that cover together with neither history sufficient alone. “Each” counts pairs in which both histories are individually sufficient. In the record, `second` is the gain from visit $r+2$ minus the gain from visit $r+1$.

```text
CHECKED plain need 26 each 1 out of 1024 ordered pairs
CHECKED plain C(1) 1/32 C(2) 89/1024 C(3) 5245/32768 second(0) 25/1024 second(1) 573/32768
```

**CHECKED** [exhaustive.py](exhaustive.py) constructs a separate finite DAG. It enumerates every legal target and every ordered list of histories through the maximum count $r_{\max}$. Equal pools are merged with their multiplicities before applying the forward operations. The table shows coverage at the last count. All four tests have $\tau=1$. The length of $c$ determines the tree height.

| Test | $K$ | $B$ | $O$ | $\ell$ | $c$ | $E$ | $U$ | $r_{\max}$ | $C(r_{\max})$ |
|---|---:|---:|---:|---:|---|---:|---:|---:|---:|
| plain | 1 | 1 | 4 | 3 | (0, 0) | 0 | 32 | 3 | 5245/32768 |
| edges | 1 | 1 | 1 | 2 | (1, 1, 2) | 2 | 256 | 2 | 5053/262144 |
| buckets | 1 | 2 | 1 | 2 | (1, 1) | 1 | 32 | 3 | 2291/16384 |
| coordinates | 2 | 2 | 1 | 2 | (0, 0) | 0 | 64 | 3 | 28561/262144 |

**CHECKED** For a smaller plain instance, take $K=B=1$, $O=t=\ell=2$ and no rejection. The same enumeration gives all three curves side by side.

| $r$ | Exact | Raw histories | Paper bound |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 1/8 | 1/8 | 1/8 |
| 2 | 17/64 | 17/64 | 17/64 |
| 3 | 205/512 | 205/512 | 205/512 |
| 4 | 2129/4096 | 2129/4096 | 2129/4096 |
| 5 | 20341/32768 | 20341/32768 | 20341/32768 |
| 6 | 184457/262144 | 184457/262144 | 184457/262144 |

### Varying acceptance

The next instance separates rank rejection from threshold rejection. The legal routes and depth choices stay fixed across the rows.

**CHECKED** Take $K=B=O=1$, $t=\ell=2$, $c=(2,2)$ and $E=2$. There are $36$ legal ranks among $64$ bit strings, so $\eta=9/16$. For these threshold rates $p$, enumerating the rank and the two leading threshold bits suffices. The remaining bits have equal multiplicity. Enumerating two successive trials also checks the uniformity of the first successful rank conditional on success.

| $p$ | $\tau$ | Exact, 2 | Raw, 2 | Bound, 2 | Exact, 3 | Raw, 3 | Bound, 3 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 9/16 | 1549/20736 | 1549/11664 | 1549/20736 | 3967/27648 | 3967/15552 | 3967/27648 |
| 1/2 | 9/32 | 1549/41472 | 1549/11664 | 1549/41472 | 3967/55296 | 3967/15552 | 3967/55296 |
| 1/4 | 9/64 | 1549/82944 | 1549/11664 | 1549/82944 | 3967/110592 | 3967/15552 | 3967/110592 |

The count in each heading is the number of histories. At both counts the exact probability is below the raw value by the factor $\tau$ in the second column. The paper’s bound is exact here because the local grant never applies.

## 4. When two histories are needed

The sign at zero histories depends on the balance between two types of ordered pairs. Some pairs cover a target only together. Others supply the entire target twice.

**DESIGN** Define the second difference by $\Delta^2 C(r)=C(r+2)-2C(r+1)+C(r)$. The operator $\Delta^2$ here takes differences, independently of the encoder threshold $\Delta$. A positive value means strict convexity at index $r$, and a negative value means strict concavity. In particular, $\Delta^2 C(0)=C(2)-2C(1)$.

### Counting plain routes

For a fixed target in plain GS, a history supplies a guard exactly when it matches both symbols at the ends of the corresponding step. Thus every adjacent pair of positions must have a common matching history.

**PROVED** There are $M=Ot^\ell$ routes. In an ordered pair of prefixes that has covered all steps so far, count a double match at the current symbol in $A$ and a single match in $D$. A double miss cannot cover a step touching that symbol. At the initial owner $(A,D)=(1,2(O-1))$. Each successive slot replaces these counts by

$$
(A+D,\ (t-1)(2A+D)).
$$

Both histories can match the next symbol from either state. For a single match there are two choices of matching history after a double match. After a single match only the previous matching history can supply the intervening step. The nonmatching symbol has $t-1$ choices.

After the last slot $A+D$ counts all covering pairs. Exactly $2M-1$ pairs contain the target route, and just one contains it twice. Thus “need” is $A+D-2M+1$ and “each” is one. Since one history covers only its own route, $C(1)=1/M$ and

$$
\Delta^2 C(0)=\frac{A+D-2M}{M^2}
=\frac{\text{need}-\text{each}}{M^2}.
$$

This is the pair interpretation of the [routing note, §2](../../../shared-certificate/second-difference/).

**PROVED** The ratio of “need” to “each” grows strictly when either the initial-owner count or the layer count increases, with the other parameters fixed. Old pairs persist when the owner alphabet grows or when both histories match an appended slot. For a new owner, let one history miss only the initial owner by choosing the new one. Let the other miss only the last slot. For an appended layer, let one miss only the first slot and the other only the appended slot. In both constructions the misses are separated because the original route has at least two layers. Every adjacent pair is still supplied, and neither history suffices alone.

**CHECKED** The count ratio can grow while the difference of probabilities decreases. At $t=2$ and three layers, increasing $O$ from $4$ to $8$ gives such a decrease. The table compares the recurrence with enumeration of every ordered pair.

| $O$ | $\ell$ | Need | Each | Ordered pairs | $\Delta^2 C(0)$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 0 | 1 | 16 | -1/16 |
| 1 | 3 | 2 | 1 | 64 | 1/64 |
| 1 | 4 | 10 | 1 | 256 | 9/256 |
| 1 | 5 | 36 | 1 | 1024 | 35/1024 |
| 2 | 2 | 2 | 1 | 64 | 1/64 |
| 2 | 3 | 10 | 1 | 256 | 9/256 |
| 2 | 4 | 36 | 1 | 1024 | 35/1024 |
| 2 | 5 | 112 | 1 | 4096 | 111/4096 |
| 4 | 2 | 6 | 1 | 256 | 5/256 |
| 4 | 3 | 26 | 1 | 1024 | 25/1024 |
| 4 | 4 | 88 | 1 | 4096 | 87/4096 |
| 4 | 5 | 264 | 1 | 16384 | 263/16384 |
| 8 | 2 | 14 | 1 | 1024 | 13/1024 |
| 8 | 3 | 58 | 1 | 4096 | 57/4096 |
| 8 | 4 | 192 | 1 | 16384 | 191/16384 |
| 8 | 5 | 568 | 1 | 65536 | 567/65536 |

### The sign for all parameter choices

The plain count also gives a lower bound with chains, coordinates and buckets. For each target we can hold all these additional choices fixed, keeping the pairs already counted for one plain route.

**PROVED** For every legal BGS-CC setting with $\ell\ge3$, $\Delta^2 C_{\rm exact}(0)>0$. The threshold of three layers is sharp. With two layers the sign is negative if $O=K=N=1$ and positive otherwise.

First fix any legal target. A single covering history must select the target bucket, owner and slot in every layer of every coordinate to supply all guards. With the same route, its only way to supply the required sibling and guard openings is to start no later on each chain. Its depths must therefore dominate the target depths entry by entry. Both vectors sum to $E$ in each layer, forcing equality. Exactly one of the $U$ histories suffices.

Write $\nu(Y)$ for the number of ordered pairs needing both histories for a legal target $Y$. There are $2U-1$ other covering pairs, those containing the target. Averaging over uniform legal targets and applying §1 gives

$$
C_{\rm exact}(1)=\frac{\tau}{U},\qquad
\Delta^2 C_{\rm exact}(0)
=\frac{\tau}{U^2}\big(\mathbb E[\nu(Y)]-1\big).
$$

In one coordinate, keep the bucket and every layer’s code equal to the target’s. In the other coordinates keep both histories identical to the target. For each plain pair counted by “need”, the history that matches a step also has the right code there. The pair therefore covers all chains, yet neither history is the target. Distinct plain pairs remain distinct.

With at least three layers, change only the first slot in one history and only the last slot in the other. Both changes are possible since $t\ge2$. The misses are separated, so this pair and its reverse give $\nu(Y)\ge2$. In fact, at three layers and one initial owner the recurrence gives exactly $2(t-1)^2$ plain pairs needing both histories. The count can only grow with more owners or layers. Hence the second difference is at least $\tau/U^2$.

With two layers and $O>1$, change the initial owner and the last slot in separate histories. If $K>1$, change a slot in one coordinate of the first history and in a different coordinate of the second. If $N>1$, change the code in one layer of the first history and the other layer of the second. Each construction gives both orders of a pair needing both histories. If $O=K=N=1$, hitting the last guard fixes the bucket and both slots. That history is the target, so $\nu(Y)=0$ and the difference is $-\tau/U^2$.

The raw curve has the same sign since $\tau>0$. The published local cutoffs leave both counts unchanged, so the same conclusion holds for the paper’s bound curve with those cutoffs.

## 5. Parameter sets

The paper compares a single few-time component and then evaluates complete signatures at application workloads. We use the same bottom-key parameters in both the independent and grouped experiments.

**CITED** We label “Ours” from §1, Table 1, PDF p. 3, as *component* below. The table says “Ours is BGS-CC, with coverage given by Corollary 1 and numerical evaluation in Section 6.” Section 6, PDF p. 27, specifies $(K,B,O,L,\ell)=(1,16,32,7,5)$, “$`c_j=3`$ for every $j$, and $E=12$” and threshold $112$.

The remaining BGS-CC inputs come from §6, Table 5, PDF p. 24, with the paper’s “$`B=2^b`$ and $O=2^u$” expanded from bucket and owner bit widths $b$ and $u$. The last three rows are limited-use settings (§6, PDF pp. 23–24). The plain example uses $\Delta=2^{32}$ to represent no rejection.

**CHECKED** The last three columns give the computed codebook size, rank width and trial acceptance probability. All application acceptance rates round to those printed in Table 5.

| Set | $K$ | $B$ | $O$ | $L$ | $\ell$ | $c$ | $E$ | $\Delta$ | $N$ | $\omega$ | $\tau$ |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| plain | 1 | 1 | 4 | 1 | 3 | (0,0) | 0 | 4294967296 | 1 | 5 | 1 |
| component | 1 | 16 | 32 | 7 | 5 | (3,3,3,3,3,3,3,3) | 12 | 112 | 8092 | 109 | 2.452380e-8 |
| 128s | 1 | 1 | 8 | 5 | 10 | (3,3,3,3,3,6) | 8 | 311296 | 661 | 147 | 5.826512e-5 |
| 192s | 1 | 1 | 64 | 6 | 12 | (3,3,3,3,3,3,6) | 9 | 212992 | 2310 | 213 | 2.628438e-5 |
| 256s | 1 | 1 | 8 | 6 | 17 | (1,3,3,3,3,3,3) | 8 | 69888 | 1002 | 275 | 1.124850e-5 |
| 128f | 7 | 2 | 4 | 2 | 5 | (1,1,2) | 2 | 14680064 | 4 | 161 | 3.417969e-3 |
| 192f | 1 | 1 | 16 | 3 | 34 | (2,2,2,4) | 4 | 4521984 | 23 | 260 | 9.172680e-4 |
| 256f | 6 | 2 | 8 | 3 | 6 | (1,3,3,3) | 4 | 1343488 | 22 | 293 | 2.273323e-4 |
| 128-24 | 1 | 32 | 8 | 7 | 5 | (4,4,4,4,4,4,4,4) | 12 | 82 | 23940 | 116 | 1.589590e-8 |
| 192-24 | 1 | 64 | 128 | 7 | 8 | (4,4,4,4,4,4,4,4) | 12 | 104 | 23940 | 186 | 1.572379e-8 |
| 256-24 | 1 | 256 | 512 | 7 | 11 | (4,4,4,4,4,4,4,4) | 12 | 208 | 23940 | 255 | 2.452674e-8 |

## 6. Values at small history counts

These tables separate the effect of acceptance from the shape of the curve. The first gives probabilities and the second gives their second differences. The [machine-readable summary](summary.json) keeps separate records with more digits.

**CHECKED** Each entry is a fraction or a rounded display of a rational result. “Raw” means raw histories and “bound” means the paper’s bound curve. A combined row gives identical values before rounding.

| Set | Curve | $C(0)$ | $C(1)$ | $C(2)$ | $C(3)$ | $C(4)$ | $C(5)$ | $C(6)$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| plain | all | 0 | 1/32 | 89/1024 | 5245/32768 | 254129/1048576 | 10966981/33554432 | 438779369/1073741824 |
| component | exact, bound | 0 | 4.01780e-41 | 4.98713e-39 | 1.64748e-38 | 3.63308e-38 | 6.65866e-38 | 1.09489e-37 |
| component | raw | 0 | 1.63833e-33 | 2.03359e-31 | 6.71790e-31 | 1.48145e-30 | 2.71518e-30 | 4.46461e-30 |
| 128s | exact, bound | 0 | 4.06260e-49 | 2.39705e-44 | 3.80845e-42 | 1.28485e-40 | 1.97454e-39 | 1.87030e-38 |
| 128s | raw | 0 | 6.97261e-45 | 4.11404e-40 | 6.53642e-38 | 2.20518e-36 | 3.38889e-35 | 3.20998e-34 |
| 192s | exact, bound | 0 | 3.76716e-69 | 7.19956e-64 | 1.10841e-61 | 3.96606e-60 | 6.68333e-59 | 7.02517e-58 |
| 192s | raw | 0 | 1.43323e-64 | 2.73910e-59 | 4.21700e-57 | 1.50890e-55 | 2.54270e-54 | 2.67275e-53 |
| 256s | exact, bound | 0 | 2.68037e-88 | 8.72924e-83 | 3.54309e-80 | 2.77489e-78 | 9.14816e-77 | 1.73819e-75 |
| 256s | raw | 0 | 2.38286e-83 | 7.76036e-78 | 3.14983e-75 | 2.46689e-73 | 8.13278e-72 | 1.54526e-70 |
| 128f | exact, bound | 0 | 1.16933e-51 | 1.49931e-45 | 1.90789e-41 | 2.51795e-38 | 8.38515e-36 | 1.09613e-33 |
| 128f | raw | 0 | 3.42114e-49 | 4.38655e-43 | 5.58195e-39 | 7.36679e-36 | 2.45325e-33 | 3.20697e-31 |
| 192f | exact, bound | 0 | 5.68290e-82 | 1.32748e-72 | 2.34875e-66 | 9.83991e-62 | 4.51039e-58 | 4.83334e-55 |
| 192f | raw | 0 | 6.19547e-79 | 1.44722e-69 | 2.56059e-63 | 1.07274e-58 | 4.91720e-55 | 5.26928e-52 |
| 256f | exact, bound | 0 | 1.96556e-92 | 6.75975e-84 | 1.79570e-78 | 1.92227e-74 | 3.30832e-71 | 1.72930e-68 |
| 256f | raw | 0 | 8.64618e-89 | 2.97351e-80 | 7.89901e-75 | 8.45576e-71 | 1.45528e-67 | 7.60693e-65 |
| 128-24 | exact, bound | 0 | 2.29813e-43 | 2.50766e-40 | 8.28041e-40 | 1.81595e-39 | 3.30617e-39 | 5.39852e-39 |
| 128-24 | raw | 0 | 1.44574e-35 | 1.57755e-32 | 5.20915e-32 | 1.14240e-31 | 2.07989e-31 | 3.39617e-31 |
| 192-24 | exact, bound | 0 | 2.46885e-64 | 1.98830e-60 | 6.81956e-60 | 1.54613e-59 | 2.89997e-59 | 4.86470e-59 |
| 192-24 | raw | 0 | 1.57014e-56 | 1.26452e-52 | 4.33710e-52 | 9.83307e-52 | 1.84432e-51 | 3.09385e-51 |
| 256-24 | exact, bound | 0 | 8.36478e-85 | 1.36222e-79 | 4.48130e-79 | 9.78180e-79 | 1.77193e-78 | 2.87813e-78 |
| 256-24 | raw | 0 | 3.41047e-77 | 5.55403e-72 | 1.82711e-71 | 3.98822e-71 | 7.22447e-71 | 1.17346e-70 |

**CHECKED** All differences use the unrounded probabilities.

| Set | Curve | $\Delta^2 C(0)$ | $\Delta^2 C(1)$ | $\Delta^2 C(2)$ | $\Delta^2 C(3)$ | $\Delta^2 C(4)$ |
|---|---|---:|---:|---:|---:|---:|
| plain | all | 25/1024 | 573/32768 | 9585/1048576 | 73605/33554432 | -2879319/1073741824 |
| component | exact, bound | 4.90678e-39 | 6.54075e-39 | 8.36821e-39 | 1.03999e-38 | 1.26468e-38 |
| component | raw | 2.00082e-31 | 2.66710e-31 | 3.41228e-31 | 4.24074e-31 | 5.15696e-31 |
| 128s | exact, bound | 2.39697e-44 | 3.76051e-42 | 1.20892e-40 | 1.72138e-39 | 1.48824e-38 |
| 128s | raw | 4.11390e-40 | 6.45414e-38 | 2.07486e-36 | 2.95439e-35 | 2.55426e-34 |
| 192s | exact, bound | 7.19948e-64 | 1.09401e-61 | 3.74510e-60 | 5.90120e-59 | 5.72816e-58 |
| 192s | raw | 2.73907e-59 | 4.16221e-57 | 1.42484e-55 | 2.24514e-54 | 2.17930e-53 |
| 256s | exact, bound | 8.72919e-83 | 3.52563e-80 | 2.70411e-78 | 8.59673e-77 | 1.55800e-75 |
| 256s | raw | 7.76031e-78 | 3.13431e-75 | 2.40398e-73 | 7.64255e-72 | 1.38507e-70 |
| 128f | exact, bound | 1.49931e-45 | 1.90759e-41 | 2.51413e-38 | 8.33481e-36 | 1.07939e-33 |
| 128f | raw | 4.38654e-43 | 5.58108e-39 | 7.35562e-36 | 2.43853e-33 | 3.15798e-31 |
| 192f | exact, bound | 1.32748e-72 | 2.34875e-66 | 9.83944e-62 | 4.50842e-58 | 4.82432e-55 |
| 192f | raw | 1.44722e-69 | 2.56059e-63 | 1.07269e-58 | 4.91505e-55 | 5.25945e-52 |
| 256f | exact, bound | 6.75975e-84 | 1.79569e-78 | 1.92191e-74 | 3.30448e-71 | 1.72269e-68 |
| 256f | raw | 2.97351e-80 | 7.89895e-75 | 8.45418e-71 | 1.45359e-67 | 7.57783e-65 |
| 128-24 | exact, bound | 2.50306e-40 | 3.26739e-40 | 4.10634e-40 | 5.02316e-40 | 6.02118e-40 |
| 128-24 | raw | 1.57466e-32 | 2.05549e-32 | 2.58327e-32 | 3.16004e-32 | 3.78789e-32 |
| 192-24 | exact, bound | 1.98781e-60 | 2.84320e-60 | 3.81050e-60 | 4.89665e-60 | 6.10886e-60 |
| 192-24 | raw | 1.26420e-52 | 1.80821e-52 | 2.42340e-52 | 3.11417e-52 | 3.88511e-52 |
| 256-24 | exact, bound | 1.36221e-79 | 1.75686e-79 | 2.18144e-79 | 2.63697e-79 | 3.12451e-79 |
| 256-24 | raw | 5.55396e-72 | 7.16303e-72 | 8.89411e-72 | 1.07514e-71 | 1.27392e-71 |

## 7. Where the curves bend

A finite calculation gives the initial signs. Separate estimates show that at sufficiently high reuse each additional history helps less than the last. The two ranges need not meet.

**CHECKED** The positive indices apply to each of the three curves. The last column gives the first count where the paper’s bound strictly exceeds the exact probability. The two “Negative from” columns evaluate the sufficient thresholds proved below, so they need not mark the first negative index.

| Set | Positive indices checked | Negative from, exact and raw | Negative from, paper bound | First strict gap |
|---|---:|---:|---:|---:|
| plain | 0–3 | 4 | 4 | same |
| component | 0–57 | 309705310208 | 46137344 | 25 |
| 128s | 0–57 | 69040128 | 149504 | 25 |
| 192s | 0–57 | 1135411200 | 630784 | 25 |
| 256s | 0–57 | 476086272 | 638976 | 25 |
| 128f | 0–57 | 7168 | 4160 | 25 |
| 192f | 0–57 | 223744 | 17664 | 25 |
| 256f | 0–57 | 214016 | 19712 | 29 |
| 128-24 | 0–57 | 1958026936320 | 94371840 | 25 |
| 192-24 | 0–57 | 4116877148160 | 195035136 | 25 |
| 256-24 | 0–57 | 72296379187200 | 3388997632 | 25 |

### The plain example

A short comparison of geometric terms suffices to cover all indices after the first few. The argument uses the explicit expression in §3.

**PROVED** In this example the sign switches once. Substitution in Eq. (7) gives positive differences at $0$ through $3$ and negative ones at $4$ and $5$. A term $X^r$ contributes $(1-X)^2X^r$ to the second difference. At $r=6$ the three positive contributions together are smaller than the magnitude of just the negative contributions with bases $7/8$ and $3/4$. Explicitly, for $g(X)=(1-X)^2X^6$ the rational comparison in [shape.py](shape.py) is

$$
g(11/16)+g(21/32)+g(5/8)<g(7/8)+2g(3/4).
$$

All positive bases are at most $11/16$, smaller than either base on the right. The inequality persists as the index grows. The remaining term with base $9/16$ is also negative.

### Eventual concavity of exact and raw coverage

Fix a legal target. The probability of missing any particular pair of openings falls faster than the probability of missing a least likely opening. We give a uniform gap between the two rates so the same estimate works after averaging over targets.

**PROVED** There are $J=K\ell(L+1)$ guard and sibling requirements. An initial guard hit supplies the outer paths, so no separate requirement for these is needed. Set $T=B\max(O,t)t$ and $V=TN$. For each requirement $\iota$, let $p_\iota$ be its one-history supply probability. Put $`p_*=\min_\iota p_\iota`$ and $`\alpha=1-p_*`$. Then

$$
1/V\le p_*\le1/T.
$$

Indeed, a matching bucket, owner, slot and code suffice. In a layer with the most owners, a guard requires at least the bucket, owner and slot match. Such a layer exists because there is an initial layer and at least one later layer.

For any two distinct requirements a history supplies at least one with probability at least $p_*+1/(2V)$. If either is a sibling, divergence at its depth supplies it with probability at least $1/T$, since at least one slot diverges there. A disjoint exact slot and code match adds at least $1/V$.

For two guards in the same coordinate, condition on supplying the earlier one. The later slot is still uniform, so the later guard is missed with probability at least $1-1/t$. The same argument works across independent coordinates in either order. The earlier-only hits add at least $p_*(1-1/t)\ge1/(2V)$ to the probability of hitting the later guard.

Set $\beta=\alpha-1/(2V)$. Independence across histories bounds the chance of missing a given pair throughout by $\beta^r$. The union bound for a missing requirement and the first inclusion–exclusion correction therefore give

$$
C_{\rm raw}(r\mid Y)=1-\sum_\iota(1-p_\iota)^r+\varepsilon_r,
\qquad 0\le\varepsilon_r\le\binom J2\beta^r.
$$

Each negative geometric term contributes $-p_\iota^2(1-p_\iota)^r$. Keep just a term with $p_\iota=p_*$. Drop $-2\varepsilon_{r+1}$ and bound the other two errors by their sum. For $A_0=2\binom J2$ this yields

$$
\Delta^2 C_{\rm raw}(r\mid Y)\le -\alpha^r/V^2 + A_0\beta^r.
$$

### Eventual concavity of the paper’s bound curve

The local grant depends on a visit count, so the previous estimate needs one more error term. Compare it with the simpler test requiring a slot match at the correct bucket and owner in each layer, ignoring all depths.

**PROVED** The slot test has $J=K\ell$, $V=T$ and $p_*=1/T$. The guard-pair argument just given applies to these slot hits. The granted test can lose coverage relative to the slot test only if some target owner receives at most $d_0$ visits in its bucket. Such a visit count $Z$ is binomial with success probability at least $t/T$. Since $4^{-Z}\ge4^{-d_0}$ on this event,

$$
\Pr[Z\le d_0]\le4^{d_0}\mathbb E[4^{-Z}]
\le4^{d_0}(1-3t/(4T))^r\le4^{d_0}\beta^r.
$$

The last inequality uses $\alpha=1-1/T$, $\beta=\alpha-1/(2T)$ and $t\ge2$. Summing over $J$ owners bounds the loss. Subtracting a nonnegative loss from the slot curve increases its second difference by at most twice the loss at $r+1$. The same upper estimate thus holds before multiplication by $\tau$ with $A_0=2\binom J2+2J4^{d_0}$.

### Turning the estimates into indices

A common calculation turns either error estimate into a sufficient index for all targets. This uses the slowest decay allowed by the estimates.

**PROVED** In both cases $\beta/\alpha\le1-1/(2V)$. Every $2V$ steps shrink $(\beta/\alpha)^r$ by more than half since $(1-1/(2V))^{2V}\le\exp(-1)<1/2$. Take the least integer $s_0$ with $2^{s_0}>A_0V^2$. For every $r\ge2Vs_0$ we have $A_0(\beta/\alpha)^r<1/V^2$, making the upper estimate strictly negative. Averaging over legal targets and multiplying by positive $\tau$ preserve the sign.

**OPEN** For BGS-CC the signs between the checked range and these sufficient indices remain undetermined. The ranges do not establish the number of sign changes.

## 8. Coverage under the draft routing

To isolate routing, keep the conditional disclosure law fixed at every visit count. Only the probabilities of those counts change.

**DESIGN** Use $Q=2^{40}$ signatures, $h=45$ address bits and a shared prefix of $9$ bits in fixed groups of $20$, with a final group of $16$. Each group draws an independent uniform prefix. Each signature draws an independent uniform suffix. The comparison gives each signature an independent uniform address. Let $R$ count visits to an independent uniform target address. Both laws have mean $\lambda=Q2^{-h}=1/32$.

**PROVED** Let $\sigma_i$ and $\sigma_g$ be the expectations of $C(R)$ under independent and grouped routing. With the [policy weights](../../weights/) $w_r$ of the [routing note, §3](../../../shared-certificate/second-difference/), the identity and the share at index $r$ are

$$
\delta=\sigma_g-\sigma_i=\sum_r w_r\Delta^2 C(r),
\qquad \text{share at }r=\frac{w_r\Delta^2 C(r)}{\delta}\quad(\delta\ne0).
$$

The share measures a contribution to the change. The [overview](README.md) sums these shares at indices $0$ through $3$. Multiplying a curve by $\tau$ multiplies both expectations and the difference by $\tau$. Thus the exact and raw curves have identical shares and log ratios.

**NUMERICAL** At 220 and 280 decimal digits, grouping raises coverage for every set. The two precisions give the same displayed results. The weighted change also agrees with direct subtraction of the two finite expectations within the absolute tail allowance. The log column gives $\log_2(\sigma_g/\sigma_i)$. A combined row reports the exact curve’s change and the paper’s bound curve’s own change to the precision shown.

| Set | Curve | $\sigma_i$ | Change for this curve | Log ratio | Absolute tail bound |
|---|---|---:|---:|---:|---:|
| plain | exact, raw, paper bound | 9.88448138e-4 | 1.04328859e-13 | 1.52273772e-10 | 2e-155 |
| component | exact, paper bound | 3.65976876e-42 | 2.13769298e-50 | 8.42686862e-9 | 2e-155 |
| component | raw | 1.49233331e-34 | 8.71680875e-43 | 8.42686862e-9 | 2e-155 |
| 128s | exact, paper bound | 3.55792712e-47 | 8.77111118e-55 | 3.55657606e-8 | 2e-155 |
| 128s | raw | 6.10644384e-43 | 1.50537928e-50 | 3.55657606e-8 | 2e-155 |
| 192s | exact, paper bound | 1.05700837e-66 | 2.62915080e-74 | 3.58848887e-8 | 2e-155 |
| 192s | raw | 4.02143128e-62 | 1.00027110e-69 | 3.58848887e-8 | 2e-155 |
| 256s | exact, paper bound | 3.47188177e-85 | 1.25936035e-92 | 5.23310704e-8 | 2e-155 |
| 256s | raw | 3.08652766e-80 | 1.11958033e-87 | 5.23310704e-8 | 2e-155 |
| 128f | exact, paper bound | 4.93154436e-45 | 4.99655048e-52 | 1.46171213e-7 | 2e-155 |
| 128f | raw | 1.44282898e-42 | 1.46184791e-49 | 1.46171213e-7 | 2e-155 |
| 192f | exact, paper bound | 2.77500460e-66 | 5.54835922e-73 | 2.88453198e-7 | 2e-155 |
| 192f | raw | 3.02529309e-63 | 6.04878738e-70 | 2.88453198e-7 | 2e-155 |
| 256f | exact, paper bound | 6.52392759e-80 | 1.10161496e-86 | 2.43610046e-7 | 2e-155 |
| 256f | raw | 2.86977596e-76 | 4.84583571e-83 | 2.43610046e-7 | 2e-155 |
| 128-24 | exact, paper bound | 1.29790497e-43 | 1.08954970e-51 | 1.21109633e-8 | 2e-155 |
| 128-24 | raw | 8.16503136e-36 | 6.85428262e-44 | 1.21109633e-8 | 2e-155 |
| 192-24 | exact, paper bound | 9.82679950e-64 | 8.68624911e-72 | 1.27524821e-8 | 2e-155 |
| 192-24 | raw | 6.24963913e-56 | 5.52427292e-64 | 1.27524821e-8 | 2e-155 |
| 256-24 | exact, paper bound | 6.67409637e-83 | 5.92661106e-91 | 1.28111610e-8 | 2e-155 |
| 256-24 | raw | 2.72115133e-75 | 2.41638788e-83 | 1.28111610e-8 | 2e-155 |

**NUMERICAL** Each row below gives the fractions of the change for the exact, raw and paper bound curves to the displayed precision. For the paper’s bound curve the denominator is that bound curve’s own change.

| Set | Curves | $r=0$ | $r=1$ | $r=2$ | $r=3$ |
|---|---|---:|---:|---:|---:|
| plain | exact, raw, paper bound | 9.779319e-1 | 2.188887e-2 | 1.787849e-4 | 4.469149e-7 |
| component | exact, raw, paper bound | 9.592326e-1 | 3.995816e-2 | 7.987861e-4 | 1.034083e-5 |
| 128s | exact, raw, paper bound | 1.142038e-1 | 5.599063e-1 | 2.812457e-1 | 4.171511e-2 |
| 192s | exact, raw, paper bound | 1.144350e-1 | 5.434126e-1 | 2.906639e-1 | 4.770863e-2 |
| 256s | exact, raw, paper bound | 2.896655e-2 | 3.656031e-1 | 4.381449e-1 | 1.450958e-1 |
| 128f | exact, raw, paper bound | 1.253987e-5 | 4.985845e-3 | 1.026740e-1 | 3.545660e-1 |
| 192f | exact, raw, paper bound | 9.998568e-12 | 5.528340e-7 | 3.618669e-4 | 1.727156e-2 |
| 256f | exact, raw, paper bound | 2.564329e-9 | 2.128744e-5 | 3.559967e-3 | 6.375954e-2 |
| 128-24 | exact, raw, paper bound | 9.600580e-1 | 3.916311e-2 | 7.690432e-4 | 9.799451e-6 |
| 192-24 | exact, raw, paper bound | 9.563465e-1 | 4.274624e-2 | 8.951432e-4 | 1.198227e-5 |
| 256-24 | exact, raw, paper bound | 9.605267e-1 | 3.871268e-2 | 7.510675e-4 | 9.457369e-6 |

### Truncation

An absolute error can be small yet exceed the change itself. We compare the truncation bound to every change and treat decimal rounding separately.

**PROVED** All curves are nondecreasing and in $[0,1]$. Adding a history preserves all available openings. Crossing the grant cutoff also preserves coverage because a covered owner already had a slot hit. Successive gains lie in $[0,1]$, so $|\Delta^2 C|\le1$.

Write $G_i(X)=\mathbb E_i[X^R]$ and $G_g(X)=\mathbb E_g[X^R]$ for the visit probability generating functions (PGFs). The [note, §4](../../../shared-certificate/second-difference/) bounds the weight tail. For an expectation, $X^R\ge X^{60}$ on $R\ge60$ when $X>1$. Thus the expectation tail from count $60$ and the weighted change tail from index $58$ are each at most $\max(G_i(X),G_g(X))/X^{60}$ at $X=512$.

**CHECKED** At this $X$, write either generating function as $\prod_j(1+y_j)$ with one factor per independent signature or per group. The exact comparison in [draft.py](draft.py) uses the factors from the note and gives $\sum_j y_j<16$ for each law. Since $1+y\le\exp(y)$ and $\exp(1)<3$, the common bound is below $3^{16}/512^{60}<2\times10^{-155}$.

**NUMERICAL** This is below one part in $10^6$ of every reported draft expectation and change. The following line gives the generating-function estimate before the coarser rational bound.

```text
NUMERICAL routing at 220 and 280 digits through count 59, through weight 57, PGF tail at 512 = 2.39300076940716e-156
```

## 9. Comparison with the paper’s workloads

The paper uses independent addresses and different workloads. Repeating its workload averages gives a separate check of the parameters and the order of the coordinate power and the count average.

**CITED** Section 6, Table 4, PDF p. 24, supplies $Q,h$. Table 6, PDF p. 25, reports “BGS-CC coverage bits $-\log_2\bar\rho$, rounded down to three decimals” for the paper’s upper bound $\bar\rho$. For $K=1$, §5.3, PDF p. 23, gives $\rho=\tau\mathbb E[F(Z)]$ with $Z\sim\mathrm{Bin}(Q,2^{-h}/B)$. For multiple coordinates use Eq. (28) directly.

**DESIGN** Write $\theta$ for the binomial success probability, $2^{-h}/B$ for a single coordinate and $2^{-h}$ otherwise. We use the exact curve through count $59$. Equation (31) in §6, PDF p. 27, bounds the omitted mass by $\binom Q{60}\theta^{60}$.

**NUMERICAL** The last column uses the truncated probability. At both precisions, rounding the bits down as in the paper matches every printed entry. Adding the full tail allowance to the probability before taking logarithms gives the same rounded bits. This checks the reported digits while leaving the paper’s upper bound distinct from the exact probability.

| Set | $\log_2 Q$ | $h$ | Table 6 | Truncated $-\log_2\rho$ |
|---|---:|---:|---:|---:|
| 128s | 64 | 63 | 128.032 | 128.032848 |
| 192s | 64 | 63 | 192.110 | 192.110579 |
| 256s | 64 | 64 | 256.025 | 256.025724 |
| 128f | 64 | 66 | 128.027 | 128.027641 |
| 192f | 64 | 66 | 192.042 | 192.042630 |
| 256f | 64 | 68 | 256.013 | 256.013585 |
| 128-24 | 24 | 22 | 128.018 | 128.018613 |
| 192-24 | 24 | 21 | 192.014 | 192.014720 |
| 256-24 | 24 | 21 | 256.063 | 256.063140 |

## 10. Reproducing the calculation

The main recurrence uses integers until it forms the fixed-count probabilities. Independent checks by enumeration and by a second counting method test the two places where dependence matters, inside an owner and across layers.

### Integer evaluation

The code groups terms with equal avoidance counts and never needs a floating-point matrix power. Clearing denominators also supplies a direct interpretation of the transition rows.

**PROVED** In [local.py](local.py), the condition $`e'_j<e_j`$ replaces capacity $`c_j`$ by $`e_j-1`$ in the coefficient formula. There are no choices if $`e_j=0`$. A branch with $`a=0`$ contributes zero since $`v\ge1`$. The program sums $`h_{a,d}d^{m-v}`$ at fixed $a$ before multiplying by $a^v$.

Define $I(m,v)=\sum_{a,d}h_{a,d}a^vd^{m-v}$ and the row polynomial $R_m(X)=\sum_{v=1}^m\binom mv I(m,v)X^v$. Substitution in the transition cancels $(t-1)^{m-v}$ against the first binomial mass. For each of the $n-m$ other histories there are $N$ codes for each slot, with one slot entering the next target owner. Hence

$$
t^n N^{n+1}\sum_{m'=1}^n M_n(m,m')X^{m'}
=R_m(X)[N(t-1+X)]^{n-m}.
$$

Thus [curves.py](curves.py) can sum the weighted rows by Horner’s rule. The initial-owner distribution contributes denominator $O^n$, so the child denominator is $O^n(t^nN^{n+1})^\ell$. The final transition evaluates the polynomial at one. The bucket average then uses the common history count before raising to the coordinate power.

### Independent checks

The second method uses the sets of openings a visit supplies directly. It avoids the signed sum over missing requirements.

**CHECKED** [crosscheck.py](crosscheck.py) enumerates every plain target and ordered history list through three visits by taking unions of guard sets. For 128f it lists every slot and code at a target owner. By symmetry the target slot can be fixed to the leftmost leaf. Each choice supplies a subset of the two sibling openings and the guard. The program counts unions of these subsets together with the number of histories entering the next target owner. It counts completions backward from the last layer, then averages over buckets. All exact probabilities through count $59$ agree with the forward recurrence.

```text
CHECKED 128f backward count through 59, C(1) 1.16933456066534e-51 C(2) 1.49930874243574e-45 second(0) 1.49930640376661e-45
```

**NUMERICAL** A separate calculation forms each visit polynomial by repeated squaring, keeping the same low coefficients. It takes the ratio of the two direct expectations. The log ratio agrees with the weighted calculation at the displayed precision in both runs.

```text
NUMERICAL 128f direct polynomial products log2_ratio 1.46171213381490e-7
```

**CHECKED** The small tests also enumerate the local avoidance counts, the local grant with a lowered cutoff, the supply estimates for pairs of requirements, the two-layer exception and the binomial tail comparison. A small routing law with a remainder group checks the probabilities and the weighted identity against all address choices.

### Running the checks

The scripts use the Python standard library and the repository’s shared routing module. All calculations are deterministic.

**DESIGN** With Python 3.9 or later and assertions enabled, run `python3 -B check.py` for [the record](selfcheck.out). Run `python3 -B check.py --verify` to compare that record, [summary.json](summary.json), both pages’ tables, the quoted record lines and the numerical statements with the run. The summary status applies to the whole entry, including numerical routing. The fixed-count probabilities and differences use rational arithmetic.

**OPEN** Decimal agreement gives no proof of the last rounded digit. The experiment assumes independent accepted histories, a fresh trial and the ideal forward graph. Whether an adaptive policy preserves that conditional law needs a separate argument. A concrete security reduction must also account for producing unavailable openings, alternative accepted computations and the surrounding signature scheme.
