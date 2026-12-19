# Counting covered targets on one random oracle

A signature reveals openings at an address chosen by the message hash. A searcher can query the hash now, ask for signatures later and then output an earlier input whose digest requires only openings that have become available. What is the chance of success when the searcher and signer use the same hash table?

Counting one independent chance per public query and one for the final guess can give too small an answer. The searcher can look for two cells that agree, ask the signer to disclose one and keep the other as a fresh target. Even a cell the signer secretly tried and discarded can win.

For a fixed sequence of groups we can bound success using the whole signing quota. The searcher, acting as the signing host, can choose messages and stop in response to public answers. The correction depends on how many disclosures can suffice for coverage. In the reference example the direct bound saves about $42.71$ bits compared with charging every private trial as a disclosure.

**Status of these proofs.** They are not machine-checked. They were written by an AI model under the author's direction, then read line by line and revised by another session that did not write them. The reviewer recomputed every exact game below with its own code. Nobody outside this work has read them.

## The game

**DESIGN** We study the [selector and coverage game](../README.md#a-game-with-two-parameters) with the key-returning interface of [interleaved target subset resilience](../README.md#the-original-subset-test) (ITSR). The private-trial theorem uses the following hypotheses.

1. A classical random function $H$ assigns independent uniform raw digests to distinct pairs $(u,x)$ of key $u$ and message $x$. The key space $\mathcal K$ has size $K\ge1$. A message is a row and a pair is a cell. Parameters and initial randomness are independent of $H$. Only the calls and replies below reveal information about it.
2. The host may interleave up to $q$ public calls for complete digests and $N$ signing requests, repeat messages and stop at will. Signing returns the selected key. The upper bounds also allow its digest for free except where specified. One final pair wins if never selected, accepted by the verifier and covered by the selected digests. Signing failure loses. We count wins unconditionally.
3. A digest has a uniform $h$-bit address independent of its encoding. The same fixed encoding test applies to signing and verification and passes with probability $\alpha>0$. Coverage depends only on the target encoding and the set of disclosed encodings at its address, by the same deterministic rule everywhere. Adding disclosures preserves coverage. In any list of at most $N$ disclosures, coverage has a witness of size at most $d$, a subset that already suffices. One may take $d=N$.
4. Partition the quota into ordered groups in advance. A leader keeps the first passing encoding. A follower takes the first pass also matching the leader's $b$-bit address prefix, with $0\le b\le h$. Signing uses an initial segment of the schedule. Followers cannot switch groups. There is no group test on the target.
5. For each request the signer draws keys for that message privately, independently and uniformly with replacement, using fresh coins. An optional cap fixed before the request causes loss on exhaustion. An empty eligible set loses. Rejected keys, results and trial counts remain hidden and do not guide later decisions. [Section 1](PROOFS.md#1-hidden-trials) also treats fresh private permutations.

In a forest of random subsets (FORS), an encoding opens one leaf in each of $k$ trees. One supplier per required leaf gives $d=k$. With forced pruning the encoding test limits the size of authentication data. Passing and being covered can be correlated.

**DESIGN** The reference policy $\pi$ fills all $N$ slots, using independent fresh digests on every trial and applying the same selection tests without caps. For an independent raw target, let $R$ count visits to its address and $p=2^{-h}$ be the uniform address match probability. Let $C(r)$ be the probability that the target passes and is covered given $r$ independent accepted encodings there. Write

$$
\sigma_\pi=\mathbb E_\pi[C(R)].
$$

This is the [routing average](../../README.md), denoted by $\sigma_i$ for independent routes and $\sigma_g$ for fixed prefix groups. The actual stopped history may have a different mean.

## Private trials

**PROVED** Put $B=2^b$, $s=1/B$ and $\rho=\alpha s$. Each prefix has $K\rho$ passing cells per row in expectation. A passing cell's category is its prefix. Failures have a separate category. For $\rho<1$ choose $0<\eta<1$ and put

```math
\delta=\min\{1,2B(N+q+1)2^{-\lfloor K\rho\eta^2/3\rfloor}\}.
```

For $\rho=1$ set $\eta=\delta=0$. Define

```math
\begin{aligned}
L&=K\rho(1-\eta),\\%
\theta&=\min\left\{1,\frac{K\rho(1+\eta)}{\max(1,K-N-q)}\right\},&
\lambda&=\min\left\{1,s\frac{1+\eta}{1-\eta}\right\}.
\end{aligned}
```

Write $(q)_j$ for the product of $j$ successive integers descending from $q$, with empty product one. For an argument $z$ put

$$
D_d(q,z)=\sum_{j=0}^{\min(d,q)}\binom dj(q)_j z^j,\qquad
A=\frac{\theta}{\rho}\left(\frac{\lambda}{s}\right)^d D_d(q,\theta/L).
$$

Under hypotheses 1–5,

$$
\boxed{\Pr[\mathrm{win}]\le(q+1)A\sigma_\pi+\delta.}
$$

The allowance $\delta$ covers atypical row counts. For the remaining counts, $\theta/\rho$ pays for bias in the category of a newly exposed target, including a guessed private rejection. The factor $(\lambda/s)^d$ pays for extra matching groups. The polynomial counts earlier public cells later selected by the signer. It is at most $(1+q\theta/L)^d$.

Imagine filling all matching slots with independent disclosures. Replace some of them with the earlier public answers that were selected. Keep a minimal set of replacements that still covers the target. Each retained position is necessary. In an independent list the positions are exchangeable and at most $d$ can be necessary. [Proofs §§1–3](PROOFS.md#1-hidden-trials) justify counting this way before conditioning on the host's choices. They also give a bound for small rows and a comparison with an execution using the full quota.

**PROVED** The same private bound has these special cases.

| Selector | Specialization |
|---|---|
| Uniform ITSR | With $b=0$ and $\alpha=1$, only $D_d(q,1/K)$ remains in $A$. |
| Fixed prefix sharing | With $\alpha=1$, a rejected input can still win at another group's address. |
| Private forced pruning | With $b=0$, a rejected input fails verification. A previously queried pass can be selected. |

## Public counters

**PROVED** Keep hypotheses 1–3 and use $b=0$. Scan distinct counters in a fixed public order for each message until the first pass or exhaustion. A repeat can scan the same row again. The verifier tests the supplied counter alone. Extend the monotone rule to pools of up to $N+q$ disclosures. Write $\sigma_i(n)$ for independent coverage at quota $n$. If $X$ counts passes in $q$ independent raw draws, then $X\sim\mathrm{Bin}(q,\alpha)$ and

$$
\Pr[\mathrm{win}]\le(q+1)\mathbb E[\sigma_i(N+X)].
$$

The pool includes every passing public alternative besides the target. [Section 4](PROOFS.md#4-public-counters) sharpens this by excluding the final guess as a supplier and gives a fallback when the verifier accepts some rejections.

## Exact games

**CHECKED** Signing returns only a key. A valid digest names one of $t$ equally likely leaves. Pruning adds one equiprobable invalid symbol. The prefix row has two slots sharing one address bit. Other rows have one slot and no address bits. “General” clips the applicable displayed bound at one, with $\eta=1/2$ for random private counts. The last column uses a [key-only leaf bound](PROOFS.md#7-exact-games).

| Selector | $K$ | Messages | $t$ | $q$ | Optimum | $(q+1)\sigma_\pi$ | General | Leaf bound |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Uniform | 1 | 5 | 8 | 4 | 1313/2048 | 5/8 | 1 | 1313/2048 |
| Uniform | 2 | 4 | 16 | 4 | 5359/16384 | 5/16 | 15/16 | 12293/32768 |
| Prefix | 2 | 2 | 6 | 2 | 61/288 | 11/24 | 1 | 4/9 |
| Private pruning | 2 | 4 | 10 | 4 | 8619280/19487171 | 5/11 | 1 | 683/1250 |
| Public counters | 2 | 4 | 10 | 4 | 9490480/19487171 | 5/11 | 1 | 683/1250 |

The two uniform optima exceed the bare count by $33/2048$ and $239/16384$. Public counters exceed it by $632675/19487171$. In the prefix game, requiring one signature gives $23/144$ and requiring both gives $13/64$. Choosing when to stop gains $5/576$ over the better fixed length. The proof counts potential slots without requiring the host to take them.

## Reference comparison

**DESIGN** The [reference routing](../../../shared-certificate/second-difference/#draft-fors-parameters) uses $N=2^{40}$, $h=45$, $b=9$, groups of $20$ and a last group of $16$. Its FORS example has $k=10$ trees of height $13$. For this illustration choose $K=2^{128}$, $q=2^{64}$ and $\eta=2^{-54}$.

**PROVED** Asking the uniform ITSR oracle for every private trial can put a winning rejected pair in its transcript. [Section 5](PROOFS.md#5-charging-every-trial) bounds a relaxed game that allows a tried target and removes all its copies from the disclosures. For prefix-only FORS with replacement and total trial cap $T$, this gives $(q+1+T)D_k(q,1/K)\sigma_i(T)$ plus the probability of exceeding the cap.

**CHECKED** The mean number of trials with fresh digests is $534857431331533$. Adding $2^{35}$ gives $T=534891791069901$. The row and additional trial tails each cost at most $2^{-512}$. The direct multiplier satisfies $A<1+2^{-48}$. These are bounds on the coverage event. The table rounds each expression and its negative base-two logarithm to nearest. [Proofs §§6 and 8](PROOFS.md#6-reference-calculation) give the expressions and rational enclosures.

| Quantity | Probability or bound | Bits |
|---|---:|---:|
| Independent factor at $N$ | 6.230748874886e-40 | 130.2377182240 |
| Grouped factor at $N$ | 6.230748976061e-40 | 130.2377182006 |
| Independent factor at the mean trial count | 4.471116504144e-27 | 87.5314234232 |
| Independent factor at $T$ | 4.473481464760e-27 | 87.5306605232 |
| Direct bound including losses | 1.149370317489e-20 | 66.2377182006 |
| All trials including losses | 8.252356052742e-8 | 23.5306186906 |

The all-trials bound is larger by a factor of about $7.17989314\times10^{12}$, or $42.7070995100$ bits. Substitution of the mean alone would leave the trial tail unpaid.

## Scope and checks

**OPEN** A full signature reduction, finer access inside an encoder, quantum queries and regrouping after previews remain outside this result.

Run `python3 -B check.py` to print the [record](selfcheck.out). Run `python3 -B check.py --verify` to compare the record and all numerical statements on both pages with the run. The scripts use the standard library and require assertions. [Section 7](PROOFS.md#7-exact-games) describes how to obtain each optimal policy.
