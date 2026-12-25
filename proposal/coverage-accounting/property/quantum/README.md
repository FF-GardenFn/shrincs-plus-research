# Quantum queries and coverage

A signature reveals values at the address selected by its message digest. How likely is a quantum search to find a fresh input whose digest passes verification and needs only values already revealed at its address?

The searcher can query a whole superposition of inputs before requesting a signature. If signing uses the same random function, even a key drawn in secret can point to a location the searcher has already queried. A signer that tries several keys creates another complication. A rejected input can still be a winning output.

If signing finishes first and every earlier evaluation is excluded, a quadratic query factor times average coverage bounds the win probability. With interleaving and uniform signing, we obtain an upper bound of the conjectured order at six SLH-DSA forest shapes and one reference forest. The constants depend on the signing budget and key space. We give no matching lower bound. These are draft proofs. They have no machine check or outside expert assessment here. The [parameter calculation](PARAMETERS.md) uses rational enclosures.

**Status of these proofs.** They are not machine-checked. They were written by AI models under the author's direction: each part was written by a session, then read line by line and revised by another that did not write it. Nobody outside this work has read them. The interleaved bounds touch an estimate that the literature marks as conjectured, so they should be treated as a claimed proof awaiting an expert reader. Earlier and concurrent proofs with an added randomizer term are listed on [the folder's page](../../README.md); we claim no priority.

## Experiment

**DESIGN** Use the [property game](../README.md#a-game-with-two-parameters) with finite nonempty domains. A random table $H$ gives each pair $z=(u,x)$ of randomizer key $u$ and message $x$ an independent uniform digest in a finite set $\mathcal Y$. There are $L$ keys. Initial data and coins are independent of the table. The only access to its values is through the specified calls.

A quantum query leaves the input unchanged and adds the fixed-length, injectively encoded digest to the response register by bitwise exclusive or. Allow at most $q$ public calls and one classical output pair. Checking the output costs no query and returns no value.

A classical signing request on $x$ returns a selected key. Only selected pairs enter the signing list. Failure loses. Let $d$ list their digests and $A_d$ contain the raw digests that pass verification and need only values disclosed by $d$. A win requires an eligible output with digest in $A_d$. In the shared game an output is eligible exactly when the pair is fresh, meaning absent from the list. Repeated messages can qualify.

For a signing policy $\pi$, let $\mathcal D$ be its random digest list and $Y$ an independent uniform raw digest. When signing succeeds with positive probability, set

$$
s(d)=\Pr[Y\in A_d],\qquad
\sigma_\pi=\mathbb E_\pi[s(\mathcal D)\mid\mathrm{signing\ succeeds}].
$$

The independent target is tested before filtering. The actual output can depend on public answers.

## Signing first

**PROVED** Fix the policy before evaluation. Its choices, including signing inputs, use only signing feedback and independent coins. Complete signing and all preliminary evaluations classically. Count preliminary public calls against $q$. Exclude every pair examined before search, including rejected trials and public evaluations. Condition on positive-probability success determined by signing alone. Then

$$
\Pr[\mathrm{win}\mid\mathrm{signing\ succeeds}]
\le (2q+1)^2\sigma_\pi\le 4(q+1)^2\sigma_\pi.
$$

Fix the preliminary record. Mark untouched inputs independently with probability $s(d)$. One mark query suffices to return a consistent digest from the appropriate set. Comparison with the all-zero oracle and squaring before averaging give the bound. [Proofs §§1–2](PROOFS.md#1-what-remains-random) also treat independent disclosures with a separate search table and monotone coverage.

Use actual successful histories, including repeated pairs. Exclude rejected prefix trials and all preliminary counter trials. Enforce any verifier size test on the raw target.

**PROVED** Let $N$ count signatures and $h$ be the address length in bits. Put $p=2^{-h}$ and let $R$ count visits to an independent uniform target address. With a common independent raw target encoding, a common local rule and the same product law of accepted encodings given every route sequence, write $C(r)$ for the probability of acceptance and coverage after $r$ visits. Then $\sigma_\pi=\mathbb E_\pi[C(R)]$. [Proofs §9](PROOFS.md#9-numerical-and-finite-checks) gives sufficient conditions. The search result needs no common curve.

## The published estimate

**CITED** Hülsing and Kudinov, ePrint 2022/346, §8, Table 1, PDF p. 22, list interleaved target subset resilience (ITSR) as follows.

```text
ITSR             Θ((q + 1)2 · X)                  conjectured ( [BHK+ 19])
```

**DESIGN** We read the estimate as $\Theta((q+1)^2 X)$ with $q$ quantum function calls, $N$ classical challenges and $X$ the probability of covering an independent target with $N$ independent uniform forest disclosures, as in the [caption calculation](../README.md#the-factor-in-the-quantum-estimate).

A digest requests a set of values labelled by address. Inclusion means every target element occurs in the union of the disclosures. Given both key and digest, a simulator can return the key alone or apply the public map and return only the mapped digest. [Proofs §10](PROOFS.md#10-source-passages) gives the interfaces and notation.

## Interleaving on one oracle

**PROVED** Allow at most $N$ adaptive classical requests. After each message is fixed, draw the key secretly, uniformly and independently with replacement and immediately read the digest. Return both key and digest. Let every target pass the verification test and require set inclusion. Let $\sigma_i$ use a full list of $N$ independent raw disclosures. The unconditional win probability $P_{\rm real}$ satisfies

$$
\sqrt{P_{\rm real}}\le(2q+1)\sqrt{\sigma_i}+\sqrt{2Nq/L}.
$$

[Proofs §3](PROOFS.md#3-replacing-secret-trials-on-one-table) replaces a digest only on first signing use. It charges earlier quantum access in squared distance and bounds coverage by a full independent list in the replacement game.

**PROVED** In the Forest of Random Subsets (FORS) each of $k\ge1$ trees has height $a$ and $t=2^a$ leaves. The digest fields are independent. They choose a uniform address and one uniform leaf per tree. Inclusion requires a match in every tree at that address. In the independent law $R$ is binomial with parameters $N,p$, and $X=\sigma_i$ with $C(r)=[1-(1-1/t)^r]^k$. Under the same interleaving,

$$
P_{\rm real}\le (2q+1)^2(1+2q/\sqrt L)^{2k}\mathbb E[R^k]/t^k.
$$

[Proofs §§4–6](PROOFS.md#4-giving-the-target-in-advance) assign each tree to a supplying request. The moment counts assignments in an auxiliary independent experiment.

**PROVED** At $N=2^{40}$, $h=45$, $k=10$, $a=13$ and $L\ge2^{128}$, for every nonnegative integer $q$,

$$
P_{\rm real}\le (103/100)(2q+1)^2X
\le (21/20)(2q+1)^2 X\le (21/5)(q+1)^2 X.
$$

[Proofs §6](PROOFS.md#6-fors-on-a-shared-oracle) combines assignment at small budgets with replacement at large ones.

**PROVED** For uniform interleaving in FORS with $t\ge2$, [Details §§1–4](DETAILS.md) count each tree at its first match. At a chosen message, ordinary draws pay for the fraction of keys with the required matches. For rare outcomes one can prescribe the position and charge earlier queries to its pair. Searching for an exceptional message has a separate cost. The calculation tracks no-progress draws too. For a fixed positive integer tail parameter $\tau$ and query limit $Q\ge q$, let $D_Q$ be the [sum over progress counts](DETAILS.md#4-a-recurrence-for-all-budgets-through-q). Let $\delta=(k+1)3^k2^{-\lfloor10\tau/7\rfloor}$ bound the chance of exceptional counts at one fixed message and target. Then

```math
P_{\rm real}\le (2q+1)^2\{D_Q+[2(Q+N)+1]^2\delta\}.
```

**CHECKED** For every $q$, the resulting multiplier on $(2q+1)^2X$ is at most 1.85 at 128s and 1.09 at 128f. It is at most 1.00012 at 192s, 192f, 256s and 256f. Use $N=2^{64}$ and uniform randomizers of 16, 24 and 32 bytes at the respective strengths. The reference forest above gives at most 1.012 at $L=2^{128}$. The two 128-bit results use $P_{\rm real}\le1$ above their splits. These multipliers use $(2q+1)^2X$ as the baseline. The ratio to $(q+1)^2X$ can be up to four times as large. [Parameters](PARAMETERS.md) gives the splits and separate bounds without that cap.

## Selection on the shared oracle

**PROVED** Commit to $N$ slots, at most $T$ trials in total and the first passing trial in each slot. Failure to complete loses. Trial pairs must be new among trials. After fixing the message, sample secretly with fresh independent coins and read immediately. Given each prior record, every pair has sampling probability at most $1/\ell$ for a fixed $\ell>0$. Tests and slot order use only prior selected digests and independent policy coins. From rejected digests the signer uses and reveals only failure flags. Messages can be adaptive.

Let $\pi_0$ run these tests on independent uniform raw trials regardless of the searcher's decisions. Let $\rho>0$ be its completion probability. If selection uses only a common encoding test enforced at verification, use $\alpha=1$. For fixed groups the first accepted trial sets a nonempty address prefix. Followers must match it. With uniform raw prefixes use $\alpha=2$, including when the encoding test also applies. Then

$$
\sqrt{P_{\rm real}}\le(2q+1)\sqrt{\rho\alpha\sigma_{\pi_0}}+\sqrt{2Tq/\ell}.
$$

[Proofs §7](PROOFS.md#7-secret-trials-with-selection) treats rejected outputs and repeated trials. Replacement counts even rejected trials.

**PROVED** For a separate reduction allow at most $T\ge1$ trials. Draw independent uniform keys with replacement after each trial message is fixed. Let the selector read one digest per trial, use no other table access and select only tried pairs. Fix $w\ge1$ such that every win implies inclusion witnessed by at most $w$ selected pairs. For FORS take $w=k$.

[Proofs §8](PROOFS.md#8-reduction-to-uniform-challenges) uses at most $T$ key-returning ITSR challenges and $q+T$ public calls. If no tried output can win there is no loss. Otherwise the simulation keeps some trials private and pays $1/\eta$ in (9), where $\eta>0$ lower-bounds the conditional probability of coverage with freshness.

## Reference values

**DESIGN** Compare the [independent and grouped routes](../../README.md#notation-and-the-reference-routing) at the [forest parameters](../../curves/fors/) above. Fix groups of $20$ with a last group of $16$. Members of a group share $b=9$ prefix bits. Each group has an independent uniform prefix and each member an independent uniform suffix. Write $\sigma_g$ for grouped coverage.

**NUMERICAL** These are signing-first bounds for independent raw trials, capped at one. The [classical bound](../README.md#a-classical-counting-bound) uses $q+1$ and the quantum bound uses $(2q+1)^2$. The first row gives $\sigma_i$ and $\sigma_g$. Visit sums and generating functions agree as displayed at 220 and 280 decimal digits. [Proofs §9](PROOFS.md#9-numerical-and-finite-checks) bounds truncation separately from rounding.

| $q$ | Independent classical | Independent quantum | Grouped classical | Grouped quantum |
|---:|---:|---:|---:|---:|
| $0$ | 6.23074887489e-40 | 6.23074887489e-40 | 6.23074897606e-40 | 6.23074897606e-40 |
| $1$ | 1.24614977498e-39 | 5.60767398740e-39 | 1.24614979521e-39 | 5.60767407846e-39 |
| $2^{32}$ | 2.67608626535e-30 | 4.59748119637e-20 | 2.67608630880e-30 | 4.59748127103e-20 |
| $2^{48}$ | 1.75379989445e-25 | 1.97460313778e-10 | 1.75379992293e-25 | 1.97460316984e-10 |
| $2^{60}$ | 7.18356436766e-22 | 3.31283433568e-3 | 7.18356448431e-22 | 3.31283438948e-3 |
| $2^{64}$ | 1.14937029883e-20 | 8.48085589934e-1 | 1.14937031749e-20 | 8.48085603706e-1 |
| $2^{65}$ | 2.29874059765e-20 | 1 | 2.29874063498e-20 | 1 |

## Not established

**OPEN** A matching lower bound, the conjecture across parameters, comparable bounds for arbitrary selectors and a signature security reduction remain open here. Distinct public counters need separate treatment under interleaving.

## How to check

Run `python3 -B check.py` for the [record](selfcheck.out). Add `--verify` to compare both records and all four pages with the run. Add `--papers DIR` to check quotations against the page-marked texts. Use Python 3.9 or later with assertions enabled. [Details §6](DETAILS.md#6-finite-tests) gives the exact small games.
