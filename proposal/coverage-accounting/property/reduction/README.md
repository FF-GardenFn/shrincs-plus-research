# Which trials count when a signer shares an address prefix?

A group of signatures can share a certificate when their bottom keys lie under the same part of a signature tree. The first signature sets an address prefix. For each later signature the signer tries randomizers until an address has that prefix. Which trials must a proof of unforgeability count as disclosures?

Every attempt costs a call to the randomizer generator. Only a selected attempt releases a signature. For a forest of random subsets (FORS), the [generalized message-hash game](../README.md#a-game-with-two-parameters) lets a reduction make one request per signing request while keeping the three hash terms of the multi-instance FORS proof. The messages can be chosen adaptively and can repeat.

A second reduction uses the published key-returning oracle once per trial. Its history includes the rejections. A target is covered when the history supplies every position it requests at its address. We compute this probability for one independent random target in each ideal history. These probabilities give no bound on the advantage of an adversary that chooses its target.

**Status of these proofs.** The published proof of Barbosa et al. is machine-checked. The proofs on these pages are not. They were written once and then read line by line and revised by a second pass that did not write them. Nobody outside this work has read them.

## What the signer and verifier do

**DESIGN** Fix a public, efficiently computable deterministic message hash $H$. Given a randomizer $u$ from a finite nonempty key space $\mathcal K$ and a bitstring message $x$, it returns $(v,I)$. The $h$-bit address $I$ selects a FORS instance. The string $v$ contains $k$ fields of $a$ bits, one per binary tree. The integers $h,k,a$ are positive. Each tree has $t=2^a$ leaves. The big-endian integer $\lambda_j(v)$ in field $j$ selects one leaf. The requested positions are

```math
\mathrm{CM}(v,I)=\{(I,j,\lambda_j(v)):0\le j<k\}.
```

Each position holds an independent uniform secret. A tweakable hash $F$ turns a secret into a leaf. The hash $\mathrm{TRH}$ combines ordered children. The hash $\mathrm{TRCO}$ compresses the ordered tree roots into the instance public key $P_I$. They share a uniform public seed. A tweak identifies the location of each operation as specified in [§1](PROOFS.md#1-keys-and-games). The public key contains the seed, an initialization address and the vector of all $P_I$.

**DESIGN** Commit to a schedule $\pi$ of $N$ signing slots in $J$ nonempty consecutive groups, a prefix length $0\le b\le h$ and a positive trial limit $L$ per follower. Every request takes the next slot, even on a repeated message. The leader of each group uses its first trial. Each follower takes the first trial whose high $b$ address bits match the leader's. A match on attempt $L$ succeeds. Exhaustion ends the experiment with a loss for the forger. Rejected keys, trial counts and timing stay private.

In the real scheme $\mathcal S$, one pseudorandom function (PRF) called $\mathrm{MKG}$ uses a single uniform secret key independent of the forest. Its input encodes the slot, trial number and message injectively. Slots are never reused. In $\mathcal S_{\rm rand}$ a random function replaces this generator. Neither scheme includes the counters in the message hash input.

A signature gives $u$ and each requested secret with its authentication path. The verifier recomputes $H(u,x)$ and hashes the supplied secrets up the paths. It rejects malformed inputs and accepts exactly when the resulting roots compress to $P_I$. It has no group state. A key that the signing loop would have skipped can verify.

## The reduction

**DESIGN** In existential unforgeability under chosen-message attack (EUF-CMA), a forger wins with a valid signature on a message it never queried. In the selected game $\mathrm{Sel}$, the oracle runs $\pi$ with independent uniform trial keys and the same $H$. On success it returns only the selected key and records the selected pair $(u,x)$. Failure ends the game with a loss. The adversary can output any unrecorded pair. It wins if all positions requested by that pair belong to the union of the recorded requests. Target acceptance is unconditional.

**PROVED** For every forger $A$ making at most $N$ classical signing requests, there are reductions $D,B_0,B_1,B_2,B_3$ such that, for the generator query budget $Q=J+(N-J)L$,

```math
\begin{aligned}
\mathrm{Adv}^{\rm EUF\text{-}CMA}_{\mathcal S}(A)
&\le \mathrm{Adv}^{\rm PRF}_{\mathrm{MKG},Q}(D)\\%
&\quad+\mathrm{Adv}^{\rm Sel}_{H,\pi,\mathrm{CM},N}(B_0)\\%
&\quad+\mathrm{Adv}^{\rm SM\text{-}DT\text{-}OpenPRE}_{F,t_F}(B_1)\\%
&\quad+\mathrm{Adv}^{\rm SM\text{-}DT\text{-}TCR\text{-}C}_{\mathrm{TRH},\mathcal H,t_H}(B_2)\\%
&\quad+\mathrm{Adv}^{\rm SM\text{-}DT\text{-}TCR\text{-}C}_{\mathrm{TRCO},\mathcal H,t_C}(B_3).
\end{aligned}
```

Here $\mathcal H$ is the tweakable hash collection. The target counts for leaves, internal nodes and root vectors are $t_F=2^hkt$, $t_H=2^hk(t-1)$ and $t_C=2^h$. The distinguisher $D$ tests the generator. The reduction $B_0$ plays the selected game and $B_1,B_2,B_3$ play the three hash games in order. The PRF term measures distinguishing advantage. Each other term is a win probability. For $\mathcal S_{\rm rand}$ delete the PRF term. Each reduction runs the forger once and pays for its simulation, including setup across the entire address space.

The three hash games use a single function, multiple targets and distinct tweaks. Opening-preimage resistance protects an unopened index even if the reduction must open other indices. Target-collision resistance with a collection protects the inputs at internal nodes and at root compression. [Sections 2–4](PROOFS.md#2-trials-and-failure) show how to use these games even when the forgery supplies secret strings different from those in honest signatures. Section 2 also gives a cutoff term for continued play after failure.

**CITED** [Barbosa et al., 2024/910, §4, Theorem 1, PDF pp. 15–18](PROOFS.md#9-source-passages) use interleaved target subset resilience (ITSR) for the covered case.

**PROVED** With singleton groups, the selected oracle is the key-returning ITSR oracle. The random signer still draws anew on repeated messages. Caching the first signature per message gives the paper's random-function behavior and recovers the four advantage terms and target counts [in §5](PROOFS.md#5-singleton-groups). We give the simulation costs explicitly. [Section 6](PROOFS.md#6-composition-with-a-hypertree) adds a secret-generation PRF and the indexed unforgeability term of a deterministic hypertree. The bound includes a single message-generator term covering every attempt.

## What counting every trial costs

**PROVED** The alternative reduction asks key-returning ITSR for each attempted randomizer and releases only selected signatures. Every trial concerns a queried message. The forged message is fresh even in this longer history, and the union only grows. This replaces the selected term by ITSR at up to $Q$ queries. A [hard total limit](PROOFS.md#7-the-per-trial-alternative) can reduce the budget. A mean trial count cannot serve as that limit.

**DESIGN** For comparison alone, take independent uniform raw trial digests, a fixed completed schedule and an independent uniform target. Put $p=2^{-h}$ and let $R$ count earlier visits to the target address. With $r$ visits, the coverage probability is $C(r)=[1-(1-1/t)^r]^k$. Write $\sigma_g$ and $\sigma_i$ for its mean under grouped and independent routing. The [property page](../README.md#the-factor-in-the-quantum-estimate) identifies the independent mean with the factor in a [conjectural ITSR estimate](PROOFS.md#9-source-passages).

**CHECKED** The [reference routing](../../README.md#notation-and-the-reference-routing) uses $N=2^{40}$, $h=45$ and $b=9$. The [forest](../../../shared-certificate/second-difference/#draft-fors-parameters) has $k=10$ and $a=13$. Groups of 20 end with a group of 16. There are 54975581389 leaders. The uncapped ideal mean is $J+(N-J)2^b=534857431331533$ trials. Charging every slot at the follower mean gives $2^bN=2^{49}$ trials.

**CHECKED** The first row uses only completed selections. The other rows use independent streams of fixed length. The middle row evaluates the factor at the mean count. The last row can represent a stream padded to a hard budget. Neither independent row averages over the number of trials actually consumed.

| History | Coverage probability | Negative base-two logarithm |
|---|---:|---:|
| Selected, $\sigma_g(2^{40})$ | 6.230748976061e-40 | 130.23771820 |
| Every trial, $\sigma_i(534857431331533)$ | 4.471116504144e-27 | 87.53142342 |
| Every trial, $\sigma_i(2^{49})$ | 6.824028937621e-27 | 86.92143480 |

[Section 8](PROOFS.md#8-computing-the-factors) bounds rounding by tracking how many trees still lack their target leaf. The last row is a query budget for the per-trial reduction only if a limit enforces it or the slot caps already imply it. A PRF switch alone gives no independence guarantee for digests. Equal randomizers on the same message give identical digests.

## What remains open

**OPEN** The selected-game advantage remains a term in the bound. Interleaved queries on one shared oracle and quantum search remain [separate problems](../../PROGRAM.md). The proof assumes private trials and fixed slots. It excludes leakage, rollback, adaptive group sizes and changes to the transmitted certificate format.

**OPEN** [Forced pruning](../../curves/bpors-fp/) and [guarded sharing](../../curves/guarded-sharing/) need their own acceptance, coverage and opening rules. Changes to the authenticated structure require new checks on tweaks, target counts and the interface to the hypertree.

## How to check

Run `python3 -B check.py` for the [record](selfcheck.out) or `python3 -B check.py --verify` to compare it and both pages. Add `--papers DIR` to match the quotations against the page-marked texts `2022-346.txt` and `2024-910.txt`. The [finite experiments](finite.py) test the simulations and calculations. The [statement list](statements.py) covers both pages. They do not machine-check the proof.
