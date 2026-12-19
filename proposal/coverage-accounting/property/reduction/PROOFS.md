# From a selected signing history to a forgery bound

The [theorem](README.md#the-reduction) concerns one public key with many bottom instances. Sections 1–5 prove it and give the singleton specialization. Section 6 treats the enclosing signature. Sections 7–8 compare two ways of charging for trials. [Section 9](#9-source-passages) gives the source passages and identifies readings of the printed games.

## 1. Keys and games

**DESIGN** Use the [signer's notation](README.md#what-the-signer-and-verifier-do), with positive integers $h,k,a,N,L$. Every party evaluates the same fixed public function $H$ on bitstring messages and keys in $\mathcal K$. No balance or independence of its outputs is assumed. Requests to signing, generator and game oracles are classical. The public hash is efficiently computable. The games allow the reductions the same local computation as the forger.

In the notation of Barbosa et al. we use $H$ for message compression $\mathrm{MCO}$, $u,x$ for the message key and message $mk,m$, and $\mathcal H$ for the collection THFC. Their $s$ sequences of $\ell'$ instances give $s\ell'=2^h$ here, with the general singleton case in §5. For Hülsing and Kudinov we write $u,x$ for their randomizer $R$ and message $M$, and $\mathrm{TRH}$ for the binary hash they call $H$. In the source games the public parameter can be called $p$ and a target bound $t$. We call these the seed and the target count, reserving $p=2^{-h}$ for an address hit and $t=2^a$ for the leaf count.

Secrets, nodes and instance keys are fixed-length strings of the same positive length. Choose the public seed uniformly, independently of all secrets. Fix an initialization address. At position $\omega=(I,j,\ell)$, where $0\le I<2^h$, $0\le j<k$ and $0\le\ell<t$, sample a uniform secret $\mathrm{sk}[\omega]$ independently. Hash it by $F$ at the leaf tweak for $\omega$. In each tree combine consecutive ordered pairs with $\mathrm{TRH}$ up to the root. Compress the ordered vector of $k$ roots with $\mathrm{TRCO}$ to obtain $P_I$.

A canonical tweak identifies the instance and operation, and for tree nodes also the tree, height and within-level index. A root compression has a single fixed tweak per instance, independent of the path just traversed. A leaf has height zero. All locations are distinct, including across operations. Recomputing a location uses the same tweak. Inputs to the collection at each length use its designated member. If two lengths coincide, require compatibility with that member and retain distinct tweaks. Encodings of ordered tuples are injective. Key generation and verification agree on tweaks, child order, path order and encoding. The verifier rejects malformed keys, secrets or paths. A path supplies exactly $a$ siblings. Process them from the bottom up, taking every left or right choice from the leaf index.

An honest opening hashes to the stored leaf. If the current node is authentic, its stored sibling and the prescribed order reproduce the stored parent at the correct tweak. Induction gives the stored root in each tree, hence the authentic $P_I$ after compression.

**DESIGN** We use the following games, with the interfaces in the [excerpts from §2 of Barbosa et al.](#9-source-passages). All algorithms can retain their private state between stages. The challenge seed has the public seed distribution.

* In SM-DT-OpenPRE the first stage submits distinct tweaks before seeing the seed. For each tweak the challenger independently draws a uniform input to $F$ from the finite secret space. The second stage gets the seed and the images. It can open indices to obtain the corresponding original inputs. It wins by returning a valid unopened index and any input with the challenged image there.
* In SM-DT-TCR-C the first stage can query the target function on a tweak and input, registering that pair and receiving the output. It can also evaluate collection members by the collection oracle. Both oracles use the same hidden seed. Target tweaks must be distinct and disjoint from all collection queries. After the seed is given out, the second stage returns a valid target index and a different input with the same output at that tweak.
* The PRF advantage is the probability of output one with the keyed function minus that probability with a random function of the same domain and range. Replacing this signed difference by its absolute value also gives a bound. In the other games use the probability of winning. Each advantage is for the particular reduction with its actual time and query costs. The subscripts $t_F,t_H,t_C$ bound target lists, $N$ bounds selected calls and $Q$ bounds generator calls as in the [theorem](README.md#the-reduction).

The key-returning interleaved target subset resilience (ITSR) oracle samples a uniform independent $u$ on every query $x$, appends $(u,x)$ to a list $\mathcal T$ and returns $u$. In the selected game the selector supplies the key, with failure terminal. In either game the exact win test on an output $`(u^*,x^*)`$ here is

```math
(u^*,x^*)\notin\mathcal T\quad\land\quad
\mathrm{CM}(H(u^*,x^*))\subseteq
\bigcup_{(u,x)\in\mathcal T}\mathrm{CM}(H(u,x)).
```

We use the inclusion reading documented in [§9](#9-source-passages). The [property page](../README.md#the-original-subset-test) explains the difference from the mapped-output interface. The selector for the generalized game recovers the next slot from the length of its list of selected pairs. A follower recovers its required prefix by evaluating $H$ at the group's recorded leader. Thus it needs no record of rejected trials or hidden signer state.

## 2. Trials and failure

**PROVED** Let $W$ denote the event that the forger returns a valid fresh forgery without any exhaustion. The distinguisher $D$ generates the entire forest and runs $A$ with its public key. For attempted trial $d$ of request $x$ in slot $i$, it asks its single challenge oracle $O$ for

$$
u=O(\operatorname{enc}(i,d,x)).
$$

The encoding $\operatorname{enc}$ uses fixed-width fields large enough for the slot and trial numbers followed by the message in a dedicated generator domain. Start a new slot for every request. Within a slot the trial number strictly increases. Across slots the slot numbers differ. Thus all attempted inputs are distinct, even across groups or identical messages. The distinguisher evaluates $H(u,x)$, uses the actual first-match loop and signs only at the selected positions. It returns one exactly on $W$, checking message freshness against the query list. It returns zero on exhaustion, including when the last allowed trial fails. A match on the last allowed trial succeeds.

The keyed branch is $\mathcal S$ because the challenge uses one uniform generator key throughout, independent of the simulated forest. In the random branch, given the entire past, each new input has a uniform independent answer. This follows by sampling the random function lazily at the unassigned input, even when the decision to ask depends on earlier outputs. Consequently the random branch is $\mathcal S_{\rm rand}$ with independent trial keys. In particular,

$$
\Pr_{\mathcal S}[W]-\Pr_{\mathcal S_{\rm rand}}[W]
=\Pr[D^{\mathrm{MKG}}=1]-\Pr[D^{\rm random}=1]
\le\mathrm{Adv}^{\rm PRF}_{\mathrm{MKG},Q}(D).
$$

There are at most $J$ leader calls and $(N-J)L$ follower calls, accounting for every rejection and the whole failed slot. No other operation queries this generator. Thus $Q$ is a worst-case upper limit. It need not be reached. For example, if $b=0$ every slot succeeds immediately.

The encoding is required only on the generator side. A fixed-width auxiliary input can hold both counters if it is large enough. Otherwise the generator needs a domain that admits the encoding. The verifier still hashes the original message and supplied key.

The argument allows equal *outputs*. In particular $H$ may see the same pair repeatedly. Using only the message and a trial counter that restarts at every signing request would repeat generator inputs. Suppose $\mathcal K$ consists of two keys giving opposite one-bit prefixes and a follower repeats its leader's message. Restarting from the leader's input would force success on the first attempt. With distinct inputs in the random branch the conditional chance of first-attempt success is $1/2$.

**PROVED** Fix $H$, a reached follower's message $x$ and its required prefix $w$, conditional on the past in the random branch. Let $\rho$ be the fraction of keys in $\mathcal K$ for which $H(u,x)$ has address prefix $w$. For the number $T$ of trials spent on this follower,

$$
\Pr[\text{exhaustion}]=(1-\rho)^L,\qquad
\mathbb E[T]=\sum_{d=0}^{L-1}(1-\rho)^d.
$$

Indeed the next trial is reached exactly when all previous trials missed. Sum the reach probabilities, counting the last attempt even on failure. For each passing key and $1\le d\le L$ the probability of selecting that key on trial $d$ is $(1-\rho)^{d-1}/|\mathcal K|$. If $\rho>0$, the uncapped mean is $1/\rho$ by the geometric series. If $\rho=0$, the capped cost is $L$ and the uncapped loop never returns. For an adaptive execution sum the conditional costs weighted by the probability of reaching each slot, averaging over its entering histories. The real PRF need not have these exact means.

In the separate model of independent uniform trial digests a reached follower has success probability $2^{-b}$ on each trial. For a complete uncapped schedule the expected total is $J+(N-J)2^b$ by linearity. With the slot cap the probability of any exhaustion is at most $(N-J)(1-2^{-b})^L$ by summing over the first failed follower. Neither the mean nor this tail estimate is a worst-case PRF budget.

**PROVED** The following variant allows the real interface to report failure and continue. It also covers comparing a longer loop to a truncated one. Require identical generator inputs, answers and feedback under the coupling up to the first cutoff. Write $E_{\rm cut}$ for reaching that cutoff, meaning that the last allowed test missed or that another attempt is needed beyond a total limit.

Let $D_{\rm cut}$ accept immediately on $E_{\rm cut}$ and otherwise test $W$. Every real win either reaches the cutoff or is a truncated win. In the random branch cutoff and truncated success are disjoint. With $W_{\rm cont}$ denoting success for the continuing interface, this gives

$$
\Pr_{\rm real}[W_{\rm cont}]
\le \mathrm{Adv}^{\rm PRF}_{\mathrm{MKG},Q}(D_{\rm cut})
   +\Pr_{\rm rand}[E_{\rm cut}]+\Pr_{\rm rand}[W].
$$

Here both random probabilities use the truncated experiment. The last term is bounded by §§3–4. The distinguisher still uses at most $Q$ calls and learns the cutoff by running the loop itself. This gives no general smallness guarantee for the cutoff term with arbitrary $H$. All forgery probabilities are unconditional.

## 3. The selected history

**PROVED** In the random branch write $W$ for success as above, $`(u^*,x^*)`$ for the output randomizer and message, and $U$ for the union of positions requested by the issued signatures. On well-formed outputs let

```math
E_M=\{\mathrm{CM}(H(u^*,x^*))\subseteq U\}.
```

This is the event about *positions* used in the [§4 proof of Barbosa et al.](#9-source-passages). It need not assert that the secret strings supplied by the forger equal any previously seen strings. Removing $W\cap E_M$ from the winning event is the changed property hop.

The reduction $B_0$ samples the seed and all secrets and gives $A$ the public key. For each signing query $x$ it calls the selected oracle exactly once on $x$. Failure already loses the property game. Otherwise it receives $u$, evaluates $H(u,x)$ and returns $u$ with the honest openings and paths from its forest. It does not learn how many trials the oracle used. All path data are determined by the selected digest and forest. No public output depends separately on the rejected attempts.

Couple the two experiments with the same forest, adversary coins and independent trial keys in slot order. Induct on completed requests. The initial public keys agree. Equal views give the same next request or output. Equal earlier selected pairs give the same group and leader prefix. Testing the same keys with the same $H$ gives the same first success or the same failure. On success the deterministic paths and secrets are identical. In particular, signing $x$ twice uses two calls, even if a group boundary separates them. The list counts both slots even if the two keys coincide. All public computations on $H$ remain consistent. The induction also covers early stopping.

This argument uses only classical messages at the signing interface. If the forger has private quantum state, start with identical states in both runs. Given the same classical history and identical conditional states, its next operation has the same distribution of classical requests or outputs and the same conditional residual states. Identical replies preserve the induction. No bound on the cost of searching with quantum queries follows.

On a valid fresh forgery return $`(u^*,x^*)`$. If play ends with another output, return an arbitrary well-formed pair. On $W$ no query had message $x^*$, so the forged pair is fresh. The oracle recorded exactly the ordered pairs released to the forger. A repeated pair appears once per completed request. Pair freshness tests nonmembership and coverage tests the union, so multiplicity changes neither. Thus

$$
\Pr[W\cap E_M]\le \mathrm{Adv}^{\rm Sel}_{H,\pi,\mathrm{CM},N}(B_0).
$$

A target may use a key the generator could never supply, a later passing key, or an address outside the prefix required for the next slot. The verifier has no such test. The property reduction uses the target's own digest without any prefix or first-match restriction. Pair freshness in the property game is weaker than the message freshness that suffices here. In particular the proof does not exclude rejected pairs from the game's possible outputs. A rejected pair on a signing query could not itself be an EUF-CMA win because its message was queried.

For the [parent page’s uncapped selector](../README.md#a-game-with-two-parameters), run the same reduction with that oracle. Use the same keys up through the capped run. Every capped win uses only successful slots within the cap, so is still a win. No observation of a hidden timeout is needed. This comparison of success events counts nontermination as a loss. A bounded-time game should use the capped selector, since totality or a running time bound for the uncapped one does not follow for general $H$.

## 4. Three unchanged hash reductions

**PROVED** On $W\setminus E_M$ choose the least tree number whose requested position $\omega$ is absent from $U$. This fixes a witness even if several trees lack openings and would give different types of witnesses. Use this deterministic choice throughout. Let $E_F$ mean that the candidate leaf at $\omega$ equals the authentic leaf there. When they differ, let $E_T$ mean equality of the corresponding candidate and authentic tree roots. Restricting both events to the branches where they are used gives the disjoint decomposition

```math
\begin{aligned}
\Pr[W]={}&\Pr[W\cap E_M]+\Pr[W\cap\neg E_M\cap E_F]\\%
&+\Pr[W\cap\neg E_M\cap\neg E_F\cap E_T]\\%
&+\Pr[W\cap\neg E_M\cap\neg E_F\cap\neg E_T].
\end{aligned}
```

In each remaining reduction, run the selection loop locally with fresh uniform keys, with the stated cap and before obtaining any opening. Supply the same public data and issued signatures as in §3. It suffices that the reduction wins on its designated event. On other outcomes, including malformed output or failure, it may give an arbitrary legal-format answer. No reduction guesses a tree, an address or a signing slot.

**PROVED** For $B_1$ submit the list of every leaf tweak in a fixed order before learning the seed. There are $t_F$ distinct targets. The challenger supplies exactly the joint law of the seed and authentic leaves, with the original inputs held for opening. Compute all internal nodes and $P_I$ from these leaves under the revealed seed. For a selected signing digest open precisely the requested indices, caching repeats. Sibling nodes already follow from the leaf list. In particular a rejected digest never causes an opening.

The opened indices correspond exactly to $U$, so there are at most $\min(Nk,t_F)$ opening calls. For the chosen missing index, return its challenge number and the purported secret from the forgery. On $E_F$ it hashes to the challenge image. This works even if the input happens to equal a secret opened at another index. The game tests the index. Therefore

$$
\Pr[W\cap\neg E_M\cap E_F]\le \mathrm{Adv}^{\rm SM\text{-}DT\text{-}OpenPRE}_{F,t_F}(B_1).
$$

**PROVED** For $B_2$, while the seed is hidden, sample the entire secret array. Evaluate all leaves with the collection oracle. Working bottom up, submit the authentic ordered child pair of each internal node to the $\mathrm{TRH}$ target oracle and retain its index, input and answer. Evaluate each final root compression with the collection oracle. There are $t-1$ internal nodes per tree, since one pairing reduces the current node count by one. This gives $t_H$ targets and $t_F+t_C$ collection calls on disjoint locations. Once the seed is revealed, run $A$ with the resulting public key. All signing data are available locally.

On the third event the leaves differ and the roots agree. Walk up the forged path to the first height where its node equals the authentic node. At the preceding height the nodes differed. They occupy the same child slot because both paths use the target leaf index. Hence the forged ordered input differs from the registered pair, irrespective of the sibling. The parent tweak and output agree. Return the registered index and the forged input. Thus

$$
\Pr[W\cap\neg E_M\cap\neg E_F\cap E_T]\le \mathrm{Adv}^{\rm SM\text{-}DT\text{-}TCR\text{-}C}_{\mathrm{TRH},\mathcal H,t_H}(B_2).
$$

**PROVED** For $B_3$ sample the same kind of array before seed disclosure. Use the collection oracle for every leaf and internal node, and register each ordered root vector with the $\mathrm{TRCO}$ target oracle. This gives $t_C$ targets and $t_F+t_H$ collection calls with the same disjointness. After seed disclosure simulate as for $B_2$. On the last event at least the chosen root differs. The encoded root vector differs, yet validity requires its compression to equal $`P_{I^*}`$ at the forged instance $`I^*`$, the index in $`H(u^*,x^*)`$. Return that target index and the forged root vector. Hence

$$
\Pr[W\cap\neg E_M\cap\neg E_F\cap\neg E_T]\le \mathrm{Adv}^{\rm SM\text{-}DT\text{-}TCR\text{-}C}_{\mathrm{TRCO},\mathcal H,t_C}(B_3).
$$

Both collection simulations build the actual forest under the very seed revealed later. The adversary starts only after disclosure. No signing query adds a target or needs a collection query. The simulations use the public functions after disclosure. The stored authentic data, query history and reconstructed verification paths suffice for extraction even on outputs outside the support of signing. Summing the four bounds and adding §2 proves the theorem.

With stored nodes each simulation needs at most one complete forest construction, up to $Q$ trial evaluations locally or inside the selector, and at most $N$ additional selected digest evaluations for the simulator receiving only selected keys. The selector can retain leader digests or recompute one per follower from its transcript. Copying a signature takes $k$ secrets and $ka$ siblings. Verification uses one message hash, $k$ leaf hashes, $ka$ internal hashes and one compression. Store the honest nodes and the query history, and retain the reconstructed path data during this pass. In particular the setup cost grows with the whole address space.

## 5. Singleton groups

**PROVED** If all groups have size one then $J=N=Q$. Every selected call takes the first uniform key. Unconditional acceptance, pair freshness and inclusion give exactly the key-returning ITSR game with the FORS map. The random signer still uses an independent draw for each request.

Let $\mathcal S_{\rm msg}$ use independent uniform secrets and one random function of the message alone, as in our reading of [Listing 3](#9-source-passages). For a forger $A$ against this scheme the bound becomes

```math
\begin{aligned}
\mathrm{Adv}^{\rm EUF\text{-}CMA}_{\mathcal S_{\rm msg}}(A)
&\le\mathrm{Adv}^{\rm ITSR}_{H,\mathrm{CM}}(B_0)
+\mathrm{Adv}^{\rm SM\text{-}DT\text{-}OpenPRE}_{F,t_F}(B_1)\\%
&\quad+\mathrm{Adv}^{\rm SM\text{-}DT\text{-}TCR\text{-}C}_{\mathrm{TRH},\mathcal H,t_H}(B_2)
+\mathrm{Adv}^{\rm SM\text{-}DT\text{-}TCR\text{-}C}_{\mathrm{TRCO},\mathcal H,t_C}(B_3).
\end{aligned}
```

Wrap $A$ in a forger against $\mathcal S_{\rm rand}$ with singleton groups. Forward only the first request for each message. Cache that signature and return it unchanged on repeats. On a first request, conditional on the view, the returned key has exactly the law of a new random-function entry. On repeats, the key, digest and honest signature for the same message are fixed. Induction gives identical views through adaptive stopping. The set of forwarded messages equals the set queried by $A$, so returning its output preserves success in both directions. Apply the random-branch bound to this wrapper in all four reductions.

Only distinct messages cost ITSR calls, at most $N$. Removing duplicate pairs preserves both pair membership and the union. Caching across general groups could skip a leader or reuse a key under the wrong prefix. The keyed signer still pays for its PRF switch.

The argument also gives the inequality for any positive finite instance count $n_{\rm inst}$. Let $H$ return an index in that set. No singleton step reads address bits. Order the instances and repeat the same registrations once per instance. With $n_{\rm inst}=s\ell'$ in the paper's notation, the correspondence with [Theorem 1, §4, PDF p. 15](#9-source-passages) is

| Advantage | Input or target list |
|---|---|
| ITSR for message compression and the position map | $H,\mathrm{CM}$ with the key-returning oracle |
| SM-DT-OpenPRE for $F$ | $t_F=n_{\rm inst}kt$ leaf tweaks |
| SM-DT-TCR-C for $\mathrm{TRH}$ in $\mathcal H$ | $t_H=n_{\rm inst}k(t-1)$ ordered child pairs |
| SM-DT-TCR-C for $\mathrm{TRCO}$ in $\mathcal H$ | $t_C=n_{\rm inst}$ ordered root vectors |

This recovers the four terms and counts. The time accounting here is the cost of $A$, the cache and the simulation in §4. Building all instances can dominate the time of $A$, so the running-time comparison in the paper is outside this claim.

## 6. Composition with a hypertree

**DESIGN** Use ordinary indexed composition as in [§6 of Barbosa et al.](#9-source-passages). Let $\mathcal X$ be a hypertree with uniform secret elements sampled independently of each other, the forest and the public seed, and $2^h$ bottom indices. It shares the forest's public seed and collection, including any one-time public-key compressor. All upper tweaks are disjoint from all forest tweaks. At a fixed seed and initialization address, both root computation and signing are deterministic functions of the secret array and their explicit inputs. Signing has no mutable state. At index $I$ it authenticates the instance key $P_I$.

The full public key exposes the seed and upper root. The full verifier rejects malformed inputs and reconstructs a candidate $`P^*`$ from the bottom signature. It checks the upper signature on $`P^*`$ at the same index $`I^*`$ derived from the submitted randomizer and message. It has no stored vector against which to check $`P^*`$.

Use the indexed game for existential unforgeability under non-adaptive generic chosen-message attack (EUF-NAGCMA) for $\mathcal X$. Before seeing the public key, choose the entire ordered message list with access to the hidden-seed collection oracle. The reduction uses only non-hypertree tweaks and submits exactly $2^h$ messages. Receive the public key and one signature at each listed index. A win requires an in-range index and a valid signature on a message different from the listed message there.

If message hashing also takes the public seed and root, take the bottom message to be an injective encoding of that public context and the external message. Use this same bottom message throughout the random signing and property simulations. Define $H$ on this extended domain in advance. For the fixed context of an execution, external message freshness implies bottom message freshness. The bottom adversary can form the encoding after generating the upper key. This uses a property game on the extended domain, without programming a challenger to accept a correlated public parameter. With plain $\mathrm{MCO}$ the external message itself suffices. In either case the generator encoding in the real signing loop is fixed in advance and injective in the slot, trial and external message for each fixed context.

**PROVED** Let $\mathcal P$ be this composition with independent secret keys for $\mathrm{SKG}$, the generator of all secret elements, and $\mathrm{MKG}$. Take both generator keys uniform and independent of the public seed. Assign each logical secret across both structures a distinct $\mathrm{SKG}$ input computable from public parameters, seed and location before computing the upper root. The random-function range is the secret space. Neither generator key has any other use. Write $q_S$ for the number of those locations, including the $t_F$ forest locations. The forger $A$ has the same query budget and termination rule as in the [theorem](README.md#the-reduction). There are reductions $D_S,D_M,A_M,A_X$ such that

```math
\begin{aligned}
\mathrm{Adv}^{\rm EUF\text{-}CMA}_{\mathcal P}(A)
&\le \mathrm{Adv}^{\rm PRF}_{\mathrm{SKG},q_S}(D_S)
+\mathrm{Adv}^{\rm PRF}_{\mathrm{MKG},Q}(D_M)\\%
&\quad+\mathrm{Adv}^{\rm EUF\text{-}CMA}_{\mathcal S_{\rm rand}}(A_M)
+\mathrm{Adv}^{\rm EUF\text{-}NAGCMA}_{\mathcal X,\mathcal H}(A_X).
\end{aligned}
```

Apply the four random-branch terms of the theorem to $A_M$. There is only one message-generator charge. The argument follows the roles of the games in [Theorem 3, inequalities (4)–(6) of Hülsing and Kudinov](#9-source-passages), using the modular split of [Theorem 4 of Barbosa et al.](#9-source-passages).

* **Secret generation (4).** In the real game $D_S$ supplies the secret array by querying its PRF oracle once per location and retaining the values. It samples the other key and runs the complete scheme, returning the win bit. Recomputations read the same array entry. In the random branch the array consists of independent uniform strings. The difference is bounded by the first term. Failed address tests never need new secret elements.
* **Message generation (5).** With the random secret array $D_M$ supplies every trial from its oracle, including the failures, and returns the win bit. The proof of §2 applies with the additional deterministic upper signing step. The difference is bounded by the second term. In the resulting game both structures have independent uniform secret arrays and the signer has independent trial keys. Write $W_{\rm full}$ for a valid fresh full forgery without exhaustion in this game.
* **Authentic instance key.** In that game let $E_X$ mean $`P^*\ne P_{I^*}`$. On a fresh valid forgery outside $E_X$ the bottom signature verifies against the actual vector. Given the bottom public key, $A_M$ samples independent upper secrets and computes the upper public key using the public seed from the bottom challenger. It gives the resulting full public key to $A$. For every request it forwards the bottom message once to its signing oracle, respects termination and appends the upper signature on the actual $P_I$ at the selected index. It learns $I$ from the returned key and the message. The simulated distribution is exact. Return the forged bottom message and bottom signature. On $W_{\rm full}\cap\neg E_X$ the candidate key matches and the forwarded message is fresh. This proves the third term.
* **Changed instance key.** Before seed disclosure $A_X$ samples all forest secrets. It obtains all leaves, internal nodes and compressed keys by $t_F+t_H+t_C$ collection queries on forest tweaks only. It submits the list of all $P_I$ in index order. The hidden seed used for every collection answer is the one revealed in the upper key. After receiving the upper public key and indexed signatures it runs $A$, simulates selection locally with independent keys, makes the selected bottom signature and attaches the list signature for that index. Fixed-index repeats have the correct law by determinism. Only the list of instance keys must be fixed in advance. The external messages and group prefixes can wait until after this stage. On $W_{\rm full}\cap E_X$ return $`(P^*,\text{upper signature},I^*)`$. Full validity and inequality at that index give an indexed win, even if another index holds $P^*$. This proves the last term.

On other outcomes, including malformed outputs or local exhaustion, $A_M$ and $A_X$ can give arbitrary formatted replies to their challengers. If the bottom oracle ends its game on failure, its reduction loses there. Summing the two disjoint contributions to $\Pr[W_{\rm full}]$ and the two signed differences proves the inequality. The simulations pay for the upper computations and indexed list in addition to the bottom costs in §4.

**PROVED** The coverage step corresponding to (6) can also precede the indexed split. In this order use a separate selected-game adversary. It samples both secret arrays and the seed, computes the public context and uses the selected oracle once per bottom request. It appends the authentic indexed signature to each reply. On any formatted full output it forwards the pair of randomizer and encoded message, **without checking validity against the bottom vector**. Use an arbitrary formatted pair otherwise.

The coupling of §3 extends because the upper responses are deterministic given the sampled state. Thus every covered full win transfers, even on $E_X$. Of the remaining full wins, those on $E_X$ transfer to $A_X$. For the rest, $A_M$ preserves the same selected history and the same forged bottom positions. They fall under exactly the three uncovered cases in §4.

**DESIGN** The comparison with [Hülsing and Kudinov, §7.2, PDF pp. 20–21](#9-source-passages) concerns the roles of the games. Their WOTS-TW is a variant of the Winternitz one-time signature using tweakable hashes. After the two generator switches, the present proof uses addressed positions for coverage. Literal reuse of secret strings alone need not imply inclusion of positions.

| Earlier proof | Treatment here |
|---|---|
| Binary trees and FORS root compression | With an authentic instance key the two collision reductions of §4 suffice when the chosen missing leaf differs. A changed instance key goes to the upper game. |
| One-time public-key compression and one-time forgery | The upper term covers every way of authenticating a changed instance key. |
| FORS leaf second preimages and the final opening case | An unopened index with a matching leaf wins OpenPRE whether the supplied secret equals the original or gives a second preimage. |

These arguments need no equality between intermediate events in the two proofs. Sharing the transmission of certificate bytes would require its own parsing and reconstruction argument.

## 7. The per-trial alternative

**PROVED** Replace only $B_0$ by $B'_0$. For every attempted trial ask the ordinary ITSR oracle on the current message, compute the digest from the returned key and perform the first-match loop locally. Every query gets a new uniform draw even when the message repeats. The forger sees precisely the random-branch replies. If a follower exhausts its attempts, stop the forger and output the last queried pair. That pair fails freshness, so the simulator loses even though ordinary ITSR has no failure command. Otherwise use the output rule of §3. Its ITSR transcript contains every selected pair and possibly more. Each query concerned a signing request, so $x^*$ is fresh even in that longer transcript. Inclusion is monotone under the extra entries. Thus

$$
\Pr[W\cap E_M]\le \mathrm{Adv}^{\rm ITSR}_{H,\mathrm{CM},Q}(B'_0).
$$

This simulation requires a returned key. A mapped set alone does not in general supply the key to put in the signature. The extra entries also explain why this is a statement about EUF-CMA wins. A winning output in the selected game might reuse a rejected pair and lose freshness in this alternative.

For example, take one address bit, a one-bit key equal to the address, one tree always requesting leaf zero, and $b=1$. Use groups of sizes two and one with $L=2$. In key-message order the trials can be $(1,0),(0,1),(1,1),(0,0)$. Only $(0,1)$ is rejected. Its position is supplied by $(0,0)$, so $(0,1)$ wins against the selected list but fails pair freshness against the longer list. Its message was queried, which excludes this output from the EUF-CMA implication.

**PROVED** Suppose the signer also ends play with a loss before it would exceed a total of $Q_{\rm tot}$ trials. Both PRF and per-trial budgets become $\min(Q_{\rm tot},Q)$. Each of those simulators can count attempts. On a cutoff with no ordinary query yet made, an arbitrary pair loses against the empty union since $k>0$.

The selected oracle can retain the slot cap alone. First switch the generator in the doubly capped game. Couple this random run to a random run with only slot caps, using identical coins until another attempt would exceed the global budget. Every win under the extra limit is a win without it on the same coins. Apply §§3–4 to the latter run. This bounds the selected term without learning private trial counts. Equivalently, apply the containment just to the covered event and have the three local hash reductions enforce both limits themselves.

For a signer with no global limit, charging a smaller budget by truncation requires the extra cutoff term of §2. Substituting the expected number of trials for a worst-case query budget has no such justification.

## 8. Computing the factors

**PROVED** Only for this comparison assume independent uniform raw trial digests, a fixed schedule with every slot requested unless signing fails and an independent uniform target. A leader's prefix is uniform. Imagine sampling independent trial streams for all slots before any failures occur. The distribution of follower trial counts given all leader prefixes is the same for every prefix vector, since every independent attempt has the same prefix match probability. Conditioning on a particular first success restricts earlier prefixes and the passing prefix alone. All selected suffixes and leaf fields remain independent and uniform.

Consequently, conditioning on completion under fixed trial limits leaves the selected law unchanged whenever that completion has positive probability. The condition depends only on the trial counts. A stopping rule based on disclosed values need not have this property. In the independent rows we use an unconditioned stream of fixed length, including unused draws if padded. No independence is asserted after conditioning that stream on how many trials were consumed.

At the target address each tree misses its specified leaf on all $r$ visits with probability $(1-1/t)^r$. Independence across trees gives the [coverage curve](README.md#what-counting-every-trial-costs). Let $\alpha=2^{-b}$ be the prefix match probability and $c_\eta$ the size of group $\eta$. For $m$ independent routes and for the grouped schedule, respectively, the probability generating functions $G(z)=\mathbb E[z^R]$ are

$$
G_i(z)=(1+p(z-1))^m,\qquad
G_g(z)=\prod_{\eta=1}^J\left[1-\alpha+\alpha\left(1+\frac{p}{\alpha}(z-1)\right)^{c_\eta}\right].
$$

Each independent route hits with probability $p$. Each group matches the prefix with probability $\alpha$, then hits independently per suffix with probability $p/\alpha$. Groups are independent given the target, with the same resulting law for every target. Expanding the outer power of $C$ and averaging gives two expressions for either mean $\sigma$, where $[z^r]$ extracts a coefficient.

```math
\sigma=\sum_{r\ge0}[z^r]G(z)\,C(r)
=\sum_{e=0}^k(-1)^e\binom{k}{e}G((1-1/t)^e).
```

**CHECKED** If the coefficient sum is stopped before $r=180$, its omitted mass is at most $G(11)/11^{180}$, since $11^{R-180}$ is at least one when $R\ge180$ and $0\le C(r)\le1$. For the independent rows $10mp\le160$. For the grouped row $\sum_\eta\alpha[(1+10p/\alpha)^{c_\eta}-1]<1$ by rational arithmetic. Applying $1+y\le\exp(y)$ to each factor gives the common truncation bound $3^{160}/11^{180}<10^{-110}$.

**PROVED** A separate calculation gives bounds without truncation or cancellation. Track how many trees still need their target leaf. One hit at the address changes the number from $\mu$ to $\nu$ if exactly $\nu$ of the $\mu$ missing trees miss again. This gives a transition matrix $V$ with rows indexed by the starting count and columns by the ending count.

$$
V_{\mu,\nu}=\binom{\mu}{\nu}(t-1)^\nu/t^\mu
\quad(0\le \nu\le\mu\le k).
$$

All other entries are zero. For any transition matrix $Z$, write $\Phi_\theta(Z)=(1-\theta)\mathrm{Id}+\theta Z$ for applying it with probability $\theta$ and otherwise using the identity. An independent slot has matrix $\Phi_p(V)$. For a group, first decide whether its prefix matches, then apply a suffix test per slot, giving

```math
\Phi_\alpha\!\left(\Phi_{p/\alpha}(V)^{c_\eta}\right).
```

Multiply the matrices in schedule order. The entry in row $k$, column zero of the product is the desired coverage probability. Equal groups can be powered together, followed by the last partial group. Independent routing takes the $`m`$th power of its slot matrix.

In [the integer calculation](intervals.py), round down each entry after forming the initial matrix, after mixing and after every matrix product. Each operation is monotone in nonnegative entries, so all entries remain lower bounds. Each exact row sums to one. Subtracting all the other lower bounds from one gives an upper bound for the entry of interest.

For the negative base-two logarithm, check that the same power of two scales both positive endpoints into $[1,2)$ and apply that scaling. Repeatedly square the interval, rounding outward. If the square lies wholly at or above two, record a one and halve the interval with outward rounding. If it lies below two, record a zero. Stop without certifying a digit if the endpoints disagree. Each step doubles the logarithm and subtracts its integer part, so the recorded bits are successive binary fractional digits of the normalized logarithm. Bound the remaining fraction by one unit in the last place. Undo the initial shift and reverse the bounds on negation.

**CHECKED** With grid spacing $2^{-384}$ the three probability intervals have width below $10^{-100}$. All 64 binary digit decisions agree across the endpoints in each row. Both ends round to the displayed probabilities and logarithms. The finite generating-function sum at 220 and 280 decimal digits gives values inside these bounds.

**CHECKED** The small experiments compare the trial table, the selected responses and an ordinary stream, including adaptive repeats, last-trial success and failure. They also test the singleton cache, the four witnesses, first path agreement at different heights, both generator switches, the indexed split and the coverage calculations against exhaustive enumeration. The [record](selfcheck.out) gives the sizes. The small indexed signer tests the interface only.

## 9. Source passages

Each block quotes a continuous passage from the indicated PDF page. The formulas in §§1–8 use the names in §1. Our readings of the games are marked separately.

### Hülsing and Kudinov, ePrint 2022/346

**CITED** In §7.2, Theorem 3, PDF p. 20, write $S_\beta$ for the probability of success in game $\beta$ and $\mathrm{InSec}$ for the maximum advantage at the stated time and query budgets. Here $\xi$ is time, $q_1$ is the budget in (4) and $q_s$ counts signing queries. The paper denotes the secret and message generators by $\mathrm{PRF}$ and $`\mathrm{PRF}_{\rm msg}`$ and the message hash by $`H_{\rm msg}`$. The three inequalities transcribe as

```math
\begin{aligned}
|S_0-S_1|&\le\mathrm{InSec}^{\rm prf}(\mathrm{PRF},\xi,q_1) &&\text{(4)}\\%
|S_1-S_2|&\le\mathrm{InSec}^{\rm prf}(\mathrm{PRF}_{\rm msg},\xi,q_s) &&\text{(5)}\\%
|S_2-S_3|&\le\mathrm{InSec}^{\rm itsr}(H_{\rm msg},\xi,q_s) &&\text{(6)}.
\end{aligned}
```

**CITED** [§2.1, insecurity, PDF p. 4](https://eprint.iacr.org/2022/346.pdf#page=4)

```text
ePrint 2022-346, PDF page 4
Here we define the insecurity of a property Prop for parameter p (which
usually denotes the number of targets) of (tweakable) hash function F against time-ξ adversaries as
the maximum success probability for finding games or maximum advantage for distinguishing games
of any such adversary
```

**CITED** [§3, name of WOTS-TW, PDF p. 7](https://eprint.iacr.org/2022/346.pdf#page=7)

```text
ePrint 2022-346, PDF page 7
SPHINCS+ [BHK+ 19] developed its own variant of the Winternitz OTS. However, the authors
never explicitly defined that variant. Since the flaw in the SPHINCS+ security proof was in the
proof for their WOTS scheme, we give a separate description of the scheme in this section. As the
distinguishing feature of this variant is the use of tweakable hash functions, we call it WOTS-TW.
```

**CITED** [§7.1, upper authentication, PDF p. 19](https://eprint.iacr.org/2022/346.pdf#page=19)

```text
ePrint 2022-346, PDF page 19
Binary trees and WOTS-TW signature schemes are used to construct a hypertree structure.
WOTS-TW instances are used to sign the roots of binary trees on lower levels. WOTS-TW instances
on the lowest level are used to sign the public key of a FORS (Forest of Random Subsets) few-time
signature scheme instance.
```

**CITED** [§7.1, randomizer and public context, PDF p. 19](https://eprint.iacr.org/2022/346.pdf#page=19)

```text
ePrint 2022-346, PDF page 19
First, a pseudorandom
value R is prepared as R = PRFmsg (SKprf , OptRand, M ) using a dedicated secret key element
SK.prf and the message. This function can be made non-deterministic initializing the value OptRand
with randomness. The R value is part of the signature. Using R, we calculate the index of the
FORS key pair with which the message will be signed and the message digest itself: (MD||idx) =
Hmsg (R, PK.seed, PK.root, M ).
```

**CITED** [§7.2, Theorem 3, replacement games, PDF p. 20](https://eprint.iacr.org/2022/346.pdf#page=20)

```text
ePrint 2022-346, PDF page 20
We start with GAME.0 which
is the EU-CMA experiment for SPHINCS+ . Now consider a GAME.1 which is GAME.0 but the
experiment makes use of a SPHINCS+ version where all the outputs of PRF, i.e., the WOTS-TW
and FORS secret-key elements, get replaced by truly random values.
    Next, consider a game GAME.2, which is the same as GAME.1 but in the signing oracle
PRFmsg (SK.prf, ·) is replaced by a truly random function.
    Afterwards, we consider GAME.3, which differs from GAME.2 in that we are considering the
game lost if an adversary outputs a valid forgery (M, SIG) where the FORS signature part of SIG
contains only secret values which were contained in previous signatures with that FORS key pair
obtained by A via the signing oracle.
```

**CITED** [§7.2, Theorem 3, inequalities (4)–(6), PDF p. 20](https://eprint.iacr.org/2022/346.pdf#page=20)

```text
ePrint 2022-346, PDF page 20
GAME.0       GAME.1
                  |SuccA      − SuccA      | ≤ InSecprf (PRF, ξ, q1 ),                     (4)
                       GAME.1        GAME.2
                  |SuccA       − SuccA      | ≤ InSecprf (PRFmsg , ξ, qs ),                (5)
                  |SuccGAM
                       A
                           E.2
                               − SuccGAM
                                     A
                                         E.3
                                              | ≤ InSecitsr (Hmsg , ξ, qs ),               (6)

where q1 < 2h+1 (kt + l) and qs is the number of signing queries made by A.
```

**CITED** [§7.2, binary trees (7), PDF p. 21](https://eprint.iacr.org/2022/346.pdf#page=21)

```text
ePrint 2022-346, PDF page 21
Consider GAME.3.1 in which the game is lost if there is a second preimage contained in the
forged signature for an input of H in a binary tree.
```

**CITED** [§7.2, FORS compression (8), PDF p. 21](https://eprint.iacr.org/2022/346.pdf#page=21)

```text
ePrint 2022-346, PDF page 21
Now we introduce GAME.3.2 which is different from GAME.3.1 in that we are considering the
game lost if a second preimage for Thk is contained in the FORS tree nodes computed while verifying
the forged signature.
```

**CITED** [§7.2, one-time compression (9), PDF p. 21](https://eprint.iacr.org/2022/346.pdf#page=21)

```text
ePrint 2022-346, PDF page 21
Next the GAME.3.3 is considered lost if a second preimage for Thl is contained in the WOTS-TW
public keys computed from the forged signature.
```

**CITED** [§7.2, leaf inputs (10), PDF p. 21](https://eprint.iacr.org/2022/346.pdf#page=21)

```text
ePrint 2022-346, PDF page 21
The GAME.3.4 is lost if there is a second preimage in the forged signature for some input for F
outside the WOTS-TW instances, i.e., in as a FORS signature value.
```

**CITED** [§7.2, one-time forgery (11), PDF p. 21](https://eprint.iacr.org/2022/346.pdf#page=21)

```text
ePrint 2022-346, PDF page 21
So the only case left to hop to GAME.4 is a WOTS-TW forgery for one out of d < 2h+1 instances.
```

**CITED** [§7.2, opening case (12), PDF p. 21](https://eprint.iacr.org/2022/346.pdf#page=21)

```text
ePrint 2022-346, PDF page 21
Here we note that we cannot use the SM-PRE bound as the reduction is an instance of a
T-openPRE game as introduced in [BH19a], i.e., the reduction needs to know some preimages.
```

**CITED** [Appendix A, Definition 11, mapped output and subset test, PDF p. 30](https://eprint.iacr.org/2022/346.pdf#page=30)

```text
ePrint 2022-346, PDF page 30
Let O(·) be an oracle which on input of an α-bit message Mi samples a key Ki ←$ K
and returns G(Ki , Mi ). The adversary A is allowed to query the oracle with messages of its choice.
Denote the number of queries with q. Then,
                                               O(·) n
                   Succitsr
                       H,q (A) = Pr[(R, M ) ← A    (1 )
                                          q
                                          [
                        s.t. G(K, M ) ⊆                               / {(Kj , Mj )}qj=1 ],
                                                G(Kj , Mj ) ∧ (K, M ) ∈
                                          j=1
```

**CITED** [§8, Table 1, ITSR row, PDF p. 22](https://eprint.iacr.org/2022/346.pdf#page=22)

```text
ePrint 2022-346, PDF page 22
ITSR             Θ((q + 1)2 · X)                  conjectured ( [BHK+ 19])
```

**DESIGN** We read the output key and the key tested in Definition 11 as the same randomizer $u$, following the pair test on PDF p. 30. Its oracle returns the mapped result. Our signing simulations require a key. We use the [parent page's transcription](../README.md#the-factor-in-the-quantum-estimate) of the factor in Table 1 only for comparison.

### Barbosa et al., ePrint 2024/910

**CITED** [Keywords accompanying the abstract, PDF p. 1](https://eprint.iacr.org/2024/910.pdf#page=1)

```text
ePrint 2024-910, PDF page 1
Formal Verification · Machine-Checked Proofs
```

**CITED** [§6, conclusion of the proof, PDF p. 29](https://eprint.iacr.org/2024/910.pdf#page=29)

```text
ePrint 2024-910, PDF page 29
This completes the formal verification of the security of SPHINCS+ .
```

**CITED** [§2, Figures 1–2, key-returning oracle, PDF p. 5](https://eprint.iacr.org/2024/910.pdf#page=5)

```text
ePrint 2024-910, PDF page 5
1:      k ←$ U(K)
2:      T ← T || (k, x)
3:      return k
```

**CITED** [§2, predicate below the figures, PDF p. 5](https://eprint.iacr.org/2024/910.pdf#page=5)

```text
ePrint 2024-910, PDF page 5
S|T|−1
  KHF (k, x, T) = (k, x) ̸∈ T ∧ MAP(KHF(k, x)) ∈
IBMAP                                                   i=0        MAP(KHF(T[i][0], T[i][1]))
```

**CITED** [§2, Figures 3–4, random-function table, PDF p. 5](https://eprint.iacr.org/2024/910.pdf#page=5)

```text
ePrint 2024-910, PDF page 5
1:     if b then
2:   b′ ← AOPRFKHF .Query .Distinguish()            2:         if m.[x] = ⊥ then
3:   return b′                                      3:             y ←$ U(Y)
                                                    4:             m.[x] ← y
                                                    5:         y ← m.[x]
                                                    6:     else
                                                    7:         y ← KHF(k, x)
                                                    8:     return y
```

**CITED** [§2, signed PRF advantage, PDF p. 5](https://eprint.iacr.org/2024/910.pdf#page=5)

```text
ePrint 2024-910, PDF page 5
Moreover, the advantage of any adversary A against PRF is defined as follows.
                        h                  i      h                  i
      AdvPRF
          KHF (A) =  Pr   GamePRF
                              A,KHF (0) = 1  − Pr   GamePRF
                                                        A,KHF (1) = 1
```

**CITED** [§2, collection members, PDF p. 6](https://eprint.iacr.org/2024/910.pdf#page=6)

```text
ePrint 2024-910, PDF page 6
containing a single
THF for each possible length of the input messages.
```

**CITED** [§2, common seed, PDF p. 6](https://eprint.iacr.org/2024/910.pdf#page=6)

```text
ePrint 2024-910, PDF page 6
a single, uniformly random (public) pa-
rameter is considered throughout (single-function)
```

**CITED** [§2, validity of the targets, PDF p. 6](https://eprint.iacr.org/2024/910.pdf#page=6)

```text
ePrint 2024-910, PDF page 6
VQSt is a predicate that validates the adversary’s behavior by checking whether
(1) the number of targets is less than or equal to t, (2) the provided index i is a
valid index into the target list(s), and (3) the target tweaks are distinct from each
other and, in case the relevant collection is considered, from the tweaks issued to
the collection oracle.
```

**CITED** [§2, Figure 5, collision test, PDF p. 7](https://eprint.iacr.org/2024/910.pdf#page=7)

```text
ePrint 2024-910, PDF page 7
4:   AOTCRTHF .Query, OCTHFC .Query .Pick()
5:   i, x′ ← A.Find(p)
6:   tw, x ← OTCR.T[i], OTCR.X[i]
7:   return x ̸= x′ ∧ THF(p, tw, x) = THF(p, tw, x′ )
                        ∧ VQSt (i, OTCRTHF .T, OCTHFC .T )
```

**CITED** [§2, Figures 6–7, target and collection queries, PDF p. 7](https://eprint.iacr.org/2024/910.pdf#page=7)

```text
ePrint 2024-910, PDF page 7
Query(tw, x)                                                  Query(tw, x)
 1:   y ← THF(p, tw, x)                                        1:   y ← THFC|x| (p, tw, x)
 2:   T, X ← T || tw, X || x                                   2:   T ← T || tw
 3:   return y                                                 3:   return y
```

**CITED** [§2, Figures 10–11, leaf challenges and openings, PDF p. 8](https://eprint.iacr.org/2024/910.pdf#page=8)

```text
ePrint 2024-910, PDF page 8
2:    tws ← A.Pick()
                                                   2:     for tw in twsi do
3:    ys ← OOPRETHF .Init(p, tws)
                                                   3:       x ←$ U(M)
4:    i, x ← AOOPRETHF .Open .Find(p, ys)
                                                   4:       X ← X || x
5:    tw, y ← tws[i], ys[i]
                                                   5:       ys ← ys || THF(p, tw, x)
6:    return THF(p, tw, x) = y
                                                   6:     return ys
               ∧ i ̸∈ OOPRETHF .O
                                                  Open(i)
               ∧ VQSt (i, tws)
                                                   1:     O ← O || i
                                                   2:     return X[i]
```

**CITED** [§4.1, footnote 13, finite domain, PDF p. 18](https://eprint.iacr.org/2024/910.pdf#page=18)

```text
ePrint 2024-910, PDF page 18
in the context of M-FORS$ /SPHINCS+ by an equivalent function with finite message
space {0, 1}8·n because F is only evaluated on messages from this space in this context.
```

**CITED** [§4, random function and addresses, PDF p. 12](https://eprint.iacr.org/2024/910.pdf#page=12)

```text
ePrint 2024-910, PDF page 12
Moreover, it uses a random function MKG$ to
generate a fresh indexing key for each message compression. Lastly, to guarantee
a unique address for each THF evaluation in M-FORS$ ’s operations, we require
that addresses have a corresponding xtree index (xtri), keypair index (kpi), type
index (typei), ftree height index (ftrhi), and ftree breadth index (ftrbi).
```

**CITED** [§4, addressed operations, PDF p. 12](https://eprint.iacr.org/2024/910.pdf#page=12)

```text
ePrint 2024-910, PDF page 12
These
indices are nonnegative integers that indicate, in the given order, the sequence
of FORS$ instances, the FORS$ instance within the sequence, the type of op-
eration (tree hashing or tree root compression), the height of the node (in the
FORS$ instance), and the breadth of the node (in the FORS$ instance).10 Here,
the breadth and height indices are only relevant for tree hashing operations.
```

**CITED** [§4, Listing 1, secret sampling, PDF p. 13](https://eprint.iacr.org/2024/910.pdf#page=13)

```text
ePrint 2024-910, PDF page 13
1: proc FORS$ .KeyGen(ps, ad)                         1: proc FORS$ .SkFToLvs(skF, ps, ad)
 2:    skF ←$ U (({0, 1}8·n )k·t )
```

**CITED** [§4, Listings 1–2, key generation and reconstruction, PDF p. 13](https://eprint.iacr.org/2024/910.pdf#page=13)

```text
ePrint 2024-910, PDF page 13
10:    ad.typei ← ftrcType                            10:    rts ← [ ]
11:    pkF ← TRCO(ps, ad, flatten(rts))               11:    ad.typei ← ftrhType
12:    return (pkF, ps, ad), (skF, ps, ad)            12:    for i = 0, . . . , k − 1 do
13: proc FORS$ .Sign(sk := (skF, ps, ad), m)          13:        skele, ap ← sig[i]
14:    lvs ← FORS$ .SkFToLvs(skF, ps, ad)             14:        j ← toint(m[i · a : (i + 1) · a])
15:    sig ← [ ]                                      15:        ad.ftrhi, ad.ftrbi ← 0, i · t + j
16:    ad.typei ← ftrhType                            16:        lf ← F(ps, ad, skele)
17:    for i = 0, . . . , k − 1 do                    17:        rt ← APToRta (ps, ad, ap, lf, j, i)
18:        j ← toint(m[i · a : (i + 1) · a])          18:        rts ← rts || rt
19:        skele ← skF[i · t + j]                     19:    pkF ← TRCO(ps, ad, flatten(rts))
```

**CITED** [§4, field interpretation, PDF p. 14](https://eprint.iacr.org/2024/910.pdf#page=14)

```text
ePrint 2024-910, PDF page 14
In the specifications, l[i : j] denotes the slice
of list l from index i (including) up to index j (excluding), flatten(l) denotes the
sequential concatenation of all elements in list l, and toint(s) denotes the integer
corresponding to bitstring s (assuming big-endian binary representation).
```

**CITED** [§4, Listing 3, instance count, PDF p. 14](https://eprint.iacr.org/2024/910.pdf#page=14)

```text
ePrint 2024-910, PDF page 14
1: proc M-FORS$ .KeyGen(ps, ad)
 2:    pkMF, skMF ← [ ], [ ]
 3:    for i = 0, . . . , s · l′ − 1 do
 4:       ad.xtri, ad.kpi ← ⌊i/l′ ⌋, i mod l′
 5:       (pkF, _, _), (skF, _, _) ← FORS$ .KeyGen(ps, ad)
 6:       pkMF, skMF ← pkMF || pkF, skMF || skF
 7:    return (pkMF, ps, ad), (skMF, ps, ad)
```

**CITED** [§4, Listing 3, message processing, PDF p. 14](https://eprint.iacr.org/2024/910.pdf#page=14)

```text
ePrint 2024-910, PDF page 14
8: proc M-FORS$ .Sign(sk := (skMF, ps, ad), m)
 9:    mk ← MKG$ (m)
10:    mc , i ← MCO(mk, m)
11:    ad.xtri, ad.kpi ← ⌊i/l′ ⌋, i mod l′
12:    sigF ← FORS$ .Sign((skMF[i], ps, ad), mc )
13:    return mk, sigF
14: proc M-FORS$ .Verify(pk := (pkMF, ps, ad), m, sig := (mk, sigF))
15:    mc , i ← MCO(mk, m)
16:    ad.xtri, ad.kpi ← ⌊i/l′ ⌋, i mod l′
17:    isValid ← FORS$ .Verify((pkMF[i], ps, ad), mc , sigF)
18:    return isValid
```

**CITED** [§4, seed and initialization, PDF p. 15](https://eprint.iacr.org/2024/910.pdf#page=15)

```text
ePrint 2024-910, PDF page 15
this public seed should be sampled uniformly at random. The game
and oracle formalizing this security property are respectively provided in Fig-
ures 13 and 14. Here, adz denotes an arbitrary address used for initialization.
```

**CITED** [§4, Figures 13–14, output and oracle, PDF p. 15](https://eprint.iacr.org/2024/910.pdf#page=15)

```text
ePrint 2024-910, PDF page 15
5:   m′ , sig′ ← AOM-FORS$ .Query .Forge(pk)
                                                     1:   sig ← M-FORS$ .Sign(sk, m)
6:   isValid ← M-FORS$ .Verify(pk, m, sig)
                                                     2:   M ← M || m
7:   isFresh ← m′ ̸∈ OM-FORS$ .M
                                                     3:   return
8:   return isValid ∧ isFresh
```

**CITED** [§4, position map, PDF p. 15](https://eprint.iacr.org/2024/910.pdf#page=15)

```text
ePrint 2024-910, PDF page 15
S = {(i, j, toint(mc [j · a : (j + 1) · a])) | 0 ≤ j < k}. Intuitively, a tuple
(x, y, z) from this set can be interpreted as an index pointing to the z-th leaf of
the y-th Merkle tree in the x-th FORS$ instance.
```

**CITED** [§4, Theorem 1, time comparison, PDF p. 15](https://eprint.iacr.org/2024/910.pdf#page=15)

```text
ePrint 2024-910, PDF page 15
each with approximately the same running
time as A
```

**CITED** [§4, Theorem 1, inequality and target counts, PDF p. 15](https://eprint.iacr.org/2024/910.pdf#page=15)

```text
ePrint 2024-910, PDF page 15
SM-DT-OpenPRE
           AdvEUF-CMA          ITSR
              M-FORS$ (A) ≤ AdvMCO,CM (B0 ) + AdvF,tf          (B1 )
                                                   + AdvSM-DT-TCR-C
                                                        TRH,THFC,ttrh (B2 )

                                                   + AdvSM-DT-TCR-C
                                                        TRCO,THFC,ttrco (B3 )

Here, THFC denotes an arbitrary THF collection containing F, TRH, and TRCO.
Furthermore, tf = s · l′ · k · t, ttrh = s · l′ · k · (t − 1), and ttrco = s · l′ .
```

**CITED** [§4, Theorem 1 proof, validity, PDF p. 16](https://eprint.iacr.org/2024/910.pdf#page=16)

```text
ePrint 2024-910, PDF page 16
is fresh and sig′ is a valid signature on m′ under the considered public key
pk = (pkMF, ps, ad). Here, recall that sig′ is only valid if the FORS$ candi-
date public key pkF′ , computed from (m′c , i′ ) = MCO(mk′ , m′ ) and sigF′ , equals
pkF = pkMF[i′ ].
```

**CITED** [§4, Theorem 1 proof, signing replies, PDF p. 16](https://eprint.iacr.org/2024/910.pdf#page=16)

```text
ePrint 2024-910, PDF page 16
the compression of m′ (using MCO indexed on mk′ ) results in the selection of a
set of secret key elements from a FORS$ instance such that all of these values
were already revealed as part of (the replies to) the issued signature queries.
```

**CITED** [§4, Theorem 1 proof, inclusion, PDF p. 16](https://eprint.iacr.org/2024/910.pdf#page=16)

```text
ePrint 2024-910, PDF page 16
Alternatively stated, the set CM(m′c , i′ ) is contained in the union of the analogous
sets for the key/message pairs corresponding to the issued signature queries. As
m′ is fresh, it follows that the pair (mk′ , m′ ) can be used to break ITSR.
```

**CITED** [§4, Theorem 1 proof, message keys, PDF p. 17](https://eprint.iacr.org/2024/910.pdf#page=17)

```text
ePrint 2024-910, PDF page 17
we construct a reduction adversary RA playing in GameITSR           A,MCO,CM
that straightforwardly simulates an execution of GameEUF-CMA    A,M-FORS  $ but, instead  of
sampling, uses OITSR to obtain message keys for the compression of messages
contained in queries by A.
```

**CITED** [§4, Theorem 1 proof, openings, PDF p. 17](https://eprint.iacr.org/2024/910.pdf#page=17)

```text
ePrint 2024-910, PDF page 17
During the execution of A, the reduction adversary answers signature queries
in accordance with M-FORS$ .Sign, acquiring any necessary secret key elements
via OOPREF .Open.
```

**CITED** [§4, Theorem 1 proof, tree targets, PDF p. 17](https://eprint.iacr.org/2024/910.pdf#page=17)

```text
ePrint 2024-910, PDF page 17
Specifically, for each FORS$ instance, the reduction
adversary samples the secret key, computes the Merkle tree leaves by query-
ing the collection oracle on the secret key elements, computes the Merkle tree
roots by querying the challenge oracle on the (concatenation of) sibling nodes
```

**CITED** [§4, Theorem 1 proof, root targets, PDF p. 18](https://eprint.iacr.org/2024/910.pdf#page=18)

```text
ePrint 2024-910, PDF page 18
However, in this case, RA employs the collec-
tion oracle for the construction of Merkle trees and the challenge oracle for the
compression of Merkle tree roots.
```

**DESIGN** We use set inclusion for the ITSR target, following the containment argument in §4 on PDF p. 16.

We take a signing query to return the signature computed in Listing 3 on PDF p. 14, as used for the replies on PDF p. 16.

We check validity on the submitted message and signature, following the forgery definition on PDF p. 16.

We use the same compression tweak in key generation and reconstruction, following the unique operation addresses on PDF p. 12 and the comparison with the authentic key on PDF p. 16.

We read the random function of PDF p. 12 applied to the message in Listing 3 on PDF p. 14 as one table indexed by message, with the random-function convention of §2 on PDF p. 5.

**CITED** [§5, indexed game and selection, PDF p. 23](https://eprint.iacr.org/2024/910.pdf#page=23)

```text
ePrint 2024-910, PDF page 23
we consider a non-adaptive,
generic variant of the EUF-CMA security property denoted EUF-NAGCMA.
Here, “non-adaptive” refers to the fact that the selection of messages for which
the adversary receives signatures must happen at once
```

**CITED** [§5, generic choice, PDF p. 23](https://eprint.iacr.org/2024/910.pdf#page=23)

```text
ePrint 2024-910, PDF page 23
“generic” refers to the
fact that this selection happens without knowledge of the considered public key.
```

**CITED** [§5, indexed security property, PDF p. 23](https://eprint.iacr.org/2024/910.pdf#page=23)

```text
ePrint 2024-910, PDF page 23
Furthermore, this property uses
an indexed version of the conventional freshness definition.
```

**CITED** [§5, Theorem 3, collection restriction, PDF p. 23](https://eprint.iacr.org/2024/910.pdf#page=23)

```text
ePrint 2024-910, PDF page 23
For any adversary A
that does not query its collection oracle on addresses used in FL-SL-XMSSMT$ ,
```

**CITED** [§5, Figure 15, ordering and indexed freshness, PDF p. 25](https://eprint.iacr.org/2024/910.pdf#page=25)

```text
ePrint 2024-910, PDF page 25
3:    OCTHFC .Init(ps)
 4:    ml ← AOCTHFC .Query .Choose()
 5:    pk, sk ← FL-SL-XMSSMT$ .KeyGen(ps, ad)
 6:    sigl ← [ ]
 7:    for i = 0 . . . min(|ml|, l) − 1 do
 8:      sig ← FL-SL-XMSSMT$ .Sign(sk, ml[i], i)
 9:      sigl ← sigl || sig
10 :   m′ , sig′ , i′ ← A.Forge(pk, sigl)
11 :   isValid ← FL-SL-XMSSMT$ .Verify(pk, m′ , sig′ , i′ )
12 :   isFresh ← m′ ̸= ml[i′ ]
13 :   return isValid ∧ isFresh ∧ 0 ≤ i < |ml|
```

**CITED** [§5, Figure 15 case discussion, PDF p. 25](https://eprint.iacr.org/2024/910.pdf#page=25)

```text
ePrint 2024-910, PDF page 25
m′ is different from the message at index i′ in the list of selected (and
signed) messages
```

**CITED** [§6, Listing 6, independent seeds, PDF p. 27](https://eprint.iacr.org/2024/910.pdf#page=27)

```text
ePrint 2024-910, PDF page 27
1: proc SPHINCS+ .Keygen()
 2:    ad ← adz
 3:    ms ←$ U (MS)
 4:    ss ←$ U (SS)
 5:    ps ←$ U (PS)
 6:    pkS ← FL-SL-XMSSMT .SkMXToPkMX(ss, ps, ad)
 7:    return (pkS, ps), (ms, ss, ps)
```

**CITED** [§6, Listing 6, signature and verification, PDF p. 27](https://eprint.iacr.org/2024/910.pdf#page=27)

```text
ePrint 2024-910, PDF page 27
13:    pkF ← FORS.SigToPkF(mc , sigF, ps, ad)
14:    sigMX ← FL-SL-XMSSMT .Sign((ss, ps, ad), pkF, i)
15:    return mk, sigF, sigMX
16: proc SPHINCS+ .Verify(pk := (pkS, ps), m, sig := (mk, sigF, sigMX))
17:    ad ← adz
18:    mc , i ← MCO(mk, m)
19:    ad.xtri, ad.kpi, ad.typei ← ⌊i/l′ ⌋, i mod l′ , ftrhtype
20:    pkF′ ← FORS.SigToPkF(mc , sigF, ps, ad)
21:    pkS′ ← FL-SL-XMSSMT .SigToPkMX(pkF′ , sigMX, i, ps, ad)
22:    return pkS′ = pkS
```

**CITED** [§6, Theorem 4, inequality, PDF p. 28](https://eprint.iacr.org/2024/910.pdf#page=28)

```text
ePrint 2024-910, PDF page 28
AdvEUF-CMA           PRF            PRF            EUF-CMA
          SPHINCS+ (A) ≤ AdvSKG (B0 ) + AdvMKG (B1 ) + AdvM-FORS$ (B2 )

                                          + AdvEUF-NAGCMA
                                               FL-SL-XMSSMT$ ,THFC (B3 )

Here, THFC denotes an arbitrary THF collection containing F, PKCO, TRCO,
and TRH.
```

**CITED** [§6, Theorem 4 proof, both generators, PDF p. 28](https://eprint.iacr.org/2024/910.pdf#page=28)

```text
ePrint 2024-910, PDF page 28
the transition from the former to the
latter basically comes down to replacing SKG and MKG by actual random func-
tions with the appropriate domain and range, on top of some refactoring to
maintain functional correctness (e.g., moving all evaluations of SKG to the key
generation and storing the result in the secret key). In fact, for SKG, we can
replace each evaluation by a pure random sampling because each provided input
is unique.
```

**CITED** [§6, Theorem 4 proof, branches, PDF p. 29](https://eprint.iacr.org/2024/910.pdf#page=29)

```text
ePrint 2024-910, PDF page 29
Otherwise, by definition, (mk′ , sigF′ ) is a valid M-FORS$ signature on
m′ , where m′ is fresh. Indeed, the former case allows for the extraction of an
EUF-NAGCMA forgery for FL-SL-XMSSMT$
```

**CITED** [§6, Theorem 4 proof, simulation, PDF p. 29](https://eprint.iacr.org/2024/910.pdf#page=29)

```text
ePrint 2024-910, PDF page 29
the reduction adversaries use the constructed key pair to
create signatures for the corresponding sub-construction, use either the provided
list of signatures (FL-SL-XMSSMT ) or their own signing oracle (M-FORS$ ) to
obtain signatures for the other sub-construction, and combine the signatures to
construct the corresponding SPHINCS+ signature.
```

**CITED** [§6, footnote 16, disjoint addresses, PDF p. 29](https://eprint.iacr.org/2024/910.pdf#page=29)

```text
ePrint 2024-910, PDF page 29
Crucially, this means that RA
                                 X does not query its collection oracle on addresses
used in FL-SL-XMSSMT , as required for the application of Theorem 3.
```

**DESIGN** We apply the range test to the submitted index, following the indexed freshness and validity conditions in the case discussion below Figure 15 on PDF p. 25.
