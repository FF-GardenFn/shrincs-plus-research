"""Ordered page inventory. Each element is a paragraph, formula line or table row.

Quoted passages are tracked separately by source, page, caption and digest.
The calculated paragraphs and table rows are supplied by check.py.
"""


def page_statements(settings, rows, method, tail):
    return {
        "README.md": [
            r"# Which trials count when a signer shares an address prefix?",
            r"A group of signatures can share a certificate when their bottom keys lie under the same part of "
            r"a signature tree. The first signature sets an address prefix. For each later signature the "
            r"signer tries randomizers until an address has that prefix. Which trials must a proof of "
            r"unforgeability count as disclosures?",
            r"Every attempt costs a call to the randomizer generator. Only a selected attempt releases a "
            r"signature. For a forest of random subsets (FORS), the [generalized message-hash "
            r"game](../README.md#a-game-with-two-parameters) lets a reduction make one request per signing "
            r"request while keeping the three hash terms of the multi-instance FORS proof. The messages can be"
            r" chosen adaptively and can repeat.",
            r"A second reduction uses the published key-returning oracle once per trial. Its history includes "
            r"the rejections. A target is covered when the history supplies every position it requests at its "
            r"address. We compute this probability for one independent random target in each ideal history. "
            r"These probabilities give no bound on the advantage of an adversary that chooses its target.",
            r"**Status of these proofs.** The published proof of Barbosa et al. is machine-checked. The proofs on these pages are not. They were written once and then read line by line and revised by a second pass that did not write them. Nobody outside this work has read them.",
            r"## What the signer and verifier do",
            r"**DESIGN** Fix a public, efficiently computable deterministic message hash $H$. Given a "
            r"randomizer $u$ from a finite nonempty key space $\mathcal K$ and a bitstring message $x$, it "
            r"returns $(v,I)$. The $h$-bit address $I$ selects a FORS instance. The string $v$ contains $k$ "
            r"fields of $a$ bits, one per binary tree. The integers $h,k,a$ are positive. Each tree has "
            r"$t=2^a$ leaves. The big-endian integer $\lambda_j(v)$ in field $j$ selects one leaf. The "
            r"requested positions are",
            r"$$",
            r"\mathrm{CM}(v,I)=\{(I,j,\lambda_j(v)):0\le j<k\}.",
            r"$$",
            r"Each position holds an independent uniform secret. A tweakable hash $F$ turns a secret into a "
            r"leaf. The hash $\mathrm{TRH}$ combines ordered children. The hash $\mathrm{TRCO}$ compresses the"
            r" ordered tree roots into the instance public key $P_I$. They share a uniform public seed. A "
            r"tweak identifies the location of each operation as specified in "
            r"[§1](PROOFS.md#1-keys-and-games). The public key contains the seed, an initialization address "
            r"and the vector of all $P_I$.",
            r"**DESIGN** Commit to a schedule $\pi$ of $N$ signing slots in $J$ nonempty consecutive groups, a"
            r" prefix length $0\le b\le h$ and a positive trial limit $L$ per follower. Every request takes "
            r"the next slot, even on a repeated message. The leader of each group uses its first trial. Each "
            r"follower takes the first trial whose high $b$ address bits match the leader's. A match on "
            r"attempt $L$ succeeds. Exhaustion ends the experiment with a loss for the forger. Rejected keys, "
            r"trial counts and timing stay private.",
            r"In the real scheme $\mathcal S$, one pseudorandom function (PRF) called $\mathrm{MKG}$ uses a "
            r"single uniform secret key independent of the forest. Its input encodes the slot, trial number "
            r"and message injectively. Slots are never reused. In $\mathcal S_{\rm rand}$ a random function "
            r"replaces this generator. Neither scheme includes the counters in the message hash input.",
            r"A signature gives $u$ and each requested secret with its authentication path. The verifier "
            r"recomputes $H(u,x)$ and hashes the supplied secrets up the paths. It rejects malformed inputs "
            r"and accepts exactly when the resulting roots compress to $P_I$. It has no group state. A key "
            r"that the signing loop would have skipped can verify.",
            r"## The reduction",
            r"**DESIGN** In existential unforgeability under chosen-message attack (EUF-CMA), a forger wins "
            r"with a valid signature on a message it never queried. In the selected game $\mathrm{Sel}$, the "
            r"oracle runs $\pi$ with independent uniform trial keys and the same $H$. On success it returns "
            r"only the selected key and records the selected pair $(u,x)$. Failure ends the game with a loss. "
            r"The adversary can output any unrecorded pair. It wins if all positions requested by that pair "
            r"belong to the union of the recorded requests. Target acceptance is unconditional.",
            r"**PROVED** For every forger $A$ making at most $N$ classical signing requests, there are "
            r"reductions $D,B_0,B_1,B_2,B_3$ such that, for the generator query budget $Q=J+(N-J)L$,",
            r"$$",
            r"\begin{aligned}",
            r"\mathrm{Adv}^{\rm EUF\text{-}CMA}_{\mathcal S}(A)",
            r"&\le \mathrm{Adv}^{\rm PRF}_{\mathrm{MKG},Q}(D)\\",
            r"&\quad+\mathrm{Adv}^{\rm Sel}_{H,\pi,\mathrm{CM},N}(B_0)\\",
            r"&\quad+\mathrm{Adv}^{\rm SM\text{-}DT\text{-}OpenPRE}_{F,t_F}(B_1)\\",
            r"&\quad+\mathrm{Adv}^{\rm SM\text{-}DT\text{-}TCR\text{-}C}_{\mathrm{TRH},\mathcal H,t_H}(B_2)\\",
            r"&\quad+\mathrm{Adv}^{\rm SM\text{-}DT\text{-}TCR\text{-}C}_{\mathrm{TRCO},\mathcal H,t_C}(B_3).",
            r"\end{aligned}",
            r"$$",
            r"Here $\mathcal H$ is the tweakable hash collection. The target counts for leaves, internal nodes"
            r" and root vectors are $t_F=2^hkt$, $t_H=2^hk(t-1)$ and $t_C=2^h$. The distinguisher $D$ tests "
            r"the generator. The reduction $B_0$ plays the selected game and $B_1,B_2,B_3$ play the three hash"
            r" games in order. The PRF term measures distinguishing advantage. Each other term is a win "
            r"probability. For $\mathcal S_{\rm rand}$ delete the PRF term. Each reduction runs the forger "
            r"once and pays for its simulation, including setup across the entire address space.",
            r"The three hash games use a single function, multiple targets and distinct tweaks. "
            r"Opening-preimage resistance protects an unopened index even if the reduction must open other "
            r"indices. Target-collision resistance with a collection protects the inputs at internal nodes and"
            r" at root compression. [Sections 2–4](PROOFS.md#2-trials-and-failure) show how to use these games"
            r" even when the forgery supplies secret strings different from those in honest signatures. "
            r"Section 2 also gives a cutoff term for continued play after failure.",
            r"**CITED** [Barbosa et al., 2024/910, §4, Theorem 1, PDF pp. 15–18](PROOFS.md#9-source-passages) "
            r"use interleaved target subset resilience (ITSR) for the covered case.",
            r"**PROVED** With singleton groups, the selected oracle is the key-returning ITSR oracle. The "
            r"random signer still draws anew on repeated messages. Caching the first signature per message "
            r"gives the paper's random-function behavior and recovers the four advantage terms and target "
            r"counts [in §5](PROOFS.md#5-singleton-groups). We give the simulation costs explicitly. [Section "
            r"6](PROOFS.md#6-composition-with-a-hypertree) adds a secret-generation PRF and the indexed "
            r"unforgeability term of a deterministic hypertree. The bound includes a single message-generator "
            r"term covering every attempt.",
            r"## What counting every trial costs",
            r"**PROVED** The alternative reduction asks key-returning ITSR for each attempted randomizer and "
            r"releases only selected signatures. Every trial concerns a queried message. The forged message is"
            r" fresh even in this longer history, and the union only grows. This replaces the selected term by"
            r" ITSR at up to $Q$ queries. A [hard total limit](PROOFS.md#7-the-per-trial-alternative) can "
            r"reduce the budget. A mean trial count cannot serve as that limit.",
            r"**DESIGN** For comparison alone, take independent uniform raw trial digests, a fixed completed "
            r"schedule and an independent uniform target. Put $p=2^{-h}$ and let $R$ count earlier visits to "
            r"the target address. With $r$ visits, the coverage probability is $C(r)=[1-(1-1/t)^r]^k$. Write "
            r"$\sigma_g$ and $\sigma_i$ for its mean under grouped and independent routing. The [property "
            r"page](../README.md#the-factor-in-the-quantum-estimate) identifies the independent mean with the "
            r"factor in a [conjectural ITSR estimate](PROOFS.md#9-source-passages).",
            settings,
            r"**CHECKED** The first row uses only completed selections. The other rows use independent streams"
            r" of fixed length. The middle row evaluates the factor at the mean count. The last row can "
            r"represent a stream padded to a hard budget. Neither independent row averages over the number of "
            r"trials actually consumed.",
            r"| History | Coverage probability | Negative base-two logarithm |",
            r"|---|---:|---:|",
            *rows,
            r"[Section 8](PROOFS.md#8-computing-the-factors) bounds rounding by tracking how many trees still "
            r"lack their target leaf. The last row is a query budget for the per-trial reduction only if a "
            r"limit enforces it or the slot caps already imply it. A PRF switch alone gives no independence "
            r"guarantee for digests. Equal randomizers on the same message give identical digests.",
            r"## What remains open",
            r"**OPEN** The selected-game advantage remains a term in the bound. Interleaved queries on one "
            r"shared oracle and quantum search remain [separate problems](../../PROGRAM.md). The proof assumes"
            r" private trials and fixed slots. It excludes leakage, rollback, adaptive group sizes and changes"
            r" to the transmitted certificate format.",
            r"**OPEN** [Forced pruning](../../curves/bpors-fp/) and [guarded "
            r"sharing](../../curves/guarded-sharing/) need their own acceptance, coverage and opening rules. "
            r"Changes to the authenticated structure require new checks on tweaks, target counts and the "
            r"interface to the hypertree.",
            r"## How to check",
            r"Run `python3 -B check.py` for the [record](selfcheck.out) or `python3 -B check.py --verify` to "
            r"compare it and both pages. Add `--papers DIR` to match the quotations against the page-marked "
            r"texts `2022-346.txt` and `2024-910.txt`. The [finite experiments](finite.py) test the "
            r"simulations and calculations. The [statement list](statements.py) covers both pages. They do not"
            r" machine-check the proof.",
        ],
        "PROOFS.md": [
            r"# From a selected signing history to a forgery bound",
            r"The [theorem](README.md#the-reduction) concerns one public key with many bottom instances. "
            r"Sections 1–5 prove it and give the singleton specialization. Section 6 treats the enclosing "
            r"signature. Sections 7–8 compare two ways of charging for trials. [Section 9](#9-source-passages)"
            r" gives the source passages and identifies readings of the printed games.",
            r"## 1. Keys and games",
            r"**DESIGN** Use the [signer's notation](README.md#what-the-signer-and-verifier-do), with positive"
            r" integers $h,k,a,N,L$. Every party evaluates the same fixed public function $H$ on bitstring "
            r"messages and keys in $\mathcal K$. No balance or independence of its outputs is assumed. "
            r"Requests to signing, generator and game oracles are classical. The public hash is efficiently "
            r"computable. The games allow the reductions the same local computation as the forger.",
            r"In the notation of Barbosa et al. we use $H$ for message compression $\mathrm{MCO}$, $u,x$ for "
            r"the message key and message $mk,m$, and $\mathcal H$ for the collection THFC. Their $s$ "
            r"sequences of $\ell'$ instances give $s\ell'=2^h$ here, with the general singleton case in §5. "
            r"For Hülsing and Kudinov we write $u,x$ for their randomizer $R$ and message $M$, and "
            r"$\mathrm{TRH}$ for the binary hash they call $H$. In the source games the public parameter can "
            r"be called $p$ and a target bound $t$. We call these the seed and the target count, reserving "
            r"$p=2^{-h}$ for an address hit and $t=2^a$ for the leaf count.",
            r"Secrets, nodes and instance keys are fixed-length strings of the same positive length. Choose "
            r"the public seed uniformly, independently of all secrets. Fix an initialization address. At "
            r"position $\omega=(I,j,\ell)$, where $0\le I<2^h$, $0\le j<k$ and $0\le\ell<t$, sample a uniform "
            r"secret $\mathrm{sk}[\omega]$ independently. Hash it by $F$ at the leaf tweak for $\omega$. In "
            r"each tree combine consecutive ordered pairs with $\mathrm{TRH}$ up to the root. Compress the "
            r"ordered vector of $k$ roots with $\mathrm{TRCO}$ to obtain $P_I$.",
            r"A canonical tweak identifies the instance and operation, and for tree nodes also the tree, "
            r"height and within-level index. A root compression has a single fixed tweak per instance, "
            r"independent of the path just traversed. A leaf has height zero. All locations are distinct, "
            r"including across operations. Recomputing a location uses the same tweak. Inputs to the "
            r"collection at each length use its designated member. If two lengths coincide, require "
            r"compatibility with that member and retain distinct tweaks. Encodings of ordered tuples are "
            r"injective. Key generation and verification agree on tweaks, child order, path order and "
            r"encoding. The verifier rejects malformed keys, secrets or paths. A path supplies exactly $a$ "
            r"siblings. Process them from the bottom up, taking every left or right choice from the leaf "
            r"index.",
            r"An honest opening hashes to the stored leaf. If the current node is authentic, its stored "
            r"sibling and the prescribed order reproduce the stored parent at the correct tweak. Induction "
            r"gives the stored root in each tree, hence the authentic $P_I$ after compression.",
            r"**DESIGN** We use the following games, with the interfaces in the [excerpts from §2 of Barbosa "
            r"et al.](#9-source-passages). All algorithms can retain their private state between stages. The "
            r"challenge seed has the public seed distribution.",
            r"* In SM-DT-OpenPRE the first stage submits distinct tweaks before seeing the seed. For each "
            r"tweak the challenger independently draws a uniform input to $F$ from the finite secret space. "
            r"The second stage gets the seed and the images. It can open indices to obtain the corresponding "
            r"original inputs. It wins by returning a valid unopened index and any input with the challenged "
            r"image there.",
            r"* In SM-DT-TCR-C the first stage can query the target function on a tweak and input, registering"
            r" that pair and receiving the output. It can also evaluate collection members by the collection "
            r"oracle. Both oracles use the same hidden seed. Target tweaks must be distinct and disjoint from "
            r"all collection queries. After the seed is given out, the second stage returns a valid target "
            r"index and a different input with the same output at that tweak.",
            r"* The PRF advantage is the probability of output one with the keyed function minus that "
            r"probability with a random function of the same domain and range. Replacing this signed "
            r"difference by its absolute value also gives a bound. In the other games use the probability of "
            r"winning. Each advantage is for the particular reduction with its actual time and query costs. "
            r"The subscripts $t_F,t_H,t_C$ bound target lists, $N$ bounds selected calls and $Q$ bounds "
            r"generator calls as in the [theorem](README.md#the-reduction).",
            r"The key-returning interleaved target subset resilience (ITSR) oracle samples a uniform "
            r"independent $u$ on every query $x$, appends $(u,x)$ to a list $\mathcal T$ and returns $u$. In "
            r"the selected game the selector supplies the key, with failure terminal. In either game the exact"
            r" win test on an output $(u^*,x^*)$ here is",
            r"$$",
            r"(u^*,x^*)\notin\mathcal T\quad\land\quad",
            r"\mathrm{CM}(H(u^*,x^*))\subseteq",
            r"\bigcup_{(u,x)\in\mathcal T}\mathrm{CM}(H(u,x)).",
            r"$$",
            r"We use the inclusion reading documented in [§9](#9-source-passages). The [property "
            r"page](../README.md#the-original-subset-test) explains the difference from the mapped-output "
            r"interface. The selector for the generalized game recovers the next slot from the length of its "
            r"list of selected pairs. A follower recovers its required prefix by evaluating $H$ at the group's"
            r" recorded leader. Thus it needs no record of rejected trials or hidden signer state.",
            r"## 2. Trials and failure",
            r"**PROVED** Let $W$ denote the event that the forger returns a valid fresh forgery without any "
            r"exhaustion. The distinguisher $D$ generates the entire forest and runs $A$ with its public key. "
            r"For attempted trial $d$ of request $x$ in slot $i$, it asks its single challenge oracle $O$ for",
            r"$$",
            r"u=O(\operatorname{enc}(i,d,x)).",
            r"$$",
            r"The encoding $\operatorname{enc}$ uses fixed-width fields large enough for the slot and trial "
            r"numbers followed by the message in a dedicated generator domain. Start a new slot for every "
            r"request. Within a slot the trial number strictly increases. Across slots the slot numbers "
            r"differ. Thus all attempted inputs are distinct, even across groups or identical messages. The "
            r"distinguisher evaluates $H(u,x)$, uses the actual first-match loop and signs only at the "
            r"selected positions. It returns one exactly on $W$, checking message freshness against the query "
            r"list. It returns zero on exhaustion, including when the last allowed trial fails. A match on the"
            r" last allowed trial succeeds.",
            r"The keyed branch is $\mathcal S$ because the challenge uses one uniform generator key "
            r"throughout, independent of the simulated forest. In the random branch, given the entire past, "
            r"each new input has a uniform independent answer. This follows by sampling the random function "
            r"lazily at the unassigned input, even when the decision to ask depends on earlier outputs. "
            r"Consequently the random branch is $\mathcal S_{\rm rand}$ with independent trial keys. In "
            r"particular,",
            r"$$",
            r"\Pr_{\mathcal S}[W]-\Pr_{\mathcal S_{\rm rand}}[W]",
            r"=\Pr[D^{\mathrm{MKG}}=1]-\Pr[D^{\rm random}=1]",
            r"\le\mathrm{Adv}^{\rm PRF}_{\mathrm{MKG},Q}(D).",
            r"$$",
            r"There are at most $J$ leader calls and $(N-J)L$ follower calls, accounting for every rejection "
            r"and the whole failed slot. No other operation queries this generator. Thus $Q$ is a worst-case "
            r"upper limit. It need not be reached. For example, if $b=0$ every slot succeeds immediately.",
            r"The encoding is required only on the generator side. A fixed-width auxiliary input can hold both"
            r" counters if it is large enough. Otherwise the generator needs a domain that admits the "
            r"encoding. The verifier still hashes the original message and supplied key.",
            r"The argument allows equal *outputs*. In particular $H$ may see the same pair repeatedly. Using "
            r"only the message and a trial counter that restarts at every signing request would repeat "
            r"generator inputs. Suppose $\mathcal K$ consists of two keys giving opposite one-bit prefixes and"
            r" a follower repeats its leader's message. Restarting from the leader's input would force success"
            r" on the first attempt. With distinct inputs in the random branch the conditional chance of "
            r"first-attempt success is $1/2$.",
            r"**PROVED** Fix $H$, a reached follower's message $x$ and its required prefix $w$, conditional on"
            r" the past in the random branch. Let $\rho$ be the fraction of keys in $\mathcal K$ for which "
            r"$H(u,x)$ has address prefix $w$. For the number $T$ of trials spent on this follower,",
            r"$$",
            r"\Pr[\text{exhaustion}]=(1-\rho)^L,\qquad",
            r"\mathbb E[T]=\sum_{d=0}^{L-1}(1-\rho)^d.",
            r"$$",
            r"Indeed the next trial is reached exactly when all previous trials missed. Sum the reach "
            r"probabilities, counting the last attempt even on failure. For each passing key and $1\le d\le L$"
            r" the probability of selecting that key on trial $d$ is $(1-\rho)^{d-1}/|\mathcal K|$. If "
            r"$\rho>0$, the uncapped mean is $1/\rho$ by the geometric series. If $\rho=0$, the capped cost is"
            r" $L$ and the uncapped loop never returns. For an adaptive execution sum the conditional costs "
            r"weighted by the probability of reaching each slot, averaging over its entering histories. The "
            r"real PRF need not have these exact means.",
            r"In the separate model of independent uniform trial digests a reached follower has success "
            r"probability $2^{-b}$ on each trial. For a complete uncapped schedule the expected total is "
            r"$J+(N-J)2^b$ by linearity. With the slot cap the probability of any exhaustion is at most "
            r"$(N-J)(1-2^{-b})^L$ by summing over the first failed follower. Neither the mean nor this tail "
            r"estimate is a worst-case PRF budget.",
            r"**PROVED** The following variant allows the real interface to report failure and continue. It "
            r"also covers comparing a longer loop to a truncated one. Require identical generator inputs, "
            r"answers and feedback under the coupling up to the first cutoff. Write $E_{\rm cut}$ for reaching"
            r" that cutoff, meaning that the last allowed test missed or that another attempt is needed beyond"
            r" a total limit.",
            r"Let $D_{\rm cut}$ accept immediately on $E_{\rm cut}$ and otherwise test $W$. Every real win "
            r"either reaches the cutoff or is a truncated win. In the random branch cutoff and truncated "
            r"success are disjoint. With $W_{\rm cont}$ denoting success for the continuing interface, this "
            r"gives",
            r"$$",
            r"\Pr_{\rm real}[W_{\rm cont}]",
            r"\le \mathrm{Adv}^{\rm PRF}_{\mathrm{MKG},Q}(D_{\rm cut})",
            r"   +\Pr_{\rm rand}[E_{\rm cut}]+\Pr_{\rm rand}[W].",
            r"$$",
            r"Here both random probabilities use the truncated experiment. The last term is bounded by §§3–4. "
            r"The distinguisher still uses at most $Q$ calls and learns the cutoff by running the loop itself."
            r" This gives no general smallness guarantee for the cutoff term with arbitrary $H$. All forgery "
            r"probabilities are unconditional.",
            r"## 3. The selected history",
            r"**PROVED** In the random branch write $W$ for success as above, $(u^*,x^*)$ for the output "
            r"randomizer and message, and $U$ for the union of positions requested by the issued signatures. "
            r"On well-formed outputs let",
            r"$$",
            r"E_M=\{\mathrm{CM}(H(u^*,x^*))\subseteq U\}.",
            r"$$",
            r"This is the event about *positions* used in the [§4 proof of Barbosa et "
            r"al.](#9-source-passages). It need not assert that the secret strings supplied by the forger "
            r"equal any previously seen strings. Removing $W\cap E_M$ from the winning event is the changed "
            r"property hop.",
            r"The reduction $B_0$ samples the seed and all secrets and gives $A$ the public key. For each "
            r"signing query $x$ it calls the selected oracle exactly once on $x$. Failure already loses the "
            r"property game. Otherwise it receives $u$, evaluates $H(u,x)$ and returns $u$ with the honest "
            r"openings and paths from its forest. It does not learn how many trials the oracle used. All path "
            r"data are determined by the selected digest and forest. No public output depends separately on "
            r"the rejected attempts.",
            r"Couple the two experiments with the same forest, adversary coins and independent trial keys in "
            r"slot order. Induct on completed requests. The initial public keys agree. Equal views give the "
            r"same next request or output. Equal earlier selected pairs give the same group and leader prefix."
            r" Testing the same keys with the same $H$ gives the same first success or the same failure. On "
            r"success the deterministic paths and secrets are identical. In particular, signing $x$ twice uses"
            r" two calls, even if a group boundary separates them. The list counts both slots even if the two "
            r"keys coincide. All public computations on $H$ remain consistent. The induction also covers early"
            r" stopping.",
            r"This argument uses only classical messages at the signing interface. If the forger has private "
            r"quantum state, start with identical states in both runs. Given the same classical history and "
            r"identical conditional states, its next operation has the same distribution of classical requests"
            r" or outputs and the same conditional residual states. Identical replies preserve the induction. "
            r"No bound on the cost of searching with quantum queries follows.",
            r"On a valid fresh forgery return $(u^*,x^*)$. If play ends with another output, return an "
            r"arbitrary well-formed pair. On $W$ no query had message $x^*$, so the forged pair is fresh. The "
            r"oracle recorded exactly the ordered pairs released to the forger. A repeated pair appears once "
            r"per completed request. Pair freshness tests nonmembership and coverage tests the union, so "
            r"multiplicity changes neither. Thus",
            r"$$",
            r"\Pr[W\cap E_M]\le \mathrm{Adv}^{\rm Sel}_{H,\pi,\mathrm{CM},N}(B_0).",
            r"$$",
            r"A target may use a key the generator could never supply, a later passing key, or an address "
            r"outside the prefix required for the next slot. The verifier has no such test. The property "
            r"reduction uses the target's own digest without any prefix or first-match restriction. Pair "
            r"freshness in the property game is weaker than the message freshness that suffices here. In "
            r"particular the proof does not exclude rejected pairs from the game's possible outputs. A "
            r"rejected pair on a signing query could not itself be an EUF-CMA win because its message was "
            r"queried.",
            r"For the [parent page’s uncapped selector](../README.md#a-game-with-two-parameters), run the same"
            r" reduction with that oracle. Use the same keys up through the capped run. Every capped win uses "
            r"only successful slots within the cap, so is still a win. No observation of a hidden timeout is "
            r"needed. This comparison of success events counts nontermination as a loss. A bounded-time game "
            r"should use the capped selector, since totality or a running time bound for the uncapped one does"
            r" not follow for general $H$.",
            r"## 4. Three unchanged hash reductions",
            r"**PROVED** On $W\setminus E_M$ choose the least tree number whose requested position $\omega$ is"
            r" absent from $U$. This fixes a witness even if several trees lack openings and would give "
            r"different types of witnesses. Use this deterministic choice throughout. Let $E_F$ mean that the "
            r"candidate leaf at $\omega$ equals the authentic leaf there. When they differ, let $E_T$ mean "
            r"equality of the corresponding candidate and authentic tree roots. Restricting both events to the"
            r" branches where they are used gives the disjoint decomposition",
            r"$$",
            r"\begin{aligned}",
            r"\Pr[W]={}&\Pr[W\cap E_M]+\Pr[W\cap\neg E_M\cap E_F]\\",
            r"&+\Pr[W\cap\neg E_M\cap\neg E_F\cap E_T]\\",
            r"&+\Pr[W\cap\neg E_M\cap\neg E_F\cap\neg E_T].",
            r"\end{aligned}",
            r"$$",
            r"In each remaining reduction, run the selection loop locally with fresh uniform keys, with the "
            r"stated cap and before obtaining any opening. Supply the same public data and issued signatures "
            r"as in §3. It suffices that the reduction wins on its designated event. On other outcomes, "
            r"including malformed output or failure, it may give an arbitrary legal-format answer. No "
            r"reduction guesses a tree, an address or a signing slot.",
            r"**PROVED** For $B_1$ submit the list of every leaf tweak in a fixed order before learning the "
            r"seed. There are $t_F$ distinct targets. The challenger supplies exactly the joint law of the "
            r"seed and authentic leaves, with the original inputs held for opening. Compute all internal nodes"
            r" and $P_I$ from these leaves under the revealed seed. For a selected signing digest open "
            r"precisely the requested indices, caching repeats. Sibling nodes already follow from the leaf "
            r"list. In particular a rejected digest never causes an opening.",
            r"The opened indices correspond exactly to $U$, so there are at most $\min(Nk,t_F)$ opening calls."
            r" For the chosen missing index, return its challenge number and the purported secret from the "
            r"forgery. On $E_F$ it hashes to the challenge image. This works even if the input happens to "
            r"equal a secret opened at another index. The game tests the index. Therefore",
            r"$$",
            r"\Pr[W\cap\neg E_M\cap E_F]\le \mathrm{Adv}^{\rm SM\text{-}DT\text{-}OpenPRE}_{F,t_F}(B_1).",
            r"$$",
            r"**PROVED** For $B_2$, while the seed is hidden, sample the entire secret array. Evaluate all "
            r"leaves with the collection oracle. Working bottom up, submit the authentic ordered child pair of"
            r" each internal node to the $\mathrm{TRH}$ target oracle and retain its index, input and answer. "
            r"Evaluate each final root compression with the collection oracle. There are $t-1$ internal nodes "
            r"per tree, since one pairing reduces the current node count by one. This gives $t_H$ targets and "
            r"$t_F+t_C$ collection calls on disjoint locations. Once the seed is revealed, run $A$ with the "
            r"resulting public key. All signing data are available locally.",
            r"On the third event the leaves differ and the roots agree. Walk up the forged path to the first "
            r"height where its node equals the authentic node. At the preceding height the nodes differed. "
            r"They occupy the same child slot because both paths use the target leaf index. Hence the forged "
            r"ordered input differs from the registered pair, irrespective of the sibling. The parent tweak "
            r"and output agree. Return the registered index and the forged input. Thus",
            r"$$",
            r"\Pr[W\cap\neg E_M\cap\neg E_F\cap E_T]\le \mathrm{Adv}^{\rm "
            r"SM\text{-}DT\text{-}TCR\text{-}C}_{\mathrm{TRH},\mathcal H,t_H}(B_2).",
            r"$$",
            r"**PROVED** For $B_3$ sample the same kind of array before seed disclosure. Use the collection "
            r"oracle for every leaf and internal node, and register each ordered root vector with the "
            r"$\mathrm{TRCO}$ target oracle. This gives $t_C$ targets and $t_F+t_H$ collection calls with the "
            r"same disjointness. After seed disclosure simulate as for $B_2$. On the last event at least the "
            r"chosen root differs. The encoded root vector differs, yet validity requires its compression to "
            r"equal $P_{I^*}$ at the forged instance $I^*$, the index in $H(u^*,x^*)$. Return that target "
            r"index and the forged root vector. Hence",
            r"$$",
            r"\Pr[W\cap\neg E_M\cap\neg E_F\cap\neg E_T]\le \mathrm{Adv}^{\rm "
            r"SM\text{-}DT\text{-}TCR\text{-}C}_{\mathrm{TRCO},\mathcal H,t_C}(B_3).",
            r"$$",
            r"Both collection simulations build the actual forest under the very seed revealed later. The "
            r"adversary starts only after disclosure. No signing query adds a target or needs a collection "
            r"query. The simulations use the public functions after disclosure. The stored authentic data, "
            r"query history and reconstructed verification paths suffice for extraction even on outputs "
            r"outside the support of signing. Summing the four bounds and adding §2 proves the theorem.",
            r"With stored nodes each simulation needs at most one complete forest construction, up to $Q$ "
            r"trial evaluations locally or inside the selector, and at most $N$ additional selected digest "
            r"evaluations for the simulator receiving only selected keys. The selector can retain leader "
            r"digests or recompute one per follower from its transcript. Copying a signature takes $k$ secrets"
            r" and $ka$ siblings. Verification uses one message hash, $k$ leaf hashes, $ka$ internal hashes "
            r"and one compression. Store the honest nodes and the query history, and retain the reconstructed "
            r"path data during this pass. In particular the setup cost grows with the whole address space.",
            r"## 5. Singleton groups",
            r"**PROVED** If all groups have size one then $J=N=Q$. Every selected call takes the first uniform"
            r" key. Unconditional acceptance, pair freshness and inclusion give exactly the key-returning ITSR"
            r" game with the FORS map. The random signer still uses an independent draw for each request.",
            r"Let $\mathcal S_{\rm msg}$ use independent uniform secrets and one random function of the "
            r"message alone, as in our reading of [Listing 3](#9-source-passages). For a forger $A$ against "
            r"this scheme the bound becomes",
            r"$$",
            r"\begin{aligned}",
            r"\mathrm{Adv}^{\rm EUF\text{-}CMA}_{\mathcal S_{\rm msg}}(A)",
            r"&\le\mathrm{Adv}^{\rm ITSR}_{H,\mathrm{CM}}(B_0)",
            r"+\mathrm{Adv}^{\rm SM\text{-}DT\text{-}OpenPRE}_{F,t_F}(B_1)\\",
            r"&\quad+\mathrm{Adv}^{\rm SM\text{-}DT\text{-}TCR\text{-}C}_{\mathrm{TRH},\mathcal H,t_H}(B_2)",
            r"+\mathrm{Adv}^{\rm SM\text{-}DT\text{-}TCR\text{-}C}_{\mathrm{TRCO},\mathcal H,t_C}(B_3).",
            r"\end{aligned}",
            r"$$",
            r"Wrap $A$ in a forger against $\mathcal S_{\rm rand}$ with singleton groups. Forward only the "
            r"first request for each message. Cache that signature and return it unchanged on repeats. On a "
            r"first request, conditional on the view, the returned key has exactly the law of a new "
            r"random-function entry. On repeats, the key, digest and honest signature for the same message are"
            r" fixed. Induction gives identical views through adaptive stopping. The set of forwarded messages"
            r" equals the set queried by $A$, so returning its output preserves success in both directions. "
            r"Apply the random-branch bound to this wrapper in all four reductions.",
            r"Only distinct messages cost ITSR calls, at most $N$. Removing duplicate pairs preserves both "
            r"pair membership and the union. Caching across general groups could skip a leader or reuse a key "
            r"under the wrong prefix. The keyed signer still pays for its PRF switch.",
            r"The argument also gives the inequality for any positive finite instance count $n_{\rm inst}$. "
            r"Let $H$ return an index in that set. No singleton step reads address bits. Order the instances "
            r"and repeat the same registrations once per instance. With $n_{\rm inst}=s\ell'$ in the paper's "
            r"notation, the correspondence with [Theorem 1, §4, PDF p. 15](#9-source-passages) is",
            r"| Advantage | Input or target list |",
            r"|---|---|",
            r"| ITSR for message compression and the position map | $H,\mathrm{CM}$ with the key-returning "
            r"oracle |",
            r"| SM-DT-OpenPRE for $F$ | $t_F=n_{\rm inst}kt$ leaf tweaks |",
            r"| SM-DT-TCR-C for $\mathrm{TRH}$ in $\mathcal H$ | $t_H=n_{\rm inst}k(t-1)$ ordered child pairs "
            r"|",
            r"| SM-DT-TCR-C for $\mathrm{TRCO}$ in $\mathcal H$ | $t_C=n_{\rm inst}$ ordered root vectors |",
            r"This recovers the four terms and counts. The time accounting here is the cost of $A$, the cache "
            r"and the simulation in §4. Building all instances can dominate the time of $A$, so the "
            r"running-time comparison in the paper is outside this claim.",
            r"## 6. Composition with a hypertree",
            r"**DESIGN** Use ordinary indexed composition as in [§6 of Barbosa et al.](#9-source-passages). "
            r"Let $\mathcal X$ be a hypertree with uniform secret elements sampled independently of each "
            r"other, the forest and the public seed, and $2^h$ bottom indices. It shares the forest's public "
            r"seed and collection, including any one-time public-key compressor. All upper tweaks are disjoint"
            r" from all forest tweaks. At a fixed seed and initialization address, both root computation and "
            r"signing are deterministic functions of the secret array and their explicit inputs. Signing has "
            r"no mutable state. At index $I$ it authenticates the instance key $P_I$.",
            r"The full public key exposes the seed and upper root. The full verifier rejects malformed inputs "
            r"and reconstructs a candidate $P^*$ from the bottom signature. It checks the upper signature on "
            r"$P^*$ at the same index $I^*$ derived from the submitted randomizer and message. It has no "
            r"stored vector against which to check $P^*$.",
            r"Use the indexed game for existential unforgeability under non-adaptive generic chosen-message "
            r"attack (EUF-NAGCMA) for $\mathcal X$. Before seeing the public key, choose the entire ordered "
            r"message list with access to the hidden-seed collection oracle. The reduction uses only "
            r"non-hypertree tweaks and submits exactly $2^h$ messages. Receive the public key and one "
            r"signature at each listed index. A win requires an in-range index and a valid signature on a "
            r"message different from the listed message there.",
            r"If message hashing also takes the public seed and root, take the bottom message to be an "
            r"injective encoding of that public context and the external message. Use this same bottom message"
            r" throughout the random signing and property simulations. Define $H$ on this extended domain in "
            r"advance. For the fixed context of an execution, external message freshness implies bottom "
            r"message freshness. The bottom adversary can form the encoding after generating the upper key. "
            r"This uses a property game on the extended domain, without programming a challenger to accept a "
            r"correlated public parameter. With plain $\mathrm{MCO}$ the external message itself suffices. In "
            r"either case the generator encoding in the real signing loop is fixed in advance and injective in"
            r" the slot, trial and external message for each fixed context.",
            r"**PROVED** Let $\mathcal P$ be this composition with independent secret keys for $\mathrm{SKG}$,"
            r" the generator of all secret elements, and $\mathrm{MKG}$. Take both generator keys uniform and "
            r"independent of the public seed. Assign each logical secret across both structures a distinct "
            r"$\mathrm{SKG}$ input computable from public parameters, seed and location before computing the "
            r"upper root. The random-function range is the secret space. Neither generator key has any other "
            r"use. Write $q_S$ for the number of those locations, including the $t_F$ forest locations. The "
            r"forger $A$ has the same query budget and termination rule as in the "
            r"[theorem](README.md#the-reduction). There are reductions $D_S,D_M,A_M,A_X$ such that",
            r"$$",
            r"\begin{aligned}",
            r"\mathrm{Adv}^{\rm EUF\text{-}CMA}_{\mathcal P}(A)",
            r"&\le \mathrm{Adv}^{\rm PRF}_{\mathrm{SKG},q_S}(D_S)",
            r"+\mathrm{Adv}^{\rm PRF}_{\mathrm{MKG},Q}(D_M)\\",
            r"&\quad+\mathrm{Adv}^{\rm EUF\text{-}CMA}_{\mathcal S_{\rm rand}}(A_M)",
            r"+\mathrm{Adv}^{\rm EUF\text{-}NAGCMA}_{\mathcal X,\mathcal H}(A_X).",
            r"\end{aligned}",
            r"$$",
            r"Apply the four random-branch terms of the theorem to $A_M$. There is only one message-generator "
            r"charge. The argument follows the roles of the games in [Theorem 3, inequalities (4)–(6) of "
            r"Hülsing and Kudinov](#9-source-passages), using the modular split of [Theorem 4 of Barbosa et "
            r"al.](#9-source-passages).",
            r"* **Secret generation (4).** In the real game $D_S$ supplies the secret array by querying its "
            r"PRF oracle once per location and retaining the values. It samples the other key and runs the "
            r"complete scheme, returning the win bit. Recomputations read the same array entry. In the random "
            r"branch the array consists of independent uniform strings. The difference is bounded by the first"
            r" term. Failed address tests never need new secret elements.",
            r"* **Message generation (5).** With the random secret array $D_M$ supplies every trial from its "
            r"oracle, including the failures, and returns the win bit. The proof of §2 applies with the "
            r"additional deterministic upper signing step. The difference is bounded by the second term. In "
            r"the resulting game both structures have independent uniform secret arrays and the signer has "
            r"independent trial keys. Write $W_{\rm full}$ for a valid fresh full forgery without exhaustion "
            r"in this game.",
            r"* **Authentic instance key.** In that game let $E_X$ mean $P^*\ne P_{I^*}$. On a fresh valid "
            r"forgery outside $E_X$ the bottom signature verifies against the actual vector. Given the bottom "
            r"public key, $A_M$ samples independent upper secrets and computes the upper public key using the "
            r"public seed from the bottom challenger. It gives the resulting full public key to $A$. For every"
            r" request it forwards the bottom message once to its signing oracle, respects termination and "
            r"appends the upper signature on the actual $P_I$ at the selected index. It learns $I$ from the "
            r"returned key and the message. The simulated distribution is exact. Return the forged bottom "
            r"message and bottom signature. On $W_{\rm full}\cap\neg E_X$ the candidate key matches and the "
            r"forwarded message is fresh. This proves the third term.",
            r"* **Changed instance key.** Before seed disclosure $A_X$ samples all forest secrets. It obtains "
            r"all leaves, internal nodes and compressed keys by $t_F+t_H+t_C$ collection queries on forest "
            r"tweaks only. It submits the list of all $P_I$ in index order. The hidden seed used for every "
            r"collection answer is the one revealed in the upper key. After receiving the upper public key and"
            r" indexed signatures it runs $A$, simulates selection locally with independent keys, makes the "
            r"selected bottom signature and attaches the list signature for that index. Fixed-index repeats "
            r"have the correct law by determinism. Only the list of instance keys must be fixed in advance. "
            r"The external messages and group prefixes can wait until after this stage. On $W_{\rm full}\cap "
            r"E_X$ return $(P^*,\text{upper signature},I^*)$. Full validity and inequality at that index give "
            r"an indexed win, even if another index holds $P^*$. This proves the last term.",
            r"On other outcomes, including malformed outputs or local exhaustion, $A_M$ and $A_X$ can give "
            r"arbitrary formatted replies to their challengers. If the bottom oracle ends its game on failure,"
            r" its reduction loses there. Summing the two disjoint contributions to $\Pr[W_{\rm full}]$ and "
            r"the two signed differences proves the inequality. The simulations pay for the upper computations"
            r" and indexed list in addition to the bottom costs in §4.",
            r"**PROVED** The coverage step corresponding to (6) can also precede the indexed split. In this "
            r"order use a separate selected-game adversary. It samples both secret arrays and the seed, "
            r"computes the public context and uses the selected oracle once per bottom request. It appends the"
            r" authentic indexed signature to each reply. On any formatted full output it forwards the pair of"
            r" randomizer and encoded message, **without checking validity against the bottom vector**. Use an"
            r" arbitrary formatted pair otherwise.",
            r"The coupling of §3 extends because the upper responses are deterministic given the sampled "
            r"state. Thus every covered full win transfers, even on $E_X$. Of the remaining full wins, those "
            r"on $E_X$ transfer to $A_X$. For the rest, $A_M$ preserves the same selected history and the same"
            r" forged bottom positions. They fall under exactly the three uncovered cases in §4.",
            r"**DESIGN** The comparison with [Hülsing and Kudinov, §7.2, PDF pp. 20–21](#9-source-passages) "
            r"concerns the roles of the games. Their WOTS-TW is a variant of the Winternitz one-time signature"
            r" using tweakable hashes. After the two generator switches, the present proof uses addressed "
            r"positions for coverage. Literal reuse of secret strings alone need not imply inclusion of "
            r"positions.",
            r"| Earlier proof | Treatment here |",
            r"|---|---|",
            r"| Binary trees and FORS root compression | With an authentic instance key the two collision "
            r"reductions of §4 suffice when the chosen missing leaf differs. A changed instance key goes to "
            r"the upper game. |",
            r"| One-time public-key compression and one-time forgery | The upper term covers every way of "
            r"authenticating a changed instance key. |",
            r"| FORS leaf second preimages and the final opening case | An unopened index with a matching leaf"
            r" wins OpenPRE whether the supplied secret equals the original or gives a second preimage. |",
            r"These arguments need no equality between intermediate events in the two proofs. Sharing the "
            r"transmission of certificate bytes would require its own parsing and reconstruction argument.",
            r"## 7. The per-trial alternative",
            r"**PROVED** Replace only $B_0$ by $B'_0$. For every attempted trial ask the ordinary ITSR oracle "
            r"on the current message, compute the digest from the returned key and perform the first-match "
            r"loop locally. Every query gets a new uniform draw even when the message repeats. The forger sees"
            r" precisely the random-branch replies. If a follower exhausts its attempts, stop the forger and "
            r"output the last queried pair. That pair fails freshness, so the simulator loses even though "
            r"ordinary ITSR has no failure command. Otherwise use the output rule of §3. Its ITSR transcript "
            r"contains every selected pair and possibly more. Each query concerned a signing request, so $x^*$"
            r" is fresh even in that longer transcript. Inclusion is monotone under the extra entries. Thus",
            r"$$",
            r"\Pr[W\cap E_M]\le \mathrm{Adv}^{\rm ITSR}_{H,\mathrm{CM},Q}(B'_0).",
            r"$$",
            r"This simulation requires a returned key. A mapped set alone does not in general supply the key "
            r"to put in the signature. The extra entries also explain why this is a statement about EUF-CMA "
            r"wins. A winning output in the selected game might reuse a rejected pair and lose freshness in "
            r"this alternative.",
            r"For example, take one address bit, a one-bit key equal to the address, one tree always "
            r"requesting leaf zero, and $b=1$. Use groups of sizes two and one with $L=2$. In key-message "
            r"order the trials can be $(1,0),(0,1),(1,1),(0,0)$. Only $(0,1)$ is rejected. Its position is "
            r"supplied by $(0,0)$, so $(0,1)$ wins against the selected list but fails pair freshness against "
            r"the longer list. Its message was queried, which excludes this output from the EUF-CMA "
            r"implication.",
            r"**PROVED** Suppose the signer also ends play with a loss before it would exceed a total of "
            r"$Q_{\rm tot}$ trials. Both PRF and per-trial budgets become $\min(Q_{\rm tot},Q)$. Each of those"
            r" simulators can count attempts. On a cutoff with no ordinary query yet made, an arbitrary pair "
            r"loses against the empty union since $k>0$.",
            r"The selected oracle can retain the slot cap alone. First switch the generator in the doubly "
            r"capped game. Couple this random run to a random run with only slot caps, using identical coins "
            r"until another attempt would exceed the global budget. Every win under the extra limit is a win "
            r"without it on the same coins. Apply §§3–4 to the latter run. This bounds the selected term "
            r"without learning private trial counts. Equivalently, apply the containment just to the covered "
            r"event and have the three local hash reductions enforce both limits themselves.",
            r"For a signer with no global limit, charging a smaller budget by truncation requires the extra "
            r"cutoff term of §2. Substituting the expected number of trials for a worst-case query budget has "
            r"no such justification.",
            r"## 8. Computing the factors",
            r"**PROVED** Only for this comparison assume independent uniform raw trial digests, a fixed "
            r"schedule with every slot requested unless signing fails and an independent uniform target. A "
            r"leader's prefix is uniform. Imagine sampling independent trial streams for all slots before any "
            r"failures occur. The distribution of follower trial counts given all leader prefixes is the same "
            r"for every prefix vector, since every independent attempt has the same prefix match probability. "
            r"Conditioning on a particular first success restricts earlier prefixes and the passing prefix "
            r"alone. All selected suffixes and leaf fields remain independent and uniform.",
            r"Consequently, conditioning on completion under fixed trial limits leaves the selected law "
            r"unchanged whenever that completion has positive probability. The condition depends only on the "
            r"trial counts. A stopping rule based on disclosed values need not have this property. In the "
            r"independent rows we use an unconditioned stream of fixed length, including unused draws if "
            r"padded. No independence is asserted after conditioning that stream on how many trials were "
            r"consumed.",
            r"At the target address each tree misses its specified leaf on all $r$ visits with probability "
            r"$(1-1/t)^r$. Independence across trees gives the [coverage "
            r"curve](README.md#what-counting-every-trial-costs). Let $\alpha=2^{-b}$ be the prefix match "
            r"probability and $c_\eta$ the size of group $\eta$. For $m$ independent routes and for the "
            r"grouped schedule, respectively, the probability generating functions $G(z)=\mathbb E[z^R]$ are",
            r"$$",
            r"G_i(z)=(1+p(z-1))^m,\qquad",
            r"G_g(z)=\prod_{\eta=1}^J\left[1-\alpha+\alpha\left(1+\frac{p}{\alpha}(z-1)\right)^{c_\eta}\right].",
            r"$$",
            r"Each independent route hits with probability $p$. Each group matches the prefix with probability"
            r" $\alpha$, then hits independently per suffix with probability $p/\alpha$. Groups are "
            r"independent given the target, with the same resulting law for every target. Expanding the outer "
            r"power of $C$ and averaging gives two expressions for either mean $\sigma$, where $[z^r]$ "
            r"extracts a coefficient.",
            r"$$",
            r"\sigma=\sum_{r\ge0}[z^r]G(z)\,C(r)",
            r"=\sum_{e=0}^k(-1)^e\binom{k}{e}G((1-1/t)^e).",
            r"$$",
            tail,
            r"**PROVED** A separate calculation gives bounds without truncation or cancellation. Track how "
            r"many trees still need their target leaf. One hit at the address changes the number from $\mu$ to"
            r" $\nu$ if exactly $\nu$ of the $\mu$ missing trees miss again. This gives a transition matrix "
            r"$V$ with rows indexed by the starting count and columns by the ending count.",
            r"$$",
            r"V_{\mu,\nu}=\binom{\mu}{\nu}(t-1)^\nu/t^\mu",
            r"\quad(0\le \nu\le\mu\le k).",
            r"$$",
            r"All other entries are zero. For any transition matrix $Z$, write "
            r"$\Phi_\theta(Z)=(1-\theta)\mathrm{Id}+\theta Z$ for applying it with probability $\theta$ and "
            r"otherwise using the identity. An independent slot has matrix $\Phi_p(V)$. For a group, first "
            r"decide whether its prefix matches, then apply a suffix test per slot, giving",
            r"$$",
            r"\Phi_\alpha\!\left(\Phi_{p/\alpha}(V)^{c_\eta}\right).",
            r"$$",
            r"Multiply the matrices in schedule order. The entry in row $k$, column zero of the product is the"
            r" desired coverage probability. Equal groups can be powered together, followed by the last "
            r"partial group. Independent routing takes the $m$th power of its slot matrix.",
            r"In [the integer calculation](intervals.py), round down each entry after forming the initial "
            r"matrix, after mixing and after every matrix product. Each operation is monotone in nonnegative "
            r"entries, so all entries remain lower bounds. Each exact row sums to one. Subtracting all the "
            r"other lower bounds from one gives an upper bound for the entry of interest.",
            r"For the negative base-two logarithm, check that the same power of two scales both positive "
            r"endpoints into $[1,2)$ and apply that scaling. Repeatedly square the interval, rounding outward."
            r" If the square lies wholly at or above two, record a one and halve the interval with outward "
            r"rounding. If it lies below two, record a zero. Stop without certifying a digit if the endpoints "
            r"disagree. Each step doubles the logarithm and subtracts its integer part, so the recorded bits "
            r"are successive binary fractional digits of the normalized logarithm. Bound the remaining "
            r"fraction by one unit in the last place. Undo the initial shift and reverse the bounds on "
            r"negation.",
            method,
            r"**CHECKED** The small experiments compare the trial table, the selected responses and an "
            r"ordinary stream, including adaptive repeats, last-trial success and failure. They also test the "
            r"singleton cache, the four witnesses, first path agreement at different heights, both generator "
            r"switches, the indexed split and the coverage calculations against exhaustive enumeration. The "
            r"[record](selfcheck.out) gives the sizes. The small indexed signer tests the interface only.",
            r"## 9. Source passages",
            r"Each block quotes a continuous passage from the indicated PDF page. The formulas in §§1–8 use "
            r"the names in §1. Our readings of the games are marked separately.",
            r"### Hülsing and Kudinov, ePrint 2022/346",
            r"**CITED** In §7.2, Theorem 3, PDF p. 20, write $S_\beta$ for the probability of success in game "
            r"$\beta$ and $\mathrm{InSec}$ for the maximum advantage at the stated time and query budgets. "
            r"Here $\xi$ is time, $q_1$ is the budget in (4) and $q_s$ counts signing queries. The paper "
            r"denotes the secret and message generators by $\mathrm{PRF}$ and $\mathrm{PRF}_{\rm msg}$ and the"
            r" message hash by $H_{\rm msg}$. The three inequalities transcribe as",
            r"$$",
            r"\begin{aligned}",
            r"|S_0-S_1|&\le\mathrm{InSec}^{\rm prf}(\mathrm{PRF},\xi,q_1) &&\text{(4)}\\",
            r"|S_1-S_2|&\le\mathrm{InSec}^{\rm prf}(\mathrm{PRF}_{\rm msg},\xi,q_s) &&\text{(5)}\\",
            r"|S_2-S_3|&\le\mathrm{InSec}^{\rm itsr}(H_{\rm msg},\xi,q_s) &&\text{(6)}.",
            r"\end{aligned}",
            r"$$",
            r"**DESIGN** We read the output key and the key tested in Definition 11 as the same randomizer "
            r"$u$, following the pair test on PDF p. 30. Its oracle returns the mapped result. Our signing "
            r"simulations require a key. We use the [parent page's "
            r"transcription](../README.md#the-factor-in-the-quantum-estimate) of the factor in Table 1 only "
            r"for comparison.",
            r"### Barbosa et al., ePrint 2024/910",
            r"**DESIGN** We use set inclusion for the ITSR target, following the containment argument in §4 on"
            r" PDF p. 16.",
            r"We take a signing query to return the signature computed in Listing 3 on PDF p. 14, as used for "
            r"the replies on PDF p. 16.",
            r"We check validity on the submitted message and signature, following the forgery definition on "
            r"PDF p. 16.",
            r"We use the same compression tweak in key generation and reconstruction, following the unique "
            r"operation addresses on PDF p. 12 and the comparison with the authentic key on PDF p. 16.",
            r"We read the random function of PDF p. 12 applied to the message in Listing 3 on PDF p. 14 as one"
            r" table indexed by message, with the random-function convention of §2 on PDF p. 5.",
            r"**DESIGN** We apply the range test to the submitted index, following the indexed freshness and "
            r"validity conditions in the case discussion below Figure 15 on PDF p. 25.",
        ],
    }


SOURCES = [
    ('PROOFS.md', '2022-346', 4, '§2.1, insecurity'),
    ('PROOFS.md', '2022-346', 7, '§3, name of WOTS-TW'),
    ('PROOFS.md', '2022-346', 19, '§7.1, upper authentication'),
    ('PROOFS.md', '2022-346', 19, '§7.1, randomizer and public context'),
    ('PROOFS.md', '2022-346', 20, '§7.2, Theorem 3, replacement games'),
    ('PROOFS.md', '2022-346', 20, '§7.2, Theorem 3, inequalities (4)–(6)'),
    ('PROOFS.md', '2022-346', 21, '§7.2, binary trees (7)'),
    ('PROOFS.md', '2022-346', 21, '§7.2, FORS compression (8)'),
    ('PROOFS.md', '2022-346', 21, '§7.2, one-time compression (9)'),
    ('PROOFS.md', '2022-346', 21, '§7.2, leaf inputs (10)'),
    ('PROOFS.md', '2022-346', 21, '§7.2, one-time forgery (11)'),
    ('PROOFS.md', '2022-346', 21, '§7.2, opening case (12)'),
    ('PROOFS.md', '2022-346', 30, 'Appendix A, Definition 11, mapped output and subset test'),
    ('PROOFS.md', '2022-346', 22, '§8, Table 1, ITSR row'),
    ('PROOFS.md', '2024-910', 1, 'Keywords accompanying the abstract'),
    ('PROOFS.md', '2024-910', 29, '§6, conclusion of the proof'),
    ('PROOFS.md', '2024-910', 5, '§2, Figures 1–2, key-returning oracle'),
    ('PROOFS.md', '2024-910', 5, '§2, predicate below the figures'),
    ('PROOFS.md', '2024-910', 5, '§2, Figures 3–4, random-function table'),
    ('PROOFS.md', '2024-910', 5, '§2, signed PRF advantage'),
    ('PROOFS.md', '2024-910', 6, '§2, collection members'),
    ('PROOFS.md', '2024-910', 6, '§2, common seed'),
    ('PROOFS.md', '2024-910', 6, '§2, validity of the targets'),
    ('PROOFS.md', '2024-910', 7, '§2, Figure 5, collision test'),
    ('PROOFS.md', '2024-910', 7, '§2, Figures 6–7, target and collection queries'),
    ('PROOFS.md', '2024-910', 8, '§2, Figures 10–11, leaf challenges and openings'),
    ('PROOFS.md', '2024-910', 18, '§4.1, footnote 13, finite domain'),
    ('PROOFS.md', '2024-910', 12, '§4, random function and addresses'),
    ('PROOFS.md', '2024-910', 12, '§4, addressed operations'),
    ('PROOFS.md', '2024-910', 13, '§4, Listing 1, secret sampling'),
    ('PROOFS.md', '2024-910', 13, '§4, Listings 1–2, key generation and reconstruction'),
    ('PROOFS.md', '2024-910', 14, '§4, field interpretation'),
    ('PROOFS.md', '2024-910', 14, '§4, Listing 3, instance count'),
    ('PROOFS.md', '2024-910', 14, '§4, Listing 3, message processing'),
    ('PROOFS.md', '2024-910', 15, '§4, seed and initialization'),
    ('PROOFS.md', '2024-910', 15, '§4, Figures 13–14, output and oracle'),
    ('PROOFS.md', '2024-910', 15, '§4, position map'),
    ('PROOFS.md', '2024-910', 15, '§4, Theorem 1, time comparison'),
    ('PROOFS.md', '2024-910', 15, '§4, Theorem 1, inequality and target counts'),
    ('PROOFS.md', '2024-910', 16, '§4, Theorem 1 proof, validity'),
    ('PROOFS.md', '2024-910', 16, '§4, Theorem 1 proof, signing replies'),
    ('PROOFS.md', '2024-910', 16, '§4, Theorem 1 proof, inclusion'),
    ('PROOFS.md', '2024-910', 17, '§4, Theorem 1 proof, message keys'),
    ('PROOFS.md', '2024-910', 17, '§4, Theorem 1 proof, openings'),
    ('PROOFS.md', '2024-910', 17, '§4, Theorem 1 proof, tree targets'),
    ('PROOFS.md', '2024-910', 18, '§4, Theorem 1 proof, root targets'),
    ('PROOFS.md', '2024-910', 23, '§5, indexed game and selection'),
    ('PROOFS.md', '2024-910', 23, '§5, generic choice'),
    ('PROOFS.md', '2024-910', 23, '§5, indexed security property'),
    ('PROOFS.md', '2024-910', 23, '§5, Theorem 3, collection restriction'),
    ('PROOFS.md', '2024-910', 25, '§5, Figure 15, ordering and indexed freshness'),
    ('PROOFS.md', '2024-910', 25, '§5, Figure 15 case discussion'),
    ('PROOFS.md', '2024-910', 27, '§6, Listing 6, independent seeds'),
    ('PROOFS.md', '2024-910', 27, '§6, Listing 6, signature and verification'),
    ('PROOFS.md', '2024-910', 28, '§6, Theorem 4, inequality'),
    ('PROOFS.md', '2024-910', 28, '§6, Theorem 4 proof, both generators'),
    ('PROOFS.md', '2024-910', 29, '§6, Theorem 4 proof, branches'),
    ('PROOFS.md', '2024-910', 29, '§6, Theorem 4 proof, simulation'),
    ('PROOFS.md', '2024-910', 29, '§6, footnote 16, disjoint addresses'),
]
