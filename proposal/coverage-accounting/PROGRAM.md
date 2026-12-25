# What remains: a research program

This page lists what the folder does not establish, as work items. Each item says what is missing, what already
exists to build on, what a finished item would deliver, and how one would know it is done. The items are ordered
by how much the others depend on them.

[RESULTS.md](RESULTS.md) lists what is established and what is a draft proof. Nothing under **Missing** below
is claimed.

## 1. The reduction for a signer that selects

**Exists.** A written reduction for a forest of random subsets with prefix sharing in fixed groups
([property/reduction/](property/reduction/)): the hop that replaces the randomizer generator extended to every
trial, a simulation of the signer that reproduces the selected law including repeated messages, the cases for
signatures the verifier accepts but the signer would never produce, and the composition with the hypertree.
With groups of one it gives the four terms of the published theorem. It is a draft proof (statements 7 and 8
of [RESULTS.md](RESULTS.md)).

**Missing.** A reader. Then the same reduction when the test is on the few-time encoding (forced pruning,
bucket thinning, chains) or when the scheme changes what is opened (guarded sharing): each needs its own
acceptance, coverage and opening rules, and new checks on tweaks and target counts. Also missing is the
comparison with the property and theorem of *Prepared Episodes for Short Online Hash Based Signatures*
(ePrint 2026/1708), which is in progress.

**Deliverable.** The reduction read by an expert or checked by machine, and extended to one scheme with forced
pruning; a page that places the game of [property/](property/) beside the property of that paper.

**Done when.** Each game hop has been read against the published proof by someone who did not write it, and
one pruned scheme is carried through.

## 2. The counting bound on one oracle

**Exists.** Exact small games in which the bare count $(q+1)\sigma_\pi$ fails on a shared oracle, and a bound
that holds there with an explicit factor, for private trials in fixed groups and for public counters
([property/one-oracle/](property/one-oracle/); statements 9 to 12 of [RESULTS.md](RESULTS.md)). The bound
counts against the whole signing quota, so a host that stops early is covered. It is a draft proof.

**Missing.** A reader. A tighter factor for small key spaces, where the allowance for atypical rows is
vacuous. Access finer than whole digests inside an encoder. A host that regroups after seeing public answers.

**Deliverable.** The bound read or machine-checked; a version whose factor is non-trivial for the small games
it is tested on; the statement for a host that chooses group sizes during signing.

**Done when.** The bound for the signer of the draft specification, with its trial loop as written, has been
read by someone outside.

## 3. Quantum queries

**Exists.** For the original property the literature gives an estimate of the form $(q+1)^2X$ and marks it
conjectured (Hülsing and Kudinov, Table 1; quoted in
[property/](property/#the-factor-in-the-quantum-estimate)). [property/quantum/](property/quantum/) claims
upper bounds: $(2q+1)^2\sigma_\pi$ when signing finishes before the search; with interleaving on one oracle and
uniform signing, $\sqrt P\le(2q+1)\sqrt{\sigma_i}+\sqrt{2Nq/L}$ for $L$ randomizer keys;
$(103/100)(2q+1)^2X$ at the reference forest when $L\ge2^{128}$; and, by a second argument, a factor of at
most 1.85 for every $q$ at the six forest shapes of SLH-DSA (statements 13 to 17 of
[RESULTS.md](RESULTS.md)). These are draft proofs.

**Missing.** An expert reader, first of all: the last two bounds have no added randomizer term, a case the study of
23 December 2026 leaves open. Then
a matching lower bound; a constant that does not depend on the forest parameters (the factors in
[property/quantum/PARAMETERS.md](property/quantum/PARAMETERS.md) are computed shape by shape, and the two
128-bit ones lean on $P\le1$ at large budgets); an arbitrary selector; public counters under interleaving.

**Deliverable.** The interleaved bound read by someone who works on proofs in the quantum random-oracle model,
or a located error; a statement with one constant for all parameters.

**Done when.** The status of the upper bound is settled either way by a reader outside this work.

## 4. Exact curves under forced pruning

**Missing.** The exact coverage curve, with the acceptance test on the histories and on the target, at the
published parameters of the schemes that prune by size.

**Exists.** For one scheme the exact curve through four earlier signatures at its introductory parameters,
through three at seven more of its ten published sets and through two at one
([curves/bpors-fp/](curves/bpors-fp/)); for another, exact curves through 18 or more earlier signatures at six
published settings and through two at three others ([curves/chains-bfp/](curves/chains-bfp/)); for single-tree
pruning the exact value at two earlier signatures at one published example, by a joint count, and an interval
at three ([curves/pors-fp/](curves/pors-fp/)). In every case computed the paper's bound is at or above the exact value.
Where the product of the acceptance rate and the coverage was compared (BPORS+FP, two to four earlier
signatures) the exact value is thousands of times above it. All of this is at the reference routing of
[README.md](README.md#notation-and-the-reference-routing). At the papers' own budgets and address lengths
[workloads/](workloads/) settles the sign of the change for every published setting, and gives its size only
as an interval, sometimes a wide one, wherever the exact curve stops early.

**Deliverable.** Exact values or certified intervals of stated width for the first several counts at every
published parameter set, with the second differences, and the resulting change under a routing policy as an
interval, at the reference routing and at each paper's own budget and address length (where the mean number
of visits is larger and more counts matter).

**Done when.** For each published set the change at the draft routing is known to a stated relative width, and
each computation is reproduced by a second method.

## 5. Hosts that adapt

**Missing.** The supremum of the coverage over signing policies that see part of the transcript before choosing
groups, in the language of this folder.

**Exists.** Bounds for several feedback models with FORS
([the grouping study](../shared-certificate/adaptive-grouping/)); the exact decomposition with a second term for
policies that change what a given visit count discloses
([the note, section 5](../shared-certificate/second-difference/)); and an example in the note's section 7 of a
host for which the weights of the identity are negative.

**Deliverable.** For each feedback model, the largest coverage a policy can reach for a given curve, stated
through the curve's differences, and the same for a curve with an acceptance test.

**Done when.** The bound for the draft's parameters is reproduced, and one scheme with forced pruning is carried
through.

## 6. Machine checking

**Missing.** A machine-checked version of any statement here.

**Exists.** Exact-arithmetic checks of the main statements on small instances, and two Lean files for the reuse law
and the grouped law in [the grouping study](../shared-certificate/adaptive-grouping/lean/).

**Deliverable.** The second-difference identity, the sampling law of the weights and the first-order bound of
[weights/](weights/) in a proof assistant; then the counting bound of [property/](property/); then the three
draft proofs of items 1 to 3, where a machine check would replace the reader they lack.

**Done when.** The statements compile from the definitions with no assumed lemma about the laws.

## 7. Several keys and several instances

**Missing.** The accounting for many public keys, shared primitives and all bottom instances at once.

**Exists.** The formal proof already handles several few-time instances under one key (Barbosa et al., quoted in
[property/](property/#what-remains-open)).

**Deliverable.** The generalized property and its counting bound in the multi-key setting, with the query
budgets tracked.

**Done when.** The single-key statements of this folder are the special case of one key.
