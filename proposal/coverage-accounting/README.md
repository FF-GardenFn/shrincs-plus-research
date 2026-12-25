# One accounting for the few-time term

**Question.** In a stateless hash-based signature, each signature is routed to one of $2^h$ few-time keys and
opens part of that key. The number of signatures a public key can make is limited by one probability: that a
fresh message digest asks only for values that earlier signatures at its key have already revealed. Two kinds of
proposal change that probability. Some change how signatures are routed (a signer that makes several signatures
share an address prefix, so that they share a certificate). Others replace the few-time scheme (forced pruning,
bucket thinning, guarded sharing, hash chains). Each has been analysed by itself, and new schemes keep arriving.
Can the term be analysed once, in a form each proposal plugs into?

**Answer.** For a fresh target and a signing policy fixed in advance, yes, in three parts that meet at one
formula. Let $R$ be the number of earlier signatures at the target's key. Let $C(r)$ be the probability that one
raw trial digest at that key passes the scheme's own acceptance test (the size limit under forced pruning; FORS
has none) and needs only values that $r$ earlier accepted signatures at that key revealed. The term is

```math
\sigma_\pi=\sum_r\Pr_\pi[R=r]\,C(r),
```

with the law of $R$ set by the signing policy $\pi$ and the curve $C$ set by the few-time scheme.

| Part | Folder | What it gives |
|---|---|---|
| The property | [property/](property/) | The game a security proof would use: the published one (interleaved target subset resilience) with two parameters added, a selector for the signer and a coverage rule for the scheme. Also a counting bound $(q+1)\sigma_\pi$ for two restricted classical experiments. Three further pages hold draft proofs, described below: [a reduction](property/reduction/) for a signer that shares a prefix, [the count on one shared oracle](property/one-oracle/), and [quantum queries](property/quantum/). |
| The policy | [weights/](weights/) | How a change of routing changes $\sigma$: an exact sampling law for the weights of [the second-difference identity](../shared-certificate/second-difference/), and a first-order formula with a proved error bound. |
| The scheme | [curves/](curves/) | The curve $C$ for five few-time schemes, exact where that was reachable, each priced under the same routing change. |

A fourth folder, [workloads/](workloads/), repeats the routing comparison at each paper's own signing budget
and address length instead of the reference routing below.

[RESULTS.md](RESULTS.md) lists the main statements with their status. [PROGRAM.md](PROGRAM.md) lists what is not
established, as work items.

## What the three parts say

**The signer's selection and the scheme's selection are the same kind of change.** A signer that shares a prefix
keeps the first trial whose address passes a test. A scheme with forced pruning keeps the first trial whose
encoding is small enough. In the published proof the few-time layer rests on one property of the message hash,
in which the randomizer is uniform; both changes replace that uniform choice by a selected one. When the two
tests read disjoint parts of the digest, and each slot's address test is fixed before its trials, they separate,
and the formula above is the result ([property/](property/)).

**The cost of a routing policy is a mass times an average of second differences.** For groups fixed in advance,
$`\sigma_g-\sigma_i=M\,\mathbb E[\Delta^2C(U+V)]`$. Here $M=p^2(2^b-1)\sum_j\binom{c_j}2$ is the excess expected
number of same-group pairs that both land on the target's key, and $U+V$ is a visit count with an explicit
sampling description. Replacing that count by the ordinary binomial one gives a shortcut whose error is bounded;
at the reference routing below the bound is three parts in $10^9$ of the change ([weights/](weights/)).

**The curve decides the size and the sign.** At the reference routing, grouping raises the coverage probability
for every published parameter set computed, by about $7\times10^{-9}$ to $3\times10^{-7}$ bits. That is
negligible at this routing; the point is that the size depends on the curve by more than an order of magnitude,
and that two small instances with tight budgets lose coverage instead. Where a scheme selects by size, the exact
curve is below the paper's bound. Where the comparison was made (BPORS+FP, two to four earlier signatures) it is
also thousands of times above the product of the acceptance rate and the coverage, so that product cannot stand
in for it ([curves/](curves/)).

**Three draft proofs take the property further.** [A reduction](property/reduction/) for a signer that
shares a prefix, [the count on one shared oracle](property/one-oracle/), where the bare count of one chance per
query turns out to be false, and [upper bounds against quantum queries](property/quantum/) of the order of the
estimate that the paper stating it marks as conjectured (bounds of that order with an added randomizer term are
proved elsewhere; see the limits below). Each is a full written proof, read line by line by a second pass
that did not write it. None is machine-checked and nobody outside has read them: they are the least settled
pages here. [RESULTS.md](RESULTS.md) gives their statements, 7 to 17.

## Notation and the reference routing

The symbols shared by every page:

| Symbol | Meaning |
|---|---|
| $h$, $p=2^{-h}$ | address length in bits; the probability that one signature lands on a given key |
| $N$ | number of signatures under one public key |
| $R$ | number of earlier signatures at the key of a fresh target |
| $C(r)$ | probability that the target is accepted and covered after $r$ earlier signatures at its key |
| $\Delta^2C(r)$ | $C(r+2)-2C(r+1)+C(r)$ |
| $\sigma_i$, $\sigma_g$ | $\mathbb E[C(R)]$ under independent routing and under groups that share a $b$-bit prefix |
| $w_r$, $M$ | the weights of $\sigma_g-\sigma_i=\sum_rw_r\Delta^2C(r)$ and their sum |

**The reference routing** (called the draft routing in the folders) takes the budget of the draft specification
studied in [the proposal](../README.md), $N=2^{40}$ signatures and $h=45$, and compares independent addresses
with the shared-certificate signer: groups of 20 fixed in advance that share a 9-bit prefix, with a last group
of 16. Both have a mean of $1/32$ visits to a key.

Each scheme folder keeps its paper's letters for the scheme's own parameters and says which it renamed. A letter
can therefore mean different things in two folders: $B$ is the number of prefixes in [weights/](weights/) and a
bucket parameter in the scheme folders, and $k$ is a number of trees for FORS and a subset size elsewhere.

## What this builds on

- [The second-difference note](../shared-certificate/second-difference/): the identity
  $\sigma_g-\sigma_i=\sum_rw_r\Delta^2C(r)$, the meaning of the second difference, and the first numbers. Read it
  first.
- [The shared top certificate](../shared-certificate/REPORT.md): the technique that makes signatures share a
  prefix, and why a signer would.
- [The grouping study](../shared-certificate/adaptive-grouping/): what a host that adapts can do to the reuse
  term with FORS.

## What is not established

- **The three draft proofs are claims until someone reads them.** The reduction, the bound on one shared
  oracle and the quantum bounds are long proofs written and checked by AI models. Two sessions agreeing is not
  a referee. The quantum page in particular gives bounds with no added randomizer term, a case the study of
  23 December 2026 leaves open, and should be read as a claimed proof awaiting an expert. The reduction covers FORS with prefix sharing only;
  forced pruning and the other schemes have no reduction here. Items 1 to 3 of [PROGRAM.md](PROGRAM.md) say
  what each still lacks.
- **Related work, with the comparison in progress.** Ren, Zhang, Cui and Yu, *Prepared Episodes for Short Online Hash
  Based Signatures* ([ePrint 2026/1708](https://eprint.iacr.org/2026/1708)), split the hypertree at an episode
  boundary so that the signatures of an episode share an upper certificate, and state a theorem that reduces
  unforgeability to a variant of the published property (PE-ITSR) with pseudorandom-function and hash terms.
  That is close to [the shared certificate](../shared-certificate/REPORT.md) and to the game and reduction
  here. A comparison of its property and its exposure analysis with the game and the formula above is under
  way and will be added to this folder. Until then, nothing here should be read as a statement about that paper.
- **A fresh target and a fixed policy.** A target chosen with knowledge of the transcript, and a host that
  adapts, are outside every statement here.
- **At the papers' own workloads the sign is known and the size often is not.** [workloads/](workloads/)
  prices the same grouping at each paper's own budget and address length. The change is positive in all 263
  published settings. For several schemes that select by size it is known only within a wide interval,
  because the weight sits on visit counts whose exact curves are not computed.
- **Exact curves are incomplete** where a scheme selects by size: see the table in [curves/](curves/).
- **Earlier and concurrent proofs.** Upper bounds of the order of the conjectured quantum estimate, with an added
  randomizer term, are proved elsewhere. Kudinov and Zhou, *Interleaved target subset resilience: improved
  analysis* (draft of 23 December 2026, SHRINCS/Security-Analysis at commit `86604276a98c`), treat signing
  interleaved with queries on one oracle. They show by exact small games that the bare count of one chance per
  query is false (Section 3.4), prove that count plus an explicit randomizer term for classical queries without
  reprogramming (Theorem 2), and prove a bound of the conjectured order plus $2\sqrt{rq/|\mathcal K|}$ for quantum
  queries (Theorem 3). They cite Yuan, Tibouchi and Abe (ACISP 2023; ePrint 2023/556) for an earlier proof in the
  quantum random oracle model, whose bound also carries an added term. Statements 9, 10 for uniform signing, 13
  and 14 here overlap with those results, and their classical randomizer term is smaller than ours. Statements 15
  and 16 give bounds with no added randomizer term, for a randomizer space of at least $2^{128}$ at the reference
  forest (15) and of the hash length at the six SLH-DSA shapes (16). That study asks whether the
  randomizer-dependent loss of the known bounds is inherent or an artifact of reprogramming, and says the
  question remains open for quantum adversaries (pages 3 and 28). The two statements bear on it at those
  parameters only; no general statement is claimed. The short search made when these pages were written missed
  the 2023 paper. No priority is claimed for anything here.
- **No outside reading.** The pages and scripts were written with AI models under the author's direction. Each
  number on a page is tied to its folder's script: recomputed by it, or, for two long computations, compared
  with a saved output that a separate script regenerates. Each folder was recomputed by a second pass that did
  not write it. Nobody outside has read them.

## Check it

From this folder, with Python 3.9 or later and the standard library: `python3 -B check.py`. It runs every
folder's own check and ends with `OK. Every folder's record and pages match its run.` It takes about eight
minutes. Two longer computations are kept with their saved outputs and are not rerun by it; their folders
say how to rerun them.
