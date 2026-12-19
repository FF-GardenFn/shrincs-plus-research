# The scheme side: coverage curves

**Question.** For each few-time scheme, how fast does the probability of covering a fresh target grow with the
number of earlier signatures at its key, and what does a change of routing cost with that curve?

Each folder here fixes one bottom key and computes $C(r)$: the probability that one raw trial digest passes the
scheme's acceptance test and finds every value it needs among the disclosures of $r$ earlier accepted
signatures. The policy side, in [../weights/](../weights/), turns a curve into the change of coverage under a
routing policy through its second differences $\Delta^2C(r)=C(r+2)-2C(r+1)+C(r)$.

## Four curves, kept apart

Where a scheme lets the signer retry until an encoding passes a test, four different curves exist and the
folders never mix them.

- **Exact.** Earlier signatures drawn from the accepted encodings; the target drawn before the test, and its
  passing the test is part of the event.
- **Target untested.** Accepted earlier signatures, the target's test dropped. This is the quantity the papers
  bound.
- **Untested** (the folders call it the raw-history curve). No test on either side.
- **The paper's bound curve.** The upper bound the scheme's paper uses, as a function of $r$.

A pointwise upper bound on a curve does not bound its second differences, so a change of coverage computed from
a bound curve is that bound's own change and nothing more.

## The schemes at one routing

The reference routing takes the budget of the draft specification, $2^{40}$ signatures and 45-bit addresses, and
compares independent addresses with the shared-certificate signer: groups of 20 fixed in advance that share a
9-bit prefix, with a last group of 16. The mean number of visits to a key is $1/32$ under both. The few-time
parameters are the papers'; this routing is not the papers' own. The same comparison at their budgets and
address lengths is in [../workloads/](../workloads/).

The last column is the change in bits, $\log_2(\sigma_g/\sigma_i)$, for the exact curve. A positive value means
grouping raises the coverage probability. An interval means the exact curve is known only for the first counts
and the rest is bracketed with the paper's bound as a ceiling.

| Scheme | Folder | Parameter sets | Exact curve computed through | Exact over untested at two visits | $\log_2(\sigma_g/\sigma_i)$ |
|---|---|---|---|---|---|
| FORS | [fors/](fors/) | 10 trees of height 13 (the draft) | every $r$ (closed form) | 1 (no test) | 2.34266e-8 |
| PORS with forced pruning | [pors-fp/](pors-fp/) | $(t,k,m_{\max})=(65536,12,112)$ | $r=2$, and an interval at $r=3$ | 7.3786979% (between 7% and 8%) | [2.9987313e-8, 4.1057446e-8], inside the earlier [1.2650e-8, 1.0493e-7] |
| BPORS+FP | [bpors-fp/](bpors-fp/) | $(K,B,t,k,m_{\max})=(4,7,132,5,87)$; the other nine published sets are in the folder | $r=4$ here; $r=2$ at nine of the ten sets and $r=3$ at eight | 22.3% | 6.9429009e-9–6.9543535e-9, inside the earlier 6.9340e-9–7.0388e-9 |
| Guarded sharing (BGS-CC) | [guarded-sharing/](guarded-sharing/) | ten published sets | every $r$ computed (the paper's general recurrence) | the acceptance rate (independent test) | 8.42686862e-9 to 2.88453198e-7 |
| Hash chains, blockwise pruning | [chains-bfp/](chains-bfp/) | six standard settings | $r=18$ (21 for one) | 6.91% for 128f | 1.7551e-8 to 1.8209e-7 |

Across the FORS parameter sets that the same papers list, the change ranges from 7.70110e-9 to 2.37920e-7 bits,
so the spread between schemes is comparable to the spread within one scheme. All of these changes are
negligible at this routing; what the table shows is that the size comes from the curve. In every published
setting computed, grouping raises coverage. Two small instances with a tight budget go the other way: a
four-leaf tree where only sibling pairs pass has a change of -9.8751e-11 bits ([pors-fp/](pors-fp/)) and
-4.9569e-11 bits ([chains-bfp/](chains-bfp/)).

## What selection inside a scheme does

Forced pruning changes two things: which earlier signatures exist, and which covered targets pass. The folders
separate them.

- **Selecting the histories changes little at published sizes.** With the target's test dropped, accepted
  histories give 100.4% of the untested coverage at two visits for BPORS+FP at its introductory parameters, and
  about one part in a million more than untested for PORS at $(65536,12,112)$.
- **The target's test removes most covered targets, but far fewer than the acceptance rate suggests.** For
  BPORS+FP a raw target passes about once in 61,730 draws, while at two visits 22% of covered targets pass: the
  joint probability there is about 13,727 times the product of the two marginals. A covered target is built
  from leaves that accepted signatures opened, and those are the encodings the test favours.
- **The paper's bound is safe but not tight, and the product is not safe.** The bound, which discards
  acceptance by design, is about 5.4 times the exact value at two visits for BPORS+FP (the exact value is
  0.185010 of it), and its second differences are not the curve's. Multiplying the coverage by the acceptance
  rate would fall below the exact value by four orders of magnitude.
- **An independent test is different.** Guarded sharing rejects on bits that are independent of the route, and
  its exact curve is the untested one times the acceptance rate, proved in its folder.

## What is not established

The exact curve under forced pruning is incomplete at published parameters: two visits for PORS (a joint count
gives the exact value without listing the 39,997,679,365 accepted target shapes) and an interval at three;
four visits for BPORS+FP at one parameter set, three at seven others, two at one and an interval at the last;
two visits for the three limited-use settings of the hash-chain scheme. For an exact curve at
published parameters, the transition from convex to concave is located only for FORS. At the papers' own
budgets and address lengths [../workloads/](../workloads/) gives the sign of the change and, where the exact
curve stops early, only an interval for its size. These are item 4 of [../PROGRAM.md](../PROGRAM.md).

## How the folders are laid out

Each folder has a `README.md` of about a thousand words with one headline table, a `summary.json` with every
curve computed, and a `check.py` whose `--verify` mode reruns the computation and compares it with the record
and with the pages. Every folder but [fors/](fors/) also has a `DETAILS.md` with the derivations, proofs and
small exhaustive experiments. Long computations are kept in their own script with the saved output beside it.
