# Two size reductions for the proposed stateless SHRINCS signature

**Question.** Measured with the draft's own budget and costs (2^40 signatures per key, 16-byte values, SHA-256
compressions), where can signature bytes be saved, and which savings need no new construction?

**Approach.** Five studies against [the specification at the commit the proposal links](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md)
([the proposal](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338)). Each one first
reproduces the specification's published figures (5,777 bytes; 467 to 2,792 verification compressions; 1,707,229
compressions to sign on average) with its own script, then prices changes with the same cost model.

**Result.** Two changes survive:

1. **Mixed layers.** A stateless design of 5,131 bytes, 646 fewer than the draft, that is lower than the draft on
   every cost measured and has a slightly larger reuse margin. It rearranges two building blocks the draft already
   uses; it is not the standardized algorithm.
2. **A shared top certificate.** When several inputs are signed with one stateless key, the signer can make their
   routes agree on the top nine bits at 0.2% extra work, and the top one-time signature with its nine siblings
   (704 bytes) is then identical in all of them. Twenty inputs save 13,293 bytes. Each signature stays an ordinary
   stateless signature.

**Status.** Mixed layers: PAPER (scripts reproduce every figure; no implementation). Shared certificate: LOCAL (an
independent implementation written from the specification's text produced the signatures; not checked against the
draft's reference code). No Lean. See [what is not established](#what-is-not-established).

## 1. Mixed layers

Work is in SHA-256 compressions under the cost model of the studies. The reuse margin is the few-time (FORS) reuse
term at 2^40 signatures, in bits above 128.

| Design | Bytes | Verify, average / maximum | Sign, mean / 99th percentile | Key generation | Reuse margin |
|---|---:|---:|---:|---:|---:|
| Draft | 5,777 | 1,577.6 / 2,792 | 1,707,229 / 1,707,286 | 292,351 | +2.238 |
| **Mixed layers, 11-bit filter** | **5,131** | **1,571 / 1,571** | **1,632,585 / 1,662,197** | **267,263** | **+2.339** |
| Smallest that is no worse on every cost | 5,115 | 1,570 / 1,570 | 1,523,530 / 1,641,678 | 133,631 | +0.784 |
| Fixed-sum chains of one format in every layer | 4,987 | 2,247 / 2,247 | 1,452,197 / 1,924,727 | 215,039 | +0.181 |

The 5,131-byte design, bottom to top: three layers of height 8 whose one-time signature has 26 chains of radix 32
with target sum 483; two layers of height 9 with 32 chains of radix 16 and target sum 293; nine few-time trees of
height 14; a message filter of 11 zero bits. The one-time signatures are the checksum-free, fixed-sum kind with a
two-byte counter that the draft already uses on its stateful path.

A fixed-sum signature costs the same to verify every time; the draft's checksummed one costs less than its maximum
on an average valid signature. That is why the 4,987-byte row, although smallest and cheapest in the worst case, is
42.4% dearer than the draft on an average valid signature, and why it is not the row proposed here.

What it changes in the specification: the stateless one-time signature, two chain formats across layers, the message
filter, and one new address type for the stateless grinding hash. Full parameters, the search and its pruning:
[mixed-layers/REPORT.md](mixed-layers/REPORT.md).

## 2. A shared top certificate

If two stateless signatures of one key take routes that agree on the top nine bits of the tree number, the top
one-time signature authenticates the same child root in both. Its 35 chain values and nine sibling hashes, bytes
5,073 to 5,777 of each signature, are identical. A signer that tests message randomizers before building a signature
needs 512 trials on average per added input, at 7 compressions each.

| Inputs under one key | Saved, net of framing | Added signing work, whole group |
|---:|---:|---:|
| 2 | 693 bytes | 0.1% |
| 5 | 2,793 bytes | 0.2% |
| 20 | 13,293 bytes (11.5%) | 0.2% |

Matching eighteen bits shares two layers (1,408 bytes per added input) for about one more signature's work per input;
twenty-seven bits is not practical.

**Evidence.** [shared-certificate/vectors/](shared-certificate/vectors/) holds nine full-size signatures in three
groups, produced by [an independent implementation](shared-certificate/stateless.py). In the first group the two
signatures sign different messages, differ everywhere before byte 5,073 and are identical after it. Every signature
verifies on its own and is rejected after a one-bit change. `python3 -B bench.py experiment` regenerates the files
byte for byte.

**The signing rule decides the security.** The reuse term at 2^40 signatures, in bits (the draft's own figure is
130.238):

| Rule | Group cap 5 | Group cap 20 |
|---|---:|---:|
| The whole group is fixed before the shared prefix is chosen | 130.238 | 130.238 |
| A host may add inputs after seeing the group's prefix | 128.45 | 123.85 |
| A host may preview prefixes for free and retry | 95.9 | 95.9 |

So: fix the ordered inputs first, charge the group's capacity against the key's lifetime budget before any prefix
can be observed, release all signatures together, and cap the group. The inputs of one transaction are naturally
signed together.

Who changes: the signing device (it must choose randomizers internally; a signing-only interface would have to build
a whole signature per trial), the wallet, and the node, because a grouped witness is a consensus format. Without that
format nothing is saved on-chain. Details: [shared-certificate/REPORT.md](shared-certificate/REPORT.md).

## Both together

Not priced by either study; plain arithmetic on their figures. In the mixed-layer design the top certificate is 658
bytes, so twenty inputs of one key would take about 90,100 bytes before framing, against 115,540 with the draft
(22% less). The prefilter cost and the security table would have to be redone for that design.

## What is not established

- **Security of the mixed design.** The fixed-sum chains have a [published analysis](https://eprint.iacr.org/2022/778).
  That it carries over to two formats across layers, shifted target sums, a message filter and a new address type is
  a conjecture. Every term other than reuse sits at exactly 128 bits, as in the draft.
- **One term, classical.** The reuse figures are one term of a classical accounting under independent uniform
  routes. They are not a proof for the complete scheme and say nothing about a quantum attacker.
- **The draft's reference code.** The signatures in `shared-certificate/vectors/` were produced and verified by an
  independent implementation that reproduces the specification's size and its range of verification compressions.
  They were not run through the draft's own reference implementation.
- **Adaptive signing.** Collisions, private trials, partial releases, timeouts and restores under the grouping rule
  are not analysed; nor is crash-safe reservation on a device.
- **Search coverage.** The sizes are the smallest found in the searched families, not proven minimums.

## The five studies

The reports call each other "lane A" to "lane E", and "the review" is [background/REVIEW.md](background/REVIEW.md).

| Lane | Folder | Question | Answer |
|---|---|---|---|
| E | [mixed-layers/](mixed-layers/) | What is the smallest stateless design no worse than the draft on every cost? | 5,115 bytes; 5,131 with a reuse margin above the draft's. |
| D | [shared-certificate/](shared-certificate/) | Can a signer choose the overlap between signatures of one key? | Yes, 704 bytes per added input at 0.2% extra work, under an atomic signing rule. |
| B | [background/stateless-costs/](background/stateless-costs/) | How small is a stateless signature at the proposal's own costs, family by family? | 4,987 with fixed-sum chains and a filter; about 3,300 to 3,600 projected for designs of the challenge's kind, their security unproven in this setting. |
| A | [background/stateful/](background/stateful/) | Do the challenge's techniques shrink the stateful signature? | No: under one byte. A tidier header saves 1 to 4 bytes at the minimum size, 8 to 11 at the maximum. |
| C | [background/no-transition/](background/no-transition/) | Where can bytes be saved with no change to what a signing device produces? | Nowhere in a stock stateless signature beyond one byte; the specification has no slot for a later scheme. |

Two findings of the background studies are worth their own line:

- **A slot for a later scheme.** The signature's first byte is fully used (tree heights 0 to 254, and 255 for a
  stateless signature), the key length is fixed and there is no scheme registry. A smaller scheme can be added later
  without a new output type only if the output type leaves an upgradeable post-quantum leaf version or key type:
  one that today's nodes accept and a later soft fork can restrict. The proposal does not yet say how unknown leaf
  versions are treated ([background/no-transition/REPORT.md](background/no-transition/REPORT.md)).
- **Tree shape on the stateful path.** With the two prescribed trees of 32 uses, the unbalanced one gives smaller
  signatures through the eighth spend; the balanced one overtakes it at the ninth and is 5,920 bytes ahead after all
  32 ([background/REVIEW.md](background/REVIEW.md)).

## Reproducing

The scripts are Python 3, standard library only, and read two outside documents that are not copied into this
repository. From the repository root:

```
python3 proposal/fetch_sources.py
cd proposal/mixed-layers        && python3 -B reproduce.py
cd proposal/shared-certificate  && python3 -B bench.py experiment && python3 -B bench.py audit && python3 -B bench.py security
```

`fetch_sources.py` downloads the specification and the challenge's rules at pinned revisions and checks their
SHA-256 ([spec/README.md](spec/README.md)). Each study's `RUNS.md` lists its commands, expected output and runtime.
Where a run log names `material/spec/SHRINCS.md` it means `proposal/spec/SHRINCS.md`, and `material/ours/` means the
root of this repository.

## Relation to the rest of this repository

The techniques of [challenge/](../challenge/) were built for long chains and unused tree leaves. The draft's
stateful one-time signature has 32 chains of 16 values and 6.04 spare bits per digest, and its prescribed trees have
no unused leaf, so those techniques do not carry over ([background/stateful/REPORT.md](background/stateful/REPORT.md)).
What carries over is the method: reproduce the published figures first, then price each change against them.

The specification is by its authors and is licensed CC0-1.0 or MIT; see [NOTICE.md](../NOTICE.md).
