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

**Status.** Mixed layers: LOCAL, implemented and measured ([mixed-layers/impl/](mixed-layers/impl/)): every signature
5,131 bytes; verification 1,571 compressions for a message plus context of at most 53 bytes; stateless key generation
267,263; signing a mean of 1,631,393 compressions over 20 keys, against the model's 1,632,585. Shared certificate:
LOCAL; the nine test signatures, produced by an independent implementation written from the specification's text, are
accepted by the draft's reference code at four revisions and reproduced by its signer byte for byte
([shared-certificate/reference-check/](shared-certificate/reference-check/)). No Lean. See
[what is not established](#what-is-not-established).

## 1. Mixed layers

Work is in SHA-256 compressions under the cost model of the studies. The reuse margin is the few-time (FORS) reuse
term at 2^40 signatures, in bits above 128.

| Design | Bytes | Verify, average / maximum | Sign, mean / 99th percentile | Key generation | Reuse margin |
|---|---:|---:|---:|---:|---:|
| Draft | 5,777 | 1,577.6 / 2,792 | 1,707,229 / 1,707,286 | 292,351 | +2.238 |
| **Mixed layers, 11-bit filter** | **5,131** | **1,571 / 1,571** | **1,632,585 / 1,662,197** | **267,263** | **+2.339** |
| Smallest found that keeps the draft's few-time scheme and is no worse on every cost | 5,115 | 1,570 / 1,570 | 1,523,530 / 1,641,678 | 133,631 | +0.784 |
| Fixed-sum chains of one format in every layer | 4,987 | 2,247 / 2,247 | 1,452,197 / 1,924,727 | 215,039 | +0.181 |

The 5,131-byte design, bottom to top: three layers of height 8 whose one-time signature has 26 chains of radix 32
with target sum 483; two layers of height 9 with 32 chains of radix 16 and target sum 293; nine few-time trees of
height 14; a message filter of 11 zero bits. The one-time signatures are the checksum-free, fixed-sum kind with a
two-byte counter that the draft already uses on its stateful path.

A fixed-sum signature costs the same to verify every time; the draft's checksummed one costs less than its maximum
on an average valid signature. That is why the 4,987-byte row, although the smallest in the table and cheaper than
the draft in the worst case (2,247 against 2,792), is 42.4% dearer than the draft on an average valid signature, and
why it is not the row proposed here.

What it changes in the specification: the stateless one-time signature, two chain formats across layers, the message
filter, and one new address type for the stateless grinding hash. Full parameters, the search and its pruning:
[mixed-layers/REPORT.md](mixed-layers/REPORT.md).

**Implementation.** [mixed-layers/impl/](mixed-layers/impl/) implements the 5,131-byte row and measures it on 20
independent keys. Size, verification and key generation equal the table's row exactly; signing averages 1,631,393
compressions, 0.64 standard errors below the model's mean (20 draws do not establish a 99th percentile). The 1,571
holds for a message plus context of at most 53 bytes; from 54 to 117 bytes it is 1,572, as for the draft. Set to the
draft's parameters the same code is byte-identical to the independent implementation of section 2. An adversarial
review found no forgery against the verifier; its three findings (an untested sum check, seed material shared between
the two suites, an untested key length) are fixed, and a mutation check confirms that deleting any one of ten checks
makes the suite of 23 tests fail. Choices the specification would have to state, such as how a verifier knows the
suite, are listed in [mixed-layers/impl/README.md](mixed-layers/impl/README.md).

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
byte for byte. The draft's reference code accepts all nine at four revisions of its repository and rejects 36 altered
copies; its signer, given each signature's message and randomizer, reproduces all nine byte for byte
([shared-certificate/reference-check/](shared-certificate/reference-check/)). The reference code was run from its own
repository, not copied here.

**The signing rule decides the reuse term.** For the draft at 2^40 signatures per key, independent routes give
130.238 bits. With nine shared route bits and a uniform target drawn after signing, the figures are:

| Rule | Group cap 5 | Group cap 20 |
|---|---:|---:|
| The group is fixed and its capacity reserved before the prefix is revealed | 130.238 | 130.238 |
| Every starter is charged before preview; only prefixes guide later appends | 128.46134 to 128.46303 | 123.87102 to 123.87746 |
| The host may preview prefixes for free and retry | 95.92143 | 95.92143 |

Fair groups keep this term above 128 bits at any practical size on both designs. Fix the capacity schedule and
ordered inputs before revealing a prefix, charge the full reservation even on cancellation, and release the
signatures together. For a fresh target, if the host may append after a preview, the largest caps are **6 for the
draft and 3 for the 5,131-byte design** with its 11-bit filter. This holds even with past signatures visible, if
each starter is charged before preview and each follower before its draw. If the target prefix is known beforehand,
the paid cap is 1 for both. With free prefix previews even cap 1 fails. The
[bounds for each rule](shared-certificate/adaptive-grouping/) concern one term of a classical accounting, not a
proof for the complete scheme.

Who changes: the signing device (it must choose randomizers internally; a signing-only interface would have to build
a whole signature per trial), the wallet, and the node, because a grouped witness is a consensus format. Without that
format nothing is saved on-chain. Details: [shared-certificate/REPORT.md](shared-certificate/REPORT.md).

## Both together

Not priced by either study; plain arithmetic on their figures. In the mixed-layer design the top certificate is 658
bytes, so twenty inputs of one key would take about 90,100 bytes before framing, against 115,540 with the draft
(22% less). The grouping study gives the mixed design's reuse limits; its prefilter cost still needs to be priced.

## Bytes against signing work

In the benchmark thread (Delving Bitcoin topic 3446) it was argued that a stateless witness already pays for its
verification, so bytes, not verification, bind. [background/signing-frontier/](background/signing-frontier/) asks how
many bytes each step of extra signing work buys under three verification rules: V0, the draft's limits; V1, a full
block no slower to check than a block of P2TR payments (197 compressions per Schnorr verification); V2, each input's
maximum verification within the budget its witness buys (127 per Schnorr-equivalent). Signature bytes at the draft's
reuse margin:

| Signing work allowed | V0 | V1 | V2 |
|---|---:|---:|---:|
| 1× (the draft's) | 5,131 | 5,099 | 4,925 |
| 2× | 4,809 | 4,809 | 4,539 |
| 4× | 4,505 | 4,505 | 4,265 |

The signing 99th percentile binds in every cell, and no rule stops buying bytes by 4×. V2 costs nodes: at 197 compressions per
Schnorr verification (no SHA-NI), a block filled with its 1× winner takes 2.8 times the Schnorr-equivalents of a block
of P2TR payments, its 4× winner six times (both under the roughly 80,000 Schnorr verifications a block can already demand in the worst case). The same security
accounting and its limits apply. All rows, both reuse floors and an estimate of device seconds are in [its
README](background/signing-frontier/README.md).

## Bytes against signatures per key

[The lifetime study](background/signature-budget/) gives the smallest mixed signatures found, in bytes, at the draft's
reuse floor and verification limits. The columns cap mean signing work, its 99th percentile and stateless key
generation at the stated multiple of the draft's costs. Even at 2^20 signatures and twice the work allowance,
3,397 bytes is 41.2% below the draft's 5,777 but above the half-size target of 2,888.
At 2^20 signatures per key and eight times the work allowance, the [follow-up](background/signature-budget/halving/REPORT.md)
finds a mixed minimum of 3,029 bytes at the 128-bit reuse floor with witness-paid or unconstrained verification;
at or below 2,888 bytes the best reuse exponent is 120.67 bits even with verification unconstrained.

| Signatures per key | 1× (draft costs) | 2× |
|---|---:|---:|
| 2^20 | 3,607 | 3,397 |
| 2^25 | 3,911 | 3,703 |
| 2^30 | 4,313 | 4,071 |
| 2^35 | 4,745 | 4,393 |
| 2^40 | 5,131 | 4,809 |

## Spending after the tripwire

If the ECC leaf is disabled, what does one owner pay to sweep twenty eligible inputs into one P2MR output using the
draft's 5,777-byte stateless signature and the witness format assumed for each rule?

| Spending rule | 20 inputs, vB | Weight saved |
|---|---:|---:|
| One signature per input | 30,209 | 0% |
| The shared certificate (this repository) | 26,886 | 11.0% |
| [OP_CC](https://delvingbitcoin.org/t/2177/1), identical scriptPubKeys (billymcbip) | 2,668 | 91.2% |
| [One recovery signature](https://delvingbitcoin.org/t/2158/15) (gmaxwell) | 2,909 | 90.4% |
| [OP_CIV](https://groups.google.com/g/bitcoindev/c/oFbEQb_DB3I), precommitted outpoints (Tadge Dryja) | 3,623 | 88.0% |
| [Common-key leaves](https://groups.google.com/g/bitcoindev/c/oFbEQb_DB3I), 100 candidates (conduition) | 4,039 | 86.6% |

If all 161,657,794 modeled coins move once, five inputs per owner at full block capacity, that is 1,704.6 days with
a stateless signature per input or 402.9 to 479.1 with one per eligible sweep. This measures capacity, not a deadline.
[The study](background/post-tripwire-spend/) gives the stateful figures, the costs before the tripwire and each proposal's source.

## What is not established

- **Security of the mixed design.** The fixed-sum chains have a [published analysis](https://eprint.iacr.org/2022/778).
  That it carries over to two formats across layers, shifted target sums, a message filter and a new address type is
  a conjecture. Every term other than reuse sits at exactly 128 bits, as in the draft.
- **One term, classical.** The reuse figures assume independent private trials. The ungrouped routes are uniform
  and independent; grouped routes share the stipulated prefix. This is one term of a classical accounting, not a
  proof for the complete scheme or a bound against a quantum attacker.
- **Mixed layers in other code.** The implementation agrees with one independent verifier written from the same
  conventions; the draft's reference code implements only the draft's suite.
- **Adaptive signing.** When the target is drawn after signing, the exact optimal paid append policies remain open
  both for hosts that see only prefixes and for hosts that see full signatures. The reduction from a real signer
  to independent private trials and crash-safe reservation across devices and restores are also open.
- **Search coverage.** The sizes are the smallest found in the searched families, not proven minimums.

## The studies

The five original reports call each other "lane A" to "lane E", and "the review" is
[background/REVIEW.md](background/REVIEW.md). The next four studies were added on December 10, 2026, the study
of adaptive grouping on December 11, and the study of what a spend costs against an output's amount on December 22.

| Lane | Folder | Question | Answer |
|---|---|---|---|
| E | [mixed-layers/](mixed-layers/) | What is the smallest stateless design that keeps the draft's few-time scheme and is no worse than the draft on every cost? | 5,115 bytes; 5,131 with a reuse margin above the draft's. |
| D | [shared-certificate/](shared-certificate/) | Can a signer choose the overlap between signatures of one key? | Yes, 704 bytes per added input at 0.2% extra work, under an atomic signing rule. |
| B | [background/stateless-costs/](background/stateless-costs/) | How small is a stateless signature at the proposal's own costs, family by family? | 4,987 with fixed-sum chains and a filter; about 3,300 to 3,600 projected for designs of the challenge's kind, their security unproven in this setting. |
| A | [background/stateful/](background/stateful/) | Do the challenge's techniques shrink the stateful signature? | No: under one byte. A tidier header saves 1 to 4 bytes at the minimum size, 8 to 11 at the maximum. |
| C | [background/no-transition/](background/no-transition/) | Where can bytes be saved with no change to what a signing device produces? | Nowhere in a stock stateless signature beyond one byte; the specification has no slot for a later scheme. |
| | [mixed-layers/impl/](mixed-layers/impl/) | Does the 5,131-byte design hold up as code? | Yes: every signature 5,131 bytes, verification 1,571 for a message plus context of at most 53 bytes, key generation 267,263, signing within 0.64 standard errors of the model; 23 tests pass and all 10 one-line mutants are caught. |
| | [shared-certificate/reference-check/](shared-certificate/reference-check/) | Does the draft's reference code accept the nine test signatures? | Yes, at four revisions; 36 altered copies rejected; its signer reproduces all nine byte for byte. |
| | [background/signing-frontier/](background/signing-frontier/) | How many bytes does extra signing work buy when verification is judged by Bitcoin's own measures? | At the draft's signing cost 5,131, 5,099 and 4,925 bytes under the three rules; at four times, 4,505, 4,505 and 4,265. The signing 99th percentile binds. |
| | [background/post-tripwire-spend/](background/post-tripwire-spend/) | What does it cost to spend after the ECC leaf is disabled? | For twenty eligible inputs and one output, the shared certificate saves 11.0% of transaction weight; the four proposed rules that use one stateless signature save 86.6% to 91.2%. |
| | [shared-certificate/adaptive-grouping/](shared-certificate/adaptive-grouping/) | How large can a group be before reuse falls below 128 bits? | Fair reservations pass at practical sizes. For a fresh target with paid appends the caps are 6 (draft) and 3 (filtered mixed design); with free previews no cap passes. The fair-group formula is machine-checked in Lean. |
| | [shared-certificate/second-difference/](shared-certificate/second-difference/) | What changes when signatures share an address prefix? | The change in the probability of covering a fresh target is a sum of weights set by the routing policy times second differences of the few-time scheme's coverage curve. For groups fixed in advance the weights are nonnegative with a closed-form sum. Checked on the guarded-sharing example, a small BPORS+FP model and the draft's FORS parameters, where three terms carry 98.76% of the change. No priority claim. |
| | [coverage-accounting/](coverage-accounting/) | Can the few-time term be analysed once, in a form each signing policy and each few-time scheme plugs into? | For a fresh target the term is a sum over visit counts of the policy's visit law times the scheme's coverage curve. The policy side has an exact sampling law for the weights and a first-order formula with a proved error bound; the scheme side has the curves of five few-time schemes, exact where reachable; the property a reduction would use is stated as one game with two parameters. Three draft proofs go further: a reduction for a signer that shares a prefix, the count on one shared oracle, and upper bounds against quantum queries. None is machine-checked and nobody outside has read them. No priority claim. |
| | [background/signature-budget/](background/signature-budget/) | Can a key limited to 2^20 signatures halve the draft's stateless signature? | Neither searched family reaches 2,888 bytes under the draft's verification limits. Mixed layers reach 3,527 at the draft's costs and a 128-bit reuse floor, or 3,397 with twice the signing and key-generation allowances at the draft's floor. |
| | [background/migration/](background/migration/) | Who has to move old outputs, what has been proposed for each group, and how large are the groups? | At block 978,959, 7,189,753 BTC (35.7% of unspent value) had its key or script on chain, in line with two earlier counts on the forum. Of the 5,285,389 BTC exposed by reuse, 86.9% arrived after the key or script was already public. Exposed value on scripts older than BIP 32 is 1,806,048 BTC, 94% of it P2PK. With a map of the forum's discussion and a study of signed pairs for owners who prepare and then go offline. |
| | [background/spend-affordability/](background/spend-affordability/) | How much of the unspent output set could pay for a one-input SHRINCS spend within a fee limit? | At block 978,959, with a fee of at most 1% of the output's amount on 54 of 60 days: 11.37 to 23.92% of outputs at the draft's 5,777 bytes and 23.92 to 28.68% at a hypothetical 1,500 bytes, holding 99.642 to 99.948% and 99.948 to 99.985% of the value. A Taproot spend of the same shape passes for 26.83 to 39.39%. The amounts are public in bands, so each share is a range. |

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

The scripts are Python 3, standard library only. The two outside documents and the migration model are fetched
separately from this repository. From the repository root:

```
python3 -B proposal/shared-certificate/adaptive-grouping/G.py build && python3 -B proposal/shared-certificate/adaptive-grouping/verify.py
python3 proposal/fetch_sources.py
cd proposal/mixed-layers        && python3 -B reproduce.py
cd proposal/shared-certificate  && python3 -B bench.py experiment && python3 -B bench.py audit && python3 -B bench.py security
python3 -B -u proposal/mixed-layers/impl/test_mixed.py
python3 -B -u proposal/mixed-layers/impl/mutants.py
python3 -B proposal/background/signing-frontier/reproduce.py
python3 -B proposal/background/signature-budget/budget.py && python3 -B proposal/background/signature-budget/verify.py
```

The reference check needs a checkout of the draft's repository, which states no licence and is not copied here; its
commands are in [shared-certificate/reference-check/README.md](shared-certificate/reference-check/README.md).

`fetch_sources.py` downloads the specification, the challenge's rules and vnprc's migration repository at pinned
revisions and checks each file's SHA-256 ([spec/README.md](spec/README.md)). Each study's `RUNS.md` lists its commands, expected output and runtime.
Where a run log names `material/spec/SHRINCS.md` it means `proposal/spec/SHRINCS.md`, and `material/ours/` means the
root of this repository. The run logs of `mixed-layers/impl/` and `background/signing-frontier/` name `out/` and
`inputs/`; each `RUNS.md` says what they map to.

## Relation to the rest of this repository

The techniques of [challenge/](../challenge/) were built for long chains and unused tree leaves. The draft's
stateful one-time signature has 32 chains of 16 values and 6.04 spare bits per digest, and its prescribed trees have
no unused leaf, so those techniques do not carry over ([background/stateful/REPORT.md](background/stateful/REPORT.md)).
What carries over is the method: reproduce the published figures first, then price each change against them.

The specification is by its authors and is licensed CC0-1.0 or MIT; see [NOTICE.md](../NOTICE.md).
