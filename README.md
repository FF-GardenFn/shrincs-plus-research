# SHRINCS+ signature-size research

> When progress is stuck along one presentation, exchange the generator. The same object is presented a second time,
> along a different direction through the same point. Along the old direction the obstacle is never transverse and
> counts with multiplicity q. Along the new one it is transverse and counts once.
>
> F&F

Working material from five days (December 3 to 7, 2026) on the public SHRINCS+ signature-size challenge
([Layr-Labs/shrincs.golf](https://github.com/Layr-Labs/shrincs.golf)): stateless hash-based signatures whose
correctness and security are certified by a Lean 4 proof about the exact RISC-V programs that sign and verify.

Since December 9, 2026 it also carries open research for the Bitcoin cryptography upgrade proposal
([Delving Bitcoin](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338)): smaller stateless
signatures measured at the draft's own costs, their implementation and checks, and what signing and spending would
cost under the rules being discussed ([proposal/](proposal/); the forum topic is
[Reducing the stateless SHRINCS signature size](https://delvingbitcoin.org/t/reducing-the-stateless-shrincs-signature-size-constructions-trade-offs-and-open-research/3454)).

It is published so that anyone working on hash-based, quantum-resistant signatures for Bitcoin or elsewhere can
reuse it, check it, and take it further. The challenge work is finished; the proposal research continues, and issues
and pull requests are welcome.

**Read this first.** This is research material from a contest, not a product. Nothing here has had a security audit.
Only the four entries marked VERIFIED below were checked by the challenge organizer; everything else is our own work at
the stated level of evidence and may contain errors. Nothing here is endorsed by the organizer, by Blockstream, or by
anyone else.

## For the Bitcoin proposal

Measured with the draft's own budget and costs, not the challenge's ([proposal/](proposal/)):

| | Bytes | What it is |
|---|---:|---|
| The draft's stateless signature | 5,777 | |
| Mixed layers | 5,131 | lower than the draft on every cost measured, with a slightly larger reuse margin; not the standardized algorithm. [Implemented and measured](proposal/mixed-layers/impl/): every signature 5,131 bytes, verification 1,571 compressions for a message plus context of at most 53 bytes, signing on the model; 23 tests, and deleting any one of ten verifier checks makes them fail |
| A shared top certificate | 704 saved per added input | several inputs signed with one key share the top one-time signature; twenty inputs save 13,293 bytes at 0.2% more signing work; each signature stays an ordinary one. Its nine test signatures are [accepted by the draft's reference code](proposal/shared-certificate/reference-check/) at four revisions and reproduced by its signer byte for byte |

Three cost studies on the questions the proposal thread is asking:

- **[Bytes against signing work](proposal/background/signing-frontier/).** If verification is judged by Bitcoin's own
  measures rather than the draft's limits, the stateless signature is 5,099 bytes at the draft's signing cost when a
  full block must check no slower than today's, 4,925 when each input's witness pays for its verification, and 4,809
  and 4,539 at twice the signing work. Signing work is what binds.
- **[Bytes against signatures per key](proposal/background/signature-budget/).** At 2^20 signatures per key, mixed
  layers reach 3,527 bytes at the draft's costs and a 128-bit reuse floor. With twice the signing and key-generation
  allowances they reach 3,397 bytes even at the draft's reuse floor. That is 41.2% below the draft's 5,777 bytes;
  neither searched family reaches half under the draft's verification limits.
- **[Spending after the tripwire](proposal/background/post-tripwire-spend/).** Once the ECC leaf is disabled, coins
  move through their SHRINCS leaf. For one owner sweeping twenty inputs, the shared certificate saves 11% of the
  transaction; the proposed rules that let one signature serve several inputs (OP_CC, OP_CIV, common-key leaves, a
  shared recovery key; each credited to its author) save 87 to 91% on the inputs that qualify, each at its own price
  in privacy and consensus change.

None of this is a security proof for a complete scheme; [proposal/README.md](proposal/README.md) lists what is not
established. The challenge's own techniques, below, do not carry over to the draft, and its sizes are not directly
comparable with the draft's: the challenge counts 64-byte blocks of an idealized oracle, not SHA-256 compressions.

## Find your way

| To | Go to |
|---|---|
| see what applies to the Bitcoin proposal's draft | [proposal/README.md](proposal/README.md): two size reductions, their evidence and their limits |
| run or port the 5,131-byte design | [proposal/mixed-layers/impl/](proposal/mixed-layers/impl/): code, tests, positive and negative test vectors |
| check the test signatures against the draft's own code | [proposal/shared-certificate/reference-check/](proposal/shared-certificate/reference-check/) |
| see what each signing or spending rule would cost | [signing-frontier/](proposal/background/signing-frontier/) and [post-tripwire-spend/](proposal/background/post-tripwire-spend/) |
| contribute | open an issue or a pull request; each study's `RUNS.md` says how to reproduce it |
| see every research direction on one page, each with its question, result and status | [challenge/README.md](challenge/README.md): current work first, then the archive |
| reuse the ranking decoder | [The ranking decoder](#the-ranking-decoder): its files, proofs, routine and ports |
| reuse the subtree search | [The subtree search](#the-subtree-search): contract, security argument, programs |
| check what the challenge organizer verified | [Status of each part](#status-of-each-part): four entries, each with its pull request |
| continue the unfinished 2,822-byte design | [Continuing the 2,822-byte design](#continuing-the-2822-byte-design) |
| see why this design family stops at 2,820 bytes, and what was tried and failed | [The floor and the negative results](#the-floor-and-the-negative-results) |
| look at the earlier encodings and one-byte steps | [archive/](archive/), indexed in [archive/README.md](archive/README.md) |
| know what not to take at face value | [KNOWN-ISSUES.md](KNOWN-ISSUES.md) |
| know whose work this builds on | [NOTICE.md](NOTICE.md) |

## What is new here

1. **Dense layer labels (a ranking decoder).** Fixed-sum Winternitz signing normally draws digests until one has the
   right digit sum, or carries a checksum. Here the digest is read as one number, accepted if it falls in a range, and
   converted directly into a digit tuple of the right sum by exact counting, with a small label carried in a tree
   sibling. No rejection loop, no checksum. In the four verified entries; adopted and credited by later leaders of the
   challenge.
   Where: [the decoder, file by file](#the-ranking-decoder); the definitions are section 2 of
   [challenge/f5/SPEC.md](challenge/f5/SPEC.md).
2. **Folded count tables.** The decoder's tables are symmetric and mostly zero above a diagonal; storing half rows cut
   one entry's programs from 483,956 to 176,420 bytes with every proof intact.
   Where: [challenge/p844f](challenge/p844f/) (verified) and [challenge/p848f](challenge/p848f/); the study that
   sized the tables is [challenge/radical/f3-table-folding-study.md](challenge/radical/f3-table-folding-study.md).
3. **The subtree search (first published here).** Every tree of the hypertree has leaves that are never used. Replace
   the label of such an unused subtree, as input to its parent, by the label XOR t for the first t that makes the two
   half-roots agree on a residue. The signature omits the residue and the verifier restores it from the half it
   computes. No counter is sent: the search's choice is absorbed by a value that already travels at full width. Worth
   one byte per site; three sites in the 2,822-byte design.
   Where: one site, with a full certificate, in [challenge/p831](challenge/p831/); three sites in
   [challenge/p824](challenge/p824/); [the pieces, file by file](#the-subtree-search).
4. **Two prices for one signature bit.** In this design family, saving a bit by fewer chains and more grinding costs
   the signer about 45,000 hash blocks; saving it by the subtree search costs about 100. The cheap side is limited
   by the number of sites: agreements stacked on one root path multiply their moduli.
   See also the exchange table in section 2 of [the floor study](challenge/p824/k3/REPORT.md).
5. **A floor for the design family.** With chain counts, caps, sums, radices and packing all free, and the forest,
   tree populations, salt and gate as in the reference row: at least 2,820 bytes under the published security
   accounting, 2,815 even if each search is given the whole signing or key generation budget.
   Where: [the study](challenge/p824/k3/REPORT.md) and [how to rerun it](challenge/p824/k3/RUNS.md).
   As of this writing (December 8, 2026) the challenge's board has gone below this figure: entries at 2,803 bytes
   were verified ([pull request 641](https://github.com/Layr-Labs/shrincs.golf/pull/641)). By their authors'
   description they sharpen the security accounting that this floor takes as given, and compute Merkle nodes with
   two chained hash calls, a node construction this study did not consider. We have not analyzed them, and we are no
   longer following the board: later entries are not reflected here.
6. **Negative results, with scripts.** Three structural ideas tested to a definite no: removing a forest round with
   parity constraints on the route; widening a radix to make room; replacing the forest by seed trees with a
   message-selected frontier (one earlier opening supplies nothing new, two openings each supply half the tree).
   Each test shows that a design fails a specific accounting; none is an attack.
   Where: [one report per idea](#the-floor-and-the-negative-results).

## Status of each part

| Level | Meaning |
|---|---|
| VERIFIED | The challenge organizer's verifier accepted the entry exactly as claimed. |
| CERTIFIED | Our own clean build of the full certificate under the organizer's limits; never submitted. |
| PARTIAL BUILD | The listed Lean modules compile on the organizer's tree in a working build; not a full certificate. |
| PAPER | An analysis with scripts that reproduce its figures; no Lean. |
| LOCAL | Executed and cross-checked locally (reference and RISC-V agree on test vectors); no certificate. |

| Folder | What | Size | Level |
|---|---|---:|---|
| [challenge/p852](challenge/p852/) | dense labels on the 2,854-byte leader ([pull request 484](https://github.com/Layr-Labs/shrincs.golf/pull/484)) | 2,852 B | VERIFIED |
| [challenge/p851](challenge/p851/) | the same on a second tree ([pull request 495](https://github.com/Layr-Labs/shrincs.golf/pull/495)) | 2,851 B | VERIFIED |
| [challenge/p848](challenge/p848/) | the same on a third tree ([pull request 508](https://github.com/Layr-Labs/shrincs.golf/pull/508)) | 2,848 B | VERIFIED |
| [challenge/p844f](challenge/p844f/) | folded tables ([pull request 520](https://github.com/Layr-Labs/shrincs.golf/pull/520)) | 2,844 B | VERIFIED |
| [challenge/p831](challenge/p831/) | the subtree search in the top tree | 2,831 B | CERTIFIED |
| [challenge/p848f](challenge/p848f/) | folded tables on the 2,848-byte entry | 2,848 B | CERTIFIED |
| [challenge/f5](challenge/f5/) | dense labels on the 2,871-byte tree | 2,870 B | CERTIFIED |
| [archive/tail8](archive/tail8/), [archive/tail7](archive/tail7/) | earlier one-byte steps | 2,886 B, 2,887 B | CERTIFIED |
| [challenge/p824](challenge/p824/) | the search in three trees: specification, security plan, reference, programs, and the Lean files that compile (definitions, counts and correctness, budgets, the three machine theorems, two of ten security groups). **Unfinished.** | 2,822 B | PARTIAL BUILD, PAPER |
| [challenge/p826](challenge/p826/) | the subtree search with fixed addresses, on paper | 2,826 B | PAPER |
| [archive/carry1](archive/carry1/) | a carry plan toward 2,874 bytes, partly built | 2,874 B | PARTIAL BUILD |
| [challenge/radical](challenge/radical/) | design studies and refutations | | PAPER |
| [frontier](frontier/) | a size-bounded Merkle opening selected by rank | | LOCAL |
| [proposal/mixed-layers](proposal/mixed-layers/) | a stateless design for the proposal's draft, lower on every cost; implemented and measured in [impl/](proposal/mixed-layers/impl/) | 5,131 B | PAPER; LOCAL (impl/) |
| [proposal/shared-certificate](proposal/shared-certificate/) | one top certificate for several signatures of one key; nine test signatures from an independent implementation, accepted by the draft's reference code | 704 B per added input | LOCAL |
| [proposal/coverage-accounting](proposal/coverage-accounting/) | the few-time term as a sum over visit counts of a signing policy's visit law times a scheme's coverage curve; the curves of five few-time schemes; three draft proofs, not machine-checked and not read outside | | PAPER |
| [Post-tripwire spend study](proposal/background/post-tripwire-spend/) | one owner sweeps twenty eligible inputs into one P2MR output after the ECC leaf is disabled | 30,209 vB with a draft stateless signature per input; 2,668 to 4,039 vB with one per sweep | PAPER |
| [Spend affordability study](proposal/background/spend-affordability/) | one later spend of a SHRINCS output priced on 60 days of fees against the amounts of every unspent output at block 978,959 | 11.37 to 23.92% of outputs within a 1% fee at 5,777 B; 23.92 to 28.68% at a hypothetical 1,500 B | PAPER |
| the other folders under [archive](archive/) | earlier encodings (fixed sums, packed and windowed wires, pads, matched fields), from 5,232 bytes down | | mostly LOCAL; each has its status in [the archive index](archive/README.md) |

The unfinished 2,822-byte design contains proofs marked as skeletons (statements with the proof omitted) under
`challenge/p824/skel/` and uncompiled drafts under `challenge/p824/lanes/`. They are labelled; do not mistake them for
finished proofs. The files under `challenge/p824/lean2822/` are the ones that compiled.

## Reusing the pieces

### The ranking decoder

The ranking decoder does not depend on the tree it was first built on: the counting and ranking modules, the decoder
routine and its machine proof were carried onto three different trees by us and onto others by other teams.
Start from [challenge/p844f](challenge/p844f/), the last and smallest version. Its parts:

| Part | File |
|---|---|
| Counting and ranking of fixed-sum digit tuples, proved generically in the radix, the two half lengths and the sum | [F5d/DenseRank.lean](challenge/p844f/submission/ShrincsGolfCandidate/F5d/DenseRank.lean) |
| The lemmas the routine's table search uses, and fast evaluation for test vectors | [F5d/DenseRankSteps.lean](challenge/p844f/submission/ShrincsGolfCandidate/F5d/DenseRankSteps.lean) |
| Label widths and the gate inequality on the accepted range | [F5d/DenseGate.lean](challenge/p844f/submission/ShrincsGolfCandidate/F5d/DenseGate.lean) |
| The decoder's arithmetic and the count of accepted digests per label | [F5d/DenseFiber.lean](challenge/p844f/submission/ShrincsGolfCandidate/F5d/DenseFiber.lean) |
| The tables as they sit in machine memory | [F5d/DenseAt.lean](challenge/p844f/submission/ShrincsGolfCandidate/F5d/DenseAt.lean) |
| Machine proof of the routine `dense_eval`, block by block, with step and cycle bounds | [F5d/DenseEvalProof.lean](challenge/p844f/submission/ShrincsGolfCandidate/F5d/DenseEvalProof.lean) |
| The routine's specification as the rest of the certificate uses it (`denseEval_spec`) | [Machine/WotsEvalProof.lean](challenge/p844f/submission/ShrincsGolfCandidate/F5_2871/Machine/WotsEvalProof.lean) |
| Reference decoder in Python | [tools/dense_ref.py](challenge/p844f/tools/dense_ref.py) |
| Table folding, and its check against the reference | [tools/fold_images.py](challenge/p844f/tools/fold_images.py), [tools/test_fold.py](challenge/p844f/tools/test_fold.py) |
| The folded routine in RISC-V assembly, as written for the 2,848-byte images | [f5d_dense.s](challenge/p848f/asm/src/f5d_dense.s) |
| Table generator and memory layout for those images | [tables.py](challenge/p848f/asm/tables.py), [LAYOUT.md](challenge/p848f/asm/LAYOUT.md) |

The file headers record what each port restated: the label widths (`denseP`), the gate and the fiber counts for
that tree's range of Merkle words (`DenseGate`, `DenseFiber`), the four literals of `splitLo_values` in
`DenseRankSteps`, which follow the target sums, and the generated memory layout that `DenseAt` reads. `DenseRank` is
proved generically, with the four layers as instances; it enumerates no tuple and has the kernel evaluate no table.

The same decoder on each tree it was built on:

| Tree | Folder | Level |
|---|---|---|
| the 2,871-byte tree, where it was first built | [challenge/f5](challenge/f5/), with the specification [SPEC.md](challenge/f5/SPEC.md) | CERTIFIED |
| the 2,854-byte leader | [challenge/p852](challenge/p852/) | VERIFIED |
| the radix-155 tree | [challenge/p851](challenge/p851/) | VERIFIED |
| the 2,849-byte tree | [challenge/p848](challenge/p848/); folded tables in [challenge/p848f](challenge/p848f/) | VERIFIED; CERTIFIED |
| another team's port of these files, with our folded tables | [challenge/p844f](challenge/p844f/) | VERIFIED |

In `f5`, `p852`, `p851`, `p848` and `p848f` the assembly is under `asm/` (the routine is `asm/src/f5d_dense.s`) and
the proofs under `lean/`; the first four also keep per-module build notes in their `NOTES-*.md` files.
[NOTICE.md](NOTICE.md) names the submission each folder builds on.

### The subtree search

It applies to any Merkle tree with unused leaves whose two half-roots are both available to the verifier, one
computed and one transmitted.

| Part | File |
|---|---|
| The contract for three sites: scheme, search, failure, exact constants | [z1/SPEC.md](challenge/p824/z1/SPEC.md), [constants.json](challenge/p824/z1/constants.json) |
| Executable reference scheme and the audit that regenerates the constants | [z1/reference.py](challenge/p824/z1/reference.py), [z1/audit.py](challenge/p824/z1/audit.py) |
| The security argument (a proof plan with rational witnesses, not a compiled proof) | [z2/SECURITY.md](challenge/p824/z2/SECURITY.md) |
| RISC-V programs, reference and tests for three sites | [machine-sv/](challenge/p824/machine-sv/), described in [MACHINE.md](challenge/p824/machine-sv/MACHINE.md) |
| One site, with a full certificate: the construction | [p831/COMMON.md](challenge/p831/COMMON.md) |
| One site: the search routine in assembly | [p831/machine/search.S](challenge/p831/machine/search.S) |
| One site: reference implementation and test vectors | [p831/ref/](challenge/p831/ref/) |
| One site: the Lean certificate | [p831/lean/](challenge/p831/lean/), build record in [release/NOTE.md](challenge/p831/release/NOTE.md) |
| The 2,826-byte design on paper | [challenge/p826](challenge/p826/) |

### Continuing the 2,822-byte design

Start with [challenge/p824/README.md](challenge/p824/README.md) and
[COMMON-2822.md](challenge/p824/COMMON-2822.md). Then:

| What | Where |
|---|---|
| The Lean files that compiled (no omitted proof among them) | [lean2822/](challenge/p824/lean2822/) |
| Statements with the proof omitted, each listed with its security group | [skel/](challenge/p824/skel/), list in [skel/FILES.txt](challenge/p824/skel/FILES.txt) |
| Uncompiled drafts | [lanes/](challenge/p824/lanes/) |
| Per-module notes: what each module needs, exports and assumes | [notes/](challenge/p824/notes/) |
| Independent audits of the row | [s1/](challenge/p824/s1/), [t1/](challenge/p824/t1/) |

Compiled: definitions, counts and correctness, budgets, and the three machine theorems (`Machine/KeygenProof`,
`Machine/SignProof`, `Machine/VerifyProof`). Of the security chain, the groups marked `sec2` and `sec3` in
`skel/FILES.txt` compiled; `sec4` to `sec10` and the final assembly are unfinished.

### The floor and the negative results

Standalone Python 3 (standard library). Each report names its scripts and their expected output.

| Question | Answer | Report | Rerun |
|---|---|---|---|
| How small can this design family get? | 2,820 bytes; 2,815 with unlimited searches | [k3/REPORT.md](challenge/p824/k3/REPORT.md) | [k3/RUNS.md](challenge/p824/k3/RUNS.md) |
| Can a forest round be removed by parity constraints on the route (2,774 bytes on the wire)? | No: coverage alone exceeds 4.32 times the allowance | [k1/NOTE-2774.md](challenge/p824/k1/NOTE-2774.md), [k1/REPORT-2.md](challenge/p824/k1/REPORT-2.md) | [k1/MOMENTS-2.md](challenge/p824/k1/MOMENTS-2.md) |
| Can a wider node radix make room? | No: all 19 moduli fail; the first chain step's radix sets the bound | [k1/REPORT.md](challenge/p824/k1/REPORT.md) | [kill_test.py](challenge/p824/k1/kill_test.py) |
| Can 16 seed trees with a message-selected frontier replace the forest (2,799 bytes or less)? | No: two earlier openings already cover more than 2^-76.226, against a threshold of 2^-105.3473 | [k3/FRONTIER.md](challenge/p824/k3/FRONTIER.md), [k3/REPORT-FRONTIER.md](challenge/p824/k3/REPORT-FRONTIER.md) | [k3/FRONTIER-RUNS.md](challenge/p824/k3/FRONTIER-RUNS.md) |

Some reports quote their commands with a `work/` prefix; the scripts sit beside the report (see
[KNOWN-ISSUES.md](KNOWN-ISSUES.md)). Earlier design studies and refutations are in
[challenge/radical](challenge/radical/).

### A size-bounded Merkle opening

[frontier/](frontier/) is self-contained: [frontier.py](frontier/frontier.py) counts the openings and unpacks
ranks, [opening.py](frontier/opening.py) opens and verifies and reproduces [vector.json](frontier/vector.json), and
[check.py](frontier/check.py) is an independent exhaustive check on small cases.

## Repository layout

| Path | Contents |
|---|---|
| [challenge/](challenge/) | the 10 current directions, one folder each; [challenge/README.md](challenge/README.md) indexes these and the archive |
| [archive/](archive/) | the 29 earlier directions, superseded and kept in full; index in [archive/README.md](archive/README.md) |
| [proposal/](proposal/) | research for the Bitcoin proposal: two size reductions with their implementation and checks, the studies behind them, and cost studies of signing and of spending after the tripwire |
| [frontier/](frontier/) | the Merkle opening study above |
| [NOTICE.md](NOTICE.md) | what this work builds on, entry by entry |
| [KNOWN-ISSUES.md](KNOWN-ISSUES.md) | points in the documents not to take at face value |
| [sources.lock.json](sources.lock.json) | pinned revisions of the external sources the work refers to |
| [sync_formal_math.py](sync_formal_math.py), `upstream/` | restores one pinned source under `upstream/`, which is otherwise empty and not committed |

## Building the Lean parts

The Lean files are overlays on the organizer's project: each entry replaces `submission/` in a checkout of
[Layr-Labs/shrincs.golf](https://github.com/Layr-Labs/shrincs.golf) at the commit its note names, and builds with
that project's toolchain (Lean 4.33.1). The organizer's trees are not copied here. A full build needs about 24 GiB of
memory and one to three hours.

## Known issues

See [KNOWN-ISSUES.md](KNOWN-ISSUES.md): inconsistencies and open points found in the documents themselves, listed
instead of silently edited. The index of all research directions is [challenge/README.md](challenge/README.md).

## Licence and attribution

Apache License 2.0 ([LICENSE](LICENSE)). This work builds on the challenge's project and on entries by other
participants, all under the same licence; see [NOTICE.md](NOTICE.md).
To cite this work, use [CITATION.cff](CITATION.cff), or the "Cite this repository" button on GitHub.

## Authors

F&F

Parts of this work were written with AI models (Claude by Anthropic; GPT by OpenAI) under human direction. Every Lean
proof stated as VERIFIED or CERTIFIED was checked by the Lean kernel in a clean build.
