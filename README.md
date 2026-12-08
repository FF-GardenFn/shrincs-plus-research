# SHRINCS+ signature-size research

> When progress is stuck along one presentation, exchange the generator. The same object is presented a second time,
> along a different direction through the same point. Along the old direction the obstacle is never transverse and
> counts with multiplicity q. Along the new one it is transverse and counts once.
>
> F&F

Working material from five days (December 3 to 7, 2026) on the public SHRINCS+ signature-size challenge
([Layr-Labs/shrincs.golf](https://github.com/Layr-Labs/shrincs.golf)): stateless hash-based signatures whose
correctness and security are certified by a Lean 4 proof about the exact RISC-V programs that sign and verify.

It is published so that anyone working on hash-based, quantum-resistant signatures for Bitcoin or elsewhere can
reuse it, check it, and take it further. We stopped; please continue.

**Read this first.** This is research material from a contest, not a product. Nothing here has had a security audit.
Only the four entries marked VERIFIED below were checked by the challenge organizer; everything else is our own work at
the stated level of evidence and may contain errors. Nothing here is endorsed by the organizer, by Blockstream, or by
anyone else.

## What is new here

1. **Dense layer labels (a ranking decoder).** Fixed-sum Winternitz signing normally draws digests until one has the
   right digit sum, or carries a checksum. Here the digest is read as one number, accepted if it falls in a range, and
   converted directly into a digit tuple of the right sum by exact counting, with a small label carried in a tree
   sibling. No rejection loop, no checksum. In the four verified entries; adopted and credited by later leaders of the
   challenge.
2. **Folded count tables.** The decoder's tables are symmetric and mostly zero above a diagonal; storing half rows cut
   one entry's programs from 483,956 to 176,420 bytes with every proof intact.
3. **The subtree search (first published here).** Every tree of the hypertree has leaves that are never used. Replace
   the label of such an unused subtree, as input to its parent, by the label XOR t for the first t that makes the two
   half-roots agree on a residue. The signature omits the residue and the verifier restores it from the half it
   computes. No counter is sent: the search's choice is absorbed by a value that already travels at full width. Worth
   one byte per site; three sites in the 2,822-byte design.
4. **Two prices for one signature bit.** In this design family, saving a bit by fewer chains and more grinding costs
   the signer about 45,000 hash blocks; saving it by the subtree search costs about 100. The cheap side is limited
   by the number of sites: agreements stacked on one root path multiply their moduli.
5. **A floor for the design family.** With chain counts, caps, sums, radices and packing all free, and the forest,
   tree populations, salt and gate as in the reference row: at least 2,820 bytes under the published security
   accounting, 2,815 even if each search is given the whole signing or key generation budget
   ([study and scripts](challenge/p824/k3/REPORT.md)).
6. **Negative results, with scripts.** Three structural ideas tested to a definite no: removing a forest round with
   parity constraints on the route; widening a radix to make room; replacing the forest by seed trees with a
   message-selected frontier (one earlier opening supplies nothing new, two openings each supply half the tree).
   See [challenge/p824/k1](challenge/p824/k1/) and [challenge/p824/k3](challenge/p824/k3/).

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
| [challenge/p852](challenge/p852/) | dense labels on the 2,854-byte leader (pull request 484) | 2,852 B | VERIFIED |
| [challenge/p851](challenge/p851/) | the same on a second tree (pull request 495) | 2,851 B | VERIFIED |
| [challenge/p848](challenge/p848/) | the same on a third tree (pull request 508) | 2,848 B | VERIFIED |
| [challenge/p844f](challenge/p844f/) | folded tables (pull request 520) | 2,844 B | VERIFIED |
| [challenge/p831](challenge/p831/) | the subtree search in the top tree | 2,831 B | CERTIFIED |
| [challenge/f5](challenge/f5/) | dense labels on the 2,871-byte tree | 2,870 B | CERTIFIED |
| [challenge/tail8](challenge/tail8/), [challenge/tail7](challenge/tail7/) | earlier one-byte steps | 2,886 B, 2,887 B | CERTIFIED |
| [challenge/p824](challenge/p824/) | the search in three trees: specification, security plan, reference, programs, and the Lean files that compile (definitions, counts and correctness, budgets, the three machine theorems, two of ten security groups). **Unfinished.** | 2,822 B | PARTIAL BUILD, PAPER |
| [challenge/carry1](challenge/carry1/) | a carry plan toward 2,874 bytes, partly built | 2,874 B | PARTIAL BUILD |
| [challenge/radical](challenge/radical/) | design studies and refutations | | PAPER |
| [frontier](frontier/) | a size-bounded Merkle opening selected by rank | | LOCAL |
| the other folders under [challenge](challenge/) | earlier encodings (fixed sums, packed and windowed wires, pads, matched fields), from 5,232 down to 2,886 bytes | | LOCAL, partly kernel-checked |

The unfinished 2,822-byte design contains proofs marked as skeletons (statements with the proof omitted) under
`challenge/p824/skel/` and uncompiled drafts under `challenge/p824/lanes/`. They are labelled; do not mistake them for
finished proofs. The files under `challenge/p824/lean2822/` are the ones that compiled.

## Reusing the pieces

- **The ranking decoder** does not depend on the tree it was first built on: the counting and ranking modules, the
  decoder routine and its machine proof were carried onto three different trees by us and onto others by other teams.
  Start from `challenge/p844f/`.
- **The subtree search** applies to any Merkle tree with unused leaves whose two half-roots are both available to the
  verifier, one computed and one transmitted. The contract is `challenge/p824/z1/SPEC.md`; the security argument is
  `challenge/p824/z2/SECURITY.md`; a reference implementation and the RISC-V programs are under
  `challenge/p824/machine-sv/`.
- **The floor and the kill tests** are standalone Python 3 (standard library). Each report names its scripts and
  their expected output.

## Building the Lean parts

The Lean files are overlays on the organizer's project: each entry replaces `submission/` in a checkout of
[Layr-Labs/shrincs.golf](https://github.com/Layr-Labs/shrincs.golf) at the commit its note names, and builds with
that project's toolchain (Lean 4.33.1). The organizer's trees are not copied here. A full build needs about 24 GiB of
memory and one to three hours.

## What is not claimed

- No entry here leads the challenge. Four were verified and none was ranked first: each time a smaller or leaner
  entry was promoted while ours was being validated.
- The 2,822-byte design is not a certificate. Its security chain is not finished.
- The floor is a statement about one design family under one security accounting, not about every stateless
  hash-based signature.
- The kill tests show that specific designs fail a specific accounting. They are not attacks.

## Known issues

See [KNOWN-ISSUES.md](KNOWN-ISSUES.md): inconsistencies and open points found in the documents themselves, listed
instead of silently edited. The index of all research directions is [challenge/README.md](challenge/README.md).

## Licence and attribution

Apache License 2.0 ([LICENSE](LICENSE)). This work builds on the challenge's project and on entries by other
participants, all under the same licence; see [NOTICE.md](NOTICE.md).

## Authors

F&F
