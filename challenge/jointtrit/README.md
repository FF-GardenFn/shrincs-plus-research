# JointTrit · from the public 2,935-byte ternary construction

**Question.** Can the five search windows and 140 node trits of the 2,935-byte ternary construction fit in one fewer byte?

**Approach.** JointTrit packs the trits as one base-three integer and encodes the message window jointly with the four WOTS window groups.

**Result.** The complete programs produced two 2,934-byte signatures. The replay compared the public hash queries with the reference.

**Status.** LOCAL, unfinished.

This candidate keeps the public BGS and WOTS hash framing, the private seed derivation, and five eight-trial searches of the promoted scheme. A node still contains 127 low bits and one trit. The new WOTS bases are (55, 44, 67, 46), its digit sums (670, 534, 784, 587); the four chain counts and tree heights do not change. The [codec](wire.py) turns a representable 2,935-byte expanded signature into exactly 2,934 bytes. There is no official score.

There are 140 trits. Combine the parent’s three 40-trit integers and one 20-trit integer into one base-three integer below 3¹⁴⁰. It takes 222 bits: the original 140 carrier bits plus 82 trailer bits. The remaining 94 trailer bits encode the full five window groups; the public verifier does not need to know their successful offsets before verification.

Split each WOTS group by a fixed public radix (9229,11628,11942,8001) into a high part and remainder. Let s be the sum of the four highs. If s exceeds 60, the signer withholds the result. Otherwise the message group is below both 2²² and 30,377 × (148 − s). This last condition is what gains space: the longest message and WOTS searches need not be represented together. Rank by s, then by the four-coordinate colex rank within s, then the message group, then the four remainders. The wire rejects integers outside the representation and recovered groups outside an original counter width. All 176 trailer bits are accounted for.

For a fixed key, freeze the non-grinding hash domains. For any fixed public message and tree path, the five search frames now refer to disjoint domains. A high unit represents at least three half-lives at that site. A four-layer overflow has 41,664 minimal witnesses of total 61; union over fewer than 2³⁷ tree paths. For a joint overflow with WOTS high sum s ≤ 60, use the actual four highs as the witness and at least 148 − s message units. There are only 635,376 four-tuples of sum at most 60. Each of the five-part witness tuples costs at least 444 half-lives. Even unioning over **both** 2²⁵⁶ messages and 2³⁷ paths works here; no independence of the selected path from the message digest is assumed. Add the five original counter exhaustion terms. The arithmetic is separate from proving this reasoning in the organizer’s oracle game, defining the withheld signing log, and certifying the real programs.


Run `python3 -B jointtrit/screen.py --receipt jointtrit/screen.json` from the challenge directory. The [fresh kernel receipt](screen.json) checks 33 declarations, including the exact counter-domain size 19,789,889,803,029,858,327,920,907,264, five half-lives, the two overflow terms, the 2,406-compression arithmetic, and the conservative signing moment 65,444.794 < 65,536. The combined probability bound, conditional on those fixed-frame product bounds, is 0.26593 × 2⁻¹²⁸. The profile's deterministic signing component is 3,433,852 without the SeedStream optimization. The scorer has not verified this design.


The [complete RV64IM images](images/manifest.json) use 13,284 code and data bytes. The [builder](build.py) changes only the radix, two power limits and target in the two middle layers, and the final layer’s target (individual multiword literals are checked against #269), replaces the success HALT or verifier entry with a short call, and appends the [freestanding codec](adapter.c). The key generator is byte-identical to #269. The wire translator uses only public counter groups and trits. The independent [public verifier](reference.py) derives the groups and trits straight from the compact wire.

Run `python3 -B jointtrit/replay.py` in the challenge directory to rebuild the exact images and compare the [two saved SHA-256 signatures](vectors/receipt.json), all public query frames, the expanded core, 11 rejection cases and two diagnostic all-last cases. `--write-vectors` explicitly regenerates the files. The byte size is measured; the official checker has not certified this candidate. Its security transfer, full signing bounds and resource bound on all machine paths remain open.
