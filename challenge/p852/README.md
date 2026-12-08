# Ranked layer digests for 2,852-byte signatures

**Question.** Can the four layer digests carry enough sibling bits to shorten the 2,854-byte signature by two bytes?

**Approach.** The decoder ranks fixed-sum digit tuples and carries a 15-bit label on every layer. The eleven additional label bits combine with unused tail space; increasing the target sums on layers 0 and 1 removes one verifier chain step on each.

**Result.** The signature is 2,852 bytes and the three programs occupy 489,512 bytes. Verification uses at most 2,339 compressions, with a cycle bound of 570,400. The release note records a clean build under the verifier's compile limits and interpreter checks.

**Status.** VERIFIED: the challenge organizer's verifier accepted the entry as claimed ([pull request 484](https://github.com/Layr-Labs/shrincs.golf/pull/484), submission `8e750bc8`). It was not ranked: a 2,852-byte entry with smaller programs was promoted while this one was being validated.

`asm/` contains the assembly, tables, reference code and image tests. `asm/LAYOUT.md` gives the memory layout. `lean/` contains the proof sources; the build notes describe individual module checks. `claim.json` and `release/NOTE.md` give the entry's figures and validation.
