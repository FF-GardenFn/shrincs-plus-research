# Ranked layer digests for 2,848-byte signatures

**Question.** Can the four layer digests carry enough additional sibling bits to remove one byte from the 2,849-byte signature?

**Approach.** The decoder reads a digest as one integer and splits an accepted value into a label and the rank of a fixed-sum digit tuple. Label widths of 14, 15, 15 and 14 bits let the verifier recover eight more sibling bits while preserving the base's tail and target sums.

**Result.** The signature is 2,848 bytes. The verifier uses at most 2,336 compressions, and the three programs occupy 472,180 bytes with unfolded rank tables. The release note records a clean build and interpreter checks.

**Status.** VERIFIED: the challenge organizer's verifier accepted the entry as claimed ([pull request 508](https://github.com/Layr-Labs/shrincs.golf/pull/508), submission `ad1dcfa8`). It was overtaken during validation and not ranked first.

`lean/` contains the decoder, codec and machine proofs. `asm/` contains the images, table generators and reference checks; `asm/LAYOUT.md` describes the memory layout. The build notes document individual modules, and `release/NOTE.md` gives the complete entry's bounds and checks.
