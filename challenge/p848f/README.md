# Folded rank tables for 2,848-byte signatures

**Question.** How much of the 2,848-byte design's program size comes from redundant rank-table entries?

**Approach.** The decoder uses reflection of fixed-sum tuple counts to read a folded row, and omits split prefixes that cannot be queried. The denser layer labels and the wire encoding remain unchanged.

**Result.** The folded tables occupy 79,488 bytes in each signing and verification image. Total program size fell from 472,180 to 175,492 bytes for the same 2,848-byte signature, 2,336-compression limit and 569,600-cycle bound.

**Status.** CERTIFIED: our own clean build of the full certificate; never submitted. Superseded by the 2,844-byte entry, which carries the same folded tables.

`asm/LAYOUT.md` describes the folded tables and image offsets, and `asm/` includes the assembly, reference model and checks. `lean/` contains the proofs; `claim.json` records the entry's figures. `release/NOTE.md` records the clean build and explains which unfolded submission this entry supersedes.
