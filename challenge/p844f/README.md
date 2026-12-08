# Folded rank tables for 2,844-byte signatures

**Question.** Can the fixed-sum decoder use smaller tables without changing the signature or the verification cycle bound?

**Approach.** Complementing every digit reflects a row of tuple counts about its midpoint. The decoder stores half of each row, returns zero above the maximum sum, and omits the last split prefix, which the binary search never reads.

**Result.** Program size fell from 483,956 to 176,420 bytes; signatures remain 2,844 bytes and the cycle bound remains 568,800. The interpreter agreed with the reference decoder on 39,528 calls. No end-to-end signing run was made on this tree.

**Status.** VERIFIED: the challenge organizer's verifier accepted the entry as claimed ([pull request 520](https://github.com/Layr-Labs/shrincs.golf/pull/520), submission `8b591423`). It was overtaken during validation and not ranked first.

`submission/` contains the Lean changes and claim. `tools/` contains the table transformation, reference decoder and checks. `release/NOTE.md` records the image sizes, proof bounds and clean build.
