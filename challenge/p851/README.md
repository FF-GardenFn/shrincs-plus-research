# Ranked layer digests for 2,851-byte signatures

**Question.** Can fixed-sum ranking remove one byte from the radix-155 construction while staying within the lower compression allowance?

**Approach.** Each layer carries a 15-bit label and selects its digit tuple by rank. The layer-1 target sum increases from 507 to 508, saving one verifier chain step.

**Result.** The signature fell from 2,852 to 2,851 bytes. Verification takes at most 2,338 compressions against a 570,200-cycle bound; the three programs occupy 491,472 bytes. The release note records a clean build and image tests.

**Status.** VERIFIED: the challenge organizer's verifier accepted the entry as claimed ([pull request 495](https://github.com/Layr-Labs/shrincs.golf/pull/495), submission `c25fe452`). It was overtaken during validation and not ranked first.

`asm/` contains the decoder, rank tables and image tests; `asm/LAYOUT.md` describes their layout. `lean/` and the build notes document the proof changes. `claim.json` and `release/NOTE.md` give the parameters, sizes and checks.
