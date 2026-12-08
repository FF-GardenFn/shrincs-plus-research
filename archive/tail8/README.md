# Tail8: an eight-bit agreement on the top siblings

**Question.** Can the 2,887-byte #403 signature lose its final byte even though it has no pad bit?

**Approach.** Key generation and signing search for agreement on node bits 88 to 95. The verifier copies those eight bits from the computed root child, using the same search and frame order as Tail7.

**Result.** The signature occupies 2,886 bytes. Across 261 verifier tests the maxima were 2,367 blocks and 519,136 cycles; the release claim gives a bound of 577,200 cycles.

**Status.** CERTIFIED: our own build of the full certificate; never submitted. Superseded.

`SPEC.md` compares the parameters with Tail7. `asm/` contains the images, interpreter and tests. `lean/Solution.lean` exports the certificate, `release/` records the claim and manifest, and `tools/port.py` ports the overlay.
