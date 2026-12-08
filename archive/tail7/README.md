# Tail7: a 2,887-byte signature

**Question.** Can seven bits omitted from the final Merkle sibling be recovered from the other child of the top root?

**Approach.** Key generation and signing search a pad-only subtree until the two root children agree on bits 99 to 105. The verifier copies those bits before the final root hash.

**Result.** Dropping seven agreed bits and one pad bit gives 2,887 bytes. Across 261 verifier tests the maxima were 2,367 blocks and 513,822 cycles; the release claim gives a bound of 577,400 cycles.

**Status.** CERTIFIED: our own build of the full certificate, and the organizer's unchanged verifier, run privately on our own host, accepted the exact files; never submitted. Superseded.

`SPEC.md` defines the search and `SECURITY-ROUTE.md` describes the reduction. `asm/` contains the programs and tests, `maps/` the parent proof maps, and `attic/` an earlier reduction. `lean/Solution.lean` exports the certificate; `release/` contains the claim and file manifest.
