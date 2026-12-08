# F5: ranked WOTS digests at 2,870 bytes

**Question.** Can denser WOTS labels omit more bits of the four sibling leaves while preserving the acceptance bound used for completeness?

**Approach.** The decoder ranks valid fixed-sum digit tuples. Each target label has the same number of accepted words as in the 2,871-byte base; the signer and verifier use the rank tables to recover the digits.

**Result.** Nine more sibling bits can be omitted. The signatures are 2,870 bytes, with a verifier bound of 574,000 cycles and 2,349 compressions; the full certificate built locally.

**Status.** CERTIFIED: our own build of the full certificate; never submitted. Superseded by the 2,852-byte entry on a later tree.

`SPEC.md` defines the decoder and wire. `asm/` contains the image tools and tests, `lean/` the proof and certificate, and `pins/` the build inputs. `claim.json` and `release/NOTE.md` give the claim, measurements and scope of the checks.
