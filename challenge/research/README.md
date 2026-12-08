# Signature encodings, verifier costs, and security bounds

**Question.** Which size and cost reductions follow from the encoding, and which security bounds carry over to the actual signature scheme?

**Approach.** The studies compare digit counts, verifier listings, and the distribution of signing queries. For the Gate16 residue encoding, exact arithmetic bounds the first publicly decodable hit; a finite-tape counting lemma is checked in Lean.

**Result.** Under the frozen Gate16 assumptions, the residue encoding needs at least 23,109 bits for a 23,104-bit target, even without a signer-fuel limit. For FixedSum29, two concentration arguments bound coverage on an independent tape; the connection to the actual shared oracle remains open.

**Status.** LOCAL, unfinished.

`RESIDUE-365.md`, `Residue.lean`, and the residue scripts and receipts cover counter selection. `SECURITY-ACCOUNTING.md`, `occupancy.py`, and `rare_tape.py` give the coverage calculations and their assumptions. The four `ASTRA-*.md` studies examine the encoding, the packed construction, the verifier listings, and the proposed security reduction. The remaining scripts check costs, allocations, wire sizes, and residue counts.
