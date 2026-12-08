# FixedSum29 reference scheme

**Question.** How can a 128-bit root select WOTS digits with a fixed verification cost?

**Approach.** The reference ranks and unranks fixed-sum tuples of 29 base-25 digits. It combines the resulting WOTS openings with the forest and hypertree authentication paths and counts the hash compressions.

**Result.** The parameters specify a 5,232-byte signature. The digit sum of 337 fixes the chain contribution at each of five hypertree layers.

**Status.** LOCAL.

`params.py` defines the parameters, counts, rank and inverse. `reference.py` specifies key generation, signing, public verification and the hash frames used for vectors.
