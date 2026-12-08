# FixedSum29 public test vectors

**Question.** Do key generation, signing and verification agree on reproducible synthetic inputs?

**Approach.** One fixture uses incrementing bytes; the other derives its key and message from fixed tags. The generator verifies each signature and records its digest, hash calls and compressions.

**Result.** Both signatures are 5,232 bytes. Each vector records 1,873 hash calls and 1,911 compressions for verification.

**Status.** LOCAL.

`generate.py` recreates the two fixtures. `ascending.json` and `tagged.json` record the inputs and counts; `ascending.sig` and `tagged.sig` contain the signature bytes.
