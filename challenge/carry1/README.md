# Carry1: four layer digits for one authenticated node

**Question.** Can four WOTS digests carry digits of the top sibling already used by the message gate?

**Approach.** The signer targets a digit of that sibling at each layer and sends each successful counter in full. The verifier decodes the four digits, checks the recomposed node and uses it in the top climb.

**Result.** The base wire uses 2,874 bytes; the verifier proof bounds it at 2,352 blocks and 554,903 cycles. Seven additional agreed bits give a 2,873-byte ideal wire; the swap-table proof for that variant did not build.

**Status.** PARTIAL BUILD, unfinished; superseded by the merged 2,871-byte design.

`SPEC.md` defines the variants. `asm/` contains the images, tests and layout; `main/` contains the integrated Lean modules and their build notes. `lean/` holds the ranking and binding modules, `exp-threshold/` the disclosure experiment, and `attic/` the retired gate algebra.
