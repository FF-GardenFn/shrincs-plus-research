# WCT5: a 3,598-byte signature

**Question.** Can the 3,599-byte WCT5 signature lose one byte without adding a hash query?

**Approach.** The encoder moves a bit into an unused position and relocates the tail byte. The verifier reverses the packing and uses the original core.

**Result.** Two independent complete signings agreed at 3,598 bytes. Local wire and adapter proofs cover the representation change; the transfer to the complete machine runs remains open.

**Status.** LOCAL, unfinished.

`codec.py` and `reference.py` define the compact wire and reference scheme. `images/` and `vectors/` contain the programs and fixtures. `OBLIGATIONS.md` maps the Lean modules and receipts in `evidence/` to the eight certificate fields.
