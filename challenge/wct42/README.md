# WCT5-H42: ranking the six counter high parts

**Question.** Can six bounded counter fields in the 3,453-byte signature be packed into one fewer byte?

**Approach.** The wire keeps 20 low bits of each counter and encodes their high parts in mixed radix. The adapters reject unrepresentable tuples and expand accepted compact signatures for the original verifier.

**Result.** The 1,031,744 permitted high-part tuples fit in 20 bits. Two public fixtures produced 3,452-byte signatures.

**Status.** LOCAL, unfinished.

`wire.py` specifies the encoding, `reference.py` checks the scheme, and `images/` and `vectors/` contain the programs and replay evidence. `evidence/kernel.json` records the wire and arithmetic proofs; `evidence/checker.json` records the checker outcome.
