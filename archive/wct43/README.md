# WCT5-H43: packing six counters into a smaller tail

**Question.** Can the 3,550-byte WCT5 signature lose a byte by bounding the jointly encoded counter high parts?

**Approach.** The encoding keeps the first 28,250 bits and the low 20 bits of each of six counters. It ranks the six high parts in mixed radix.

**Result.** The 3,818,880 representable high-part tuples fit in 22 bits. Two public fixtures produced 3,549-byte signatures.

**Status.** LOCAL, unfinished.

`wire.py` defines the codec and `reference.py` the reference check. `images/` and `vectors/` contain the images and fixtures. `evidence/kernel.json` records the component proofs and `evidence/checker.json` the checker outcome.
