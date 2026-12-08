# Lower-tree sibling agreement

**Question.** Can the top siblings of lower merged trees carry enough omitted bits to reach 2,885 bytes while removing a WOTS chain step?

**Approach.** The arithmetic check counts fixed-sum vectors, recalculates the counter and carry radices and tests each choice of early layer.

**Result.** The fields occupy exactly 23,080 bits with no pad, and the ideal verifier uses 2,366 blocks. Neither child ordering has been tested in an executable.

**Status.** PAPER, unfinished.

This construction has no key generator, signer, verifier, measured signature or security proof. The [2,886-byte executable](../match15/README.md) is a separate construction.

[gate.py](gate.py) recounts the permitted digit vectors independently, derives the retry/carry radices with rational arithmetic, and checks the two possible early-layer choices against the pinned official parent. Reproduce with `python3 -B loweragree/gate.py`. The source and result are pinned in [gate.json](gate.json).

Reduce just one of the early sums from 528 to 527; keep the 15-bit Match15 top. Each honest ideal WOTS verification consumes one single-block chain step per unit of digit sum. Using the parent's actual split, `443 + 542 + 543 + 419 + 419 = 2366` for layer zero; swapping the two early terms gives the same result. At 2,885 bytes that is exactly the whole verifier's compression ceiling. This proves a saving in the specified ideal algorithm, not an execution result for a modified image.

There are 3,485,591,626,626,358,376,064,091,949,276,320 valid vectors at 527. Use 496 low words per *fixed* vector and *fixed* target; carry radix 50,387 and packed carry-quotient radix 1,374. Counter radices become 768,369 for layer zero, or 803,295 for layer one. Both full mixed-radix products strictly require 1,184 bits and fit. The old acceptance cutoff must be **replaced**, even though it contains all of the new window: keeping it could admit extra aliases. The parent's early unranker is selected jointly for layers 0 and 1; a one-layer change requires splitting that selection.

For a concrete layout omit 3, 3 and 2 raw bits at lower Merkle slots 11, 20, 30, and 15 at top slot 39. The fields need exactly 23,080 bits: 1,184 mixed + 4,734 Merkle raw + 17,162 other raw. There is no byte padding. Retaining the parent's redundant one-bit pad gives 23,081 and fails. Keeping 15 top bits requires **eight** lower bits; the seven-bit alternative assumes a different top generator. With 160 collected labels and 32,768 right trials, a 16-bit label would exhaust with probability about 2^-115.56 even in the independent fresh model, already above the entire 2^-128 failure budget.

The remaining obligations are to test both child orderings with regenerated decoder tables, establish retry caps and costs for the counter-dependent lower WOTS secrets, and prove adaptive security. The finite arithmetic does not establish an executable 2,885-byte signature.
