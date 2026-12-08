# Tail9: sibling agreement without a top-tree cache

**Question.** Can the top-sibling agreement technique shorten signatures in a family whose signer does not build a top-tree cache?

**Approach.** The proposed programs build five subtrees, search the right spine for a matching field and reconstruct the last sibling before the root hash. The feasibility study compares the field sizes and budgets of three parents.

**Result.** For #414, the 2,881-byte design fits the stated budgets at 2,362 blocks against a limit of 2,363. The #405 variant exceeds its block limit, and the eight-bit #425 variant exceeds its key-generation moment bound.

**Status.** PAPER, unfinished.

`SPEC.md` gives the design by parent and `maps/feasibility-on-414-and-883.md` records the arithmetic and open proof obligations. `lean/` and `tools/port.py` contain the porting sources; the 2,886-byte claim in `lean/Solution.lean` is for the preceding design.
