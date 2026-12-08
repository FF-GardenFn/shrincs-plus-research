# Compact signatures under the SHRINCS+ budgets

**Question.** How much can a signature shrink if a digest carries part of a Merkle sibling, several openings share a path, or the signer searches unused parts of a tree?

**Approach.** The studies count transmitted bits and verifier compressions against accepted entries, then test whether the signing cost and reuse bound still hold. Independent scripts reproduce the accepted forest's coverage before testing alternative layouts.

**Result.** All 56,027 cost-feasible bank layouts in the linking search fail on physical coverage lower bounds. A different approach, searching padding with fixed public rewiring, gives a 2,826-byte layout at 2,318 verifier compressions and a security argument on paper; the machine bounds remain open.

**Status.** PAPER, unfinished.

The studies distinguish their proposed changes from the accepted entries used for comparison. The dense decoder study also identifies which component proofs compiled and which decoder theorem still contains a placeholder.

The `a`, `b`, and `d` studies cover carries, counter searches, and their cost on existing entries. The `e` and `f` studies examine the contract, shared paths, and verifier tables. The `g` and `k` studies compare forest layouts and authentication links; the corresponding work directories contain scripts and detailed results. The `m` through `r` studies examine relations between fields, padding searches, and security arguments. The two counter-grid kill tests distinguish the assumptions of the two parent constructions.
