# Fixed-address padding search

**Question.** How much can a signature shrink if key generation and signing search unused subtrees for matching half-root bits? What does a search on both sides of a tree gain over a search on the right alone?

**Approach.** The specification compares a two-sided design with a right-only design and a top-tree pilot. It prices search trials, cached paths and signature retries against the signing and key-generation moment limits.

**Result.** The 2,826-byte design has paper bounds of 2,318 verifier blocks and a signing moment of 63,403 against 65,536. The 2,828-byte design preserves ancestry and verifier indexing but leaves only 52 units of signing margin and requires caching. Neither full design has a certificate.

**Status.** PAPER.

`SPEC.md` gives the three parameter rows, wire formats, cost estimates, reference vectors and proof obligations.
