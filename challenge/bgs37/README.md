# BGS37: counter windows and compact counters

**Question.** Can the BGS signature be shortened while staying within the verifier’s compression allowance?

**Approach.** One screen keeps a 2,983-byte prefix and budgets extra window probes. The separate C14 construction packs the five counters of #190 and reduces the top WOTS sum from 578 to 577.

**Result.** The screen gives 2,996 bytes and a proposed ceiling of 2,452 blocks without a new image. C14 produced two 2,981-byte signatures; each verified with exactly 2,445 compressions.

**Status.** LOCAL, unfinished.

`screen.py`, `Feasible.lean` and `receipt.json` cover the arithmetic screen. `compact190/README.md` describes the C14 construction, image replay, component proofs and remaining obligations.
