# FixedSum29 proof obligations and checked modules

**Question.** Which parts of the 5,232-byte FixedSum29 construction have proofs, and what is still needed for a challenge certificate?

**Approach.** The Lean modules connect the physical decoder tables to the digit specification and prove correctness for ordered paths, chains, and the abstract signer and verifier. Separate checks cover the decoder's machine instructions and the arithmetic of the proposed security charges.

**Result.** Every honest signature in the algebraic model verifies and has exactly 5,232 node bytes. The symbolic checks cover all 53 decoder instructions under local assumptions; full machine refinement and security for the actual oracle remain open.

**Status.** PARTIAL BUILD, unfinished.

`OBLIGATIONS.md` lists the evidence and missing proof for each certificate field. `Table.lean` and `TableCodec.lean` connect the stored words to the decoder; `Scheme.lean` and `Shape.lean` establish honest verification and size. `check_leaves.py` lists the checked modules and theorems, and `rv_digit_blocks.py` checks the decoder blocks.
