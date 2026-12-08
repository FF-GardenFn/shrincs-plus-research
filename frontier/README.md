# A size-bounded Merkle opening selected by rank

**Question.** For 20 leaves selected from 1,024, how few sibling hashes suffice in the worst case if every one of 2¹²⁸ input indices must select a distinct opening?

**Approach.** Count the subsets at each proof size, then rank and unrank the smallest openings. A second counting algorithm checks the distribution, and the implementation encodes and verifies the openings.

**Result.** The minimum attainable worst-case count is **79** sibling hashes. With 16-byte secrets and 16-byte hashes, the fixed-length opening is **1,584 bytes**: 320 bytes of selected secrets and 1,264 for sibling hashes including any zero padding. An unrestricted 20-leaf subset can require 112 siblings, or **2,112 bytes** in this same encoding.

**Status.** LOCAL.

These are opening sizes, not Bitcoin signature sizes. The smaller figure comes from changing the family of allowed subsets. It is not free compression of the original family, a 128-bit unforgeability claim, or a comparison with the challenge’s best entry.

## Definition and exact limit

Use a full binary tree of height h with public root. Fix k leaves per opening, an index of b bits, and 16-byte node values. Both endpoints know the index, tree parameters and ordering. The opening contains the selected leaf secrets in ascending order followed by missing sibling hashes in bottom-up, left-to-right order. Any unused tail in the fixed-length encoding must be zero. The verifier derives the indices and rejects an incorrect root, wrong length or noncanonical tail. If the larger signature design must send an index, salt, tree path, domain separation data or seed, count those bytes in its own score.

Let N(h,k,a) be the number of k-subsets requiring exactly a sibling hashes in the canonical minimal multiproof. One unselected child of a nonempty node costs one sibling; two selected child subtrees cost none at that level. Partition at the root, multiply the two child counts and add over all splits of k and a. Empty selections contribute one empty shape with no siblings. For a single selected leaf at height zero the count is one. This counts each subset once; its total is the binomial coefficient C(2ʰ,k).

An injective codebook for b bits can fit below a cap c **if and only if** the cumulative count through c is at least 2ᵇ. Necessity is counting. For sufficiency, order strata by sibling count, then order each by left-hand leaf count, left-hand sibling count and finally the two child ranks. Division and remainder pick the unique two child ranks. The first 2ᵇ entries are an explicit codebook, with no salt search. This is a tight maximum-size result for this class of trees, openings and codebooks; it is not a lower bound on general signatures.

| Index width | Largest sibling count needed by any encoded index | Fixed bytes | What is being traded |
|---:|---:|---:|---|
| 138 | 100 | 1,920 | Retains the largest possible whole-bit index width for this tree, though not every 20-subset. |
| 137 | 96 | 1,856 | Halving the codebook reduces the cap by four siblings. |
| 128 | 79 | 1,584 | At cap 78 there are 259295412380054390152790043090489635584 choices, fewer than 2¹²⁸; at 79 there are 435430218109909405085479263380737028864, enough. |
| All 20-subsets | 112 | 2,112 | This family contains 547994376586478624307777948483062748869376 choices, more than 2¹³⁸. |

For the 128-bit row, the verifier calls the toy digest no more than 118 times for the Merkle work (20 leaf hashes, at most 20 + 79 − 1 internal hashes). This omits message-to-index derivation, unranking, tree selection, and a complete signature wrapper. The implementation uses SHA-256 truncation with explicit domain/position encodings, not the challenge hash instruction. Neither the digest count nor Python runtime is a measured RV64IM cycle figure.

## What we tested

Run `python3 -B check.py` and `python3 -B frontier.py` from this directory. [The reference](frontier.py) counts and unpacks ranks. [The opener and verifier](opening.py) exercise the bytes; `python3 -B opening.py` reproduces [vector.json](vector.json) from public test inputs. [The independent checker](check.py) enumerates 2,702 small subsets, walking their active nodes bottom-up rather than calling the counting recurrence. It checks bijectivity and minimal caps, every wire opening for a 1,024-index example, and rejection for changed bytes, wrong index, wrong root, trailing bytes and truncation.

At the larger parameters the checker also uses a second exact counting algorithm: if r occupied parents yield s occupied children, exactly s−r parents fork. There are C(r,s−r) × 2^(2r−s) assignments; the number of siblings consumed on that level is 2r−s. Summing these transitions produces exactly the same count at **every** possible size for the 1,024-leaf tree. Large-example wire checks cover ranks 0, 1, 2¹²⁷ and 2¹²⁸−1. This is integer and software verification, not a machine-checked security proof.

## Why it might fail as a signature component

A uniform index maps to a restricted set of correlated openings. Distinct indices alone do not establish a bound on reuse of the same secrets across messages. A lifetime of 2⁴⁰ adaptive signing requests, strong unforgeability including alternative signatures on a previously signed message, and the 16-byte public root are obligations on the **whole** scheme. This experiment has no long-lived signing key or stateless inter-tree composition. An external private witness cannot discharge any of these requirements. Large integer tables may also cost more RV64IM cycles or embedded program bytes than the component saves; verification must count unranking even for rejected inputs.

Previous work already uses favorable Merkle proof shapes: [Abri et al., *Shorter Hash-Based Signatures Using Forced Pruning*](https://eprint.iacr.org/2025/2069). The claim here is an evaluated direct ranking construction and an exact bound for the specified family, **not** first discovery of compact multiproofs. The appropriate next comparison is against pruning or another codebook with *matched multi-signature security and total resource costs*, not only against the all-subsets maximum. No Bitcoin, consensus, or financial use is proposed for this prototype.

**Early rejection criterion.** Do not use an unkeyed 128-bit selection index as the *only* binding to a 256-bit Bitcoin message: if two messages select the same index, the same opening verifies for both. Distinct selectable openings and message-collision resistance have different bounds. The challenge needs a construction and reduction that binds the *whole* message under adaptive signing; zero observed wire errors do not resolve this.

**Paired leaves.** If an index always opens both children of each of k sibling pairs, contract each pair to its parent. The set of public selection patterns and the upper proof do not change, but opening both child secrets costs k extra secret values versus a smaller tree with fresh leaf secrets at the selected parent positions. An already-public parent hash cannot serve as that secret. Forced pairing alone therefore offers little reason to change the primitive.

**What direct selection avoids.** A finite salt search can fail. If one independent attempt fails to yield an opening that fits with probability q, all N attempts fail with probability qⁿ (here n = N). A sufficient all-message bound for this failure alone is 2²⁵⁶ × qⁿ ≤ 2⁻¹²⁸ by the union bound, for a fixed secret key. Repeating a deterministic attempt on identical oracle inputs is not a fresh salt. Even where individual-message failure is small, retry costs must satisfy the signing exponential-moment rule, not just a mean. Direct ranking removes this particular retry failure; it does not establish completeness or security of an enclosing signature.
