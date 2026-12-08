# Sparse W2A · 4,226 bytes

**Question.** Can the 4,228-byte W2A signature lose two bytes while retaining every authentication node?

**Approach.** The encoder moves bits of the PoW counter into unused WOTS counter bits. The verifier searches an aligned block of 32 candidates to recover the five omitted low bits.

**Result.** Independent Python and RV64IM signers and verifiers agreed on two complete 4,226-byte vectors. There is no organizer score or positive checker receipt for this candidate.

**Status.** LOCAL, unfinished.

The construction is stateless and uses the official challenge model. Its parent is W2A; W2 is the distinct 4,243-byte construction.

**Exact wire.** Start with the 4,228 bytes `y` produced by W2A. Byte and bit offsets below start at zero and fields are little-endian. Its 136-bit randomizer occupies bytes 0–16. Its 32-bit PoW counter `p` occupies 17–20 and honest signing only tries `0 ≤ p < 40,400,000 < 2²⁶`. Each of five 24-bit WOTS counters is smaller than 7,000,000 < 2²³. Their most significant bytes lie at 1,911, 2,378, 2,845, 3,312 and 3,779.

1. Copy `y[0:4226]`. Put `(p >> 5) mod 65536` in output bytes 17–18.
2. Put original bytes 4,226 and 4,227 in output bytes 19 and 20. Those two bytes belong to the final Merkle authentication node; both are retained.
3. At the five WOTS offsets above, keep the lower seven bits and set the top bit to bit `21+j` of `p`, for `j = 0…4`. All other bits stay in their original positions.

Public verification restores the tail bytes, clears the WOTS high bits and reconstructs all but the low five PoW bits. For the 32 candidates in this aligned counter block, in ascending order, hash the original W2A frame, `02 || 00[3] || counter[4] || message[32] || R[17] || 00[7]`. Accept the first candidate whose digest's low 24 bits are less than 150; reject if none exists. Run the entire original W2A verifier on the restored signature and public key. The transmitted block is never reduced modulo the signer cutoff. The 136-bit nonce, six height-14 and two height-13 FORS trees, original WOTS work, 44-bit hypertree position and all hash tags remain those of W2A. For the short trees the leaf index is the *top* 13 bits of its 14-bit field.

**Why this preserves security.** For any fixed oracle and any honest successful signature, the first success from zero is also first in its own block. No honest key, message or oracle loses a valid signature because of packing. Every compact input that expands re-encodes to exactly the submitted bytes. Hence a fresh compact pair expands to a fresh original pair, even if the message was previously signed. In the original game an adversary forwards each signing request once, maps its reply through the pure encoder, performs exactly the public decoder's hash queries itself, and submits the expanded bytes. Both verifiers then run the same original verifier. Repeated and failed queries are paid, and every signing request is logged. This supports a reduction with the same total query budget and signing lifetime; the trusted VCVio instantiation and concrete machine refinement remain required for the challenge's 127-bit theorem. Neither the classical challenge model nor the SHA-256 test vectors prove concrete Bitcoin consensus, post-quantum or multi-user security.

| Resource | Local result | Challenge ceiling |
|---|---:|---:|
| Signature | 4,226 B | Beat promoted 4,228 B |
| Image bytes: keygen / sign / verify | 672 / 2,736 / 2,056 | Each < 1 MiB |
| Sum of image bytes | 5,464 | Secondary score term |
| Worst verifier compressions | 3,201 + 32 = 3,233 | 3,466 |
| Conservative verifier cycle bound | 508,712 + 4,701 = 513,413 | 845,200 |
| Added signer compressions | 0 | Original moment budget unchanged |
| Conservative signer cycle bound including encoding | 18,762,362,341 | Strictly below 68,719,476,736 |

**Evidence.** The [two complete vectors and RV execution receipts](vectors/receipt.json) compare independent Python and RV64IM signers and verifiers, including the ordered hash query bytes, repeated calls and all memory and registers at entry to the original verifier. The [manifest](images/manifest.json) binds the exact code and empty data images. A [path checker over the raw words](evidence/resources.json) independently finds the single 32-attempt loop; a [symbolic execution](evidence/machine.json) checks all 57 added sign instructions and 108 added verify instructions with arbitrary bits and hash replies. All 34 modeled paths are feasible. In all 34, a disagreement with the specified byte map, hash frame, termination or state at entry to the original verifier on success is unsatisfiable. The longest adapter path is 4,695 cycles. This uses a local RV64I semantics and Z3 4.13.4; it does not replace the organizer's Lean interpreter.

The local Lean proofs cover [bit/byte relocation and both inverses](Wire.lean), [first-hit recovery on honest fields and actual strong freshness](Honest.lean), [finite adaptive state/log and charge transfer](../packed/Transfer.lean), and [the original W2A signing formula with encoder headroom](evidence/SignerCeiling.lean). Their [kernel receipt](evidence/lean.json) covers 22 reported theorems. Six additional [grinding lemmas](evidence/grind.json) use verbatim original signing loops under a fixed-answer reader; the [same proof source](official/GrindBridge.lean) is staged against the organizer types. The [official-format overlay](overlay.py) contains the original W2A modules, definitions of the packed spec and reduced adversary, source links to the original program words, and literal image-equality obligations. The [certificate checklist](OBLIGATIONS.md) separates the closed checks from the interpreter, distribution and security obligations still open. There is no certificate export. It must be typechecked in the pinned full project and connected to the trusted game and actual interpreter.

**Limit of a PoW-only search.** With the 4,192 node bytes unchanged, a 4,225-byte signature has only 33 metadata bytes. Its budget leaves at most 264 extra one-block trials. There are more than `264·2^264` tuples permitted by the independent 136-bit nonce and honest counter ranges. Such a representation cannot encode all of them using only one recovered counter. This is a range-only lower bound, not a claim that all tuples occur in the real signer. Grouping the PoW and bottom WOTS counters in blocks of 32 and 64, respectively, would fit 33 bytes with mixed-radix encoding and at most 3,418 total compressions. This last statement is parameter arithmetic, not an implemented or certified 4,225-byte entry.

From the parent challenge directory, offline:

```sh
python3 -B sparse/images.py
diff -r sparse/images .cache/sparse-images
python3 -B sparse/evaluate.py --reference-sign
python3 -B sparse/resources.py
python3 -B sparse/machine_smt.py --z3 /absolute/path/to/z3
python3 -B sparse/proofs.py --lean /absolute/path/to/pinned/lean
python3 -B sparse/grind_proof.py --lean /absolute/path/to/pinned/lean
python3 -B sparse/bitvec_proof.py --lean /absolute/path/to/pinned/lean
python3 -B sparse/image_proof.py --lean /absolute/path/to/pinned/lean
python3 -B sparse/overlay.py
```

The RV replay needs Python 3.10+, a C compiler, and OpenSSL libcrypto; the assembler is pure Python. The local Lean leaves use the official Lean 4.33.1 kernel. The project source check and Linux driver results are recorded in [the checker preflight](evidence/checker.json). No public submission, provider or private witness is used.

Additional native evidence: [18 BitVec wire and field checks](evidence/bitvec.json), [8 fixed-oracle grind and inverse checks](evidence/grind.json), and [6 checks binding the exact images and adapter pricing](evidence/native-images.json). These precede the 3,599-byte WCT5 promotion.
