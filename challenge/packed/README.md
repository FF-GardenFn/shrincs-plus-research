# Packed W2 · 4,241-byte research candidate

**Question.** Can a verifier recover low counter bits and shorten the 4,243-byte W2 signature?

**Approach.** The signer stores the PoW and bottom WOTS counter groups. The verifier searches those groups for the first successful counters and expands the signature.

**Result.** Two synthetic keys produced identical Python and RV signatures of 4,241 bytes. The later W2A promotion at 4,228 bytes is 13 bytes smaller.

**Status.** LOCAL, superseded.

The public verifier takes a 16-byte public key, a 32-byte message and a fixed 4,241-byte signature. Key generation and signing remain stateless. This is a candidate for the challenge's RV64IM and random-oracle model, not a new opcode or signature type in deployed Bitcoin. The [organizer verified W2 at 4,243 bytes](https://github.com/Layr-Labs/shrincs.golf/pull/83#issuecomment-7398645547); it has **not** verified this candidate.

**Wire format.** Byte 0 begins a little-endian bitstream, with each field's least significant bit first:

| Start bit | Width | Value |
|---:|---:|---|
| 0 | 134 | Original randomizer R |
| 134 | 21 | PoW counter divided by 32 |
| 155 | 17 | Bottom WOTS counter divided by 64 |
| 172, 195, 218, 241 | 23 each | Remaining four WOTS counters |

All 264 bits are occupied. The remaining 4,208 bytes are the original eight 240-byte FORS openings, then five WOTS opening/authentication-path spans of 464, 464, 464, 448 and 448 bytes. No chain value or authentication node is shortened. The old 26-bit PoW and 134-bit R occupy a 20-byte word in the opposite field order (PoW first). The original WOTS counters are 24 bits; their honest maximum is 6,999,999, so the high bit of each is zero. The signer retains all original cutoffs and hash frames; its only extra work is pure serialization.

**Verification.** Try the 32 PoW counters in the transmitted block, in ascending order, using the original framed hash and the predicate `low24 < 110`. If one succeeds, reconstruct the FORS root from the public openings and this digest's eight indices. Try the 64 bottom WOTS counters in their transmitted block, in ascending order, using the public root, position and original digest predicate (both high nibbles zero, twenty base-64 digits summing to 660). Reject an exhausted block. Otherwise restore the two counters and run the complete original verifier. Arbitrary high blocks are not reduced modulo an honest cutoff.

The duplicate work is intentional. An adversary in the base game can encode signing replies without a hash, run the same decoder on the final candidate, and submit the resulting original signature. Both games then execute the original verifier. This preserves the order and number of charged requests even on a repeated hash or a failed scan. If the old signing log contains the expanded pair, the new log contains its encoding; every compact field is preserved by successful expansion. A new win, including on an already-signed message, therefore gives an old win at the same query budget. The original signer selects the **first** good counter from zero, so honest expansion chooses exactly its counters for every fixed oracle; none of the original signing failure events or compression tails change. See the [standalone transfer lemma](Transfer.lean), [wire identities](Wire.lean), [first-success proof](FirstSuccess.lean) and [public review](../research/ASTRA-PACKED-2026-12-03.md). Instantiation in the organizer's VCVio and interpreter types remains open.

**Executable evidence.** The [mathematical signer](sign_reference.py) and [public verifier](codec.py) use Python. The [image builder](images.py) emits raw RV64IM code, using the [pinned source extractor](base_images.py) for the original programs. Keygen is unchanged. The signer redirects only its success exit; failure is unchanged. The verifier redirects its entry jump; on successful expansion it restores all working RAM and registers and jumps to the original main. It needs no seed. The [image manifest](images/manifest.json), [public vectors and machine traces](vectors/receipt.json) and [independent signing receipt](evidence/independent-signing.json) bind this result to exact bytes. SHA-256 on each full framed query is the reference answer function; it is not a proof about a concrete hash.

| Measure | Result |
|---|---:|
| Raw image sizes (keygen, sign, verify) | 672 + 3,508 + 3,724 = 7,904 B |
| Maximum hash compressions (decode + original verify) | 219 + 3,202 = 3,421; cap 3,478 |
| Conservative verification cycles | 121,173 + 508,712 = 629,885; cap 848,200 |
| Maximum counted H calls in one verification | 217 + 3,175 = 3,392 |
| Ordinary cycles of success-only signing encoder; added H calls | 55,291; 0 |
| Independent conservative signing bound, encoder included | 18,810,373,764; strict cap 68,719,476,736 |
| Official score or qualifying receipt | **None** |

The [raw control-flow checker](raw_bounds.py) independently rediscovers every backward branch in each adapter. It verifies initialization, the unique unit update to its counter, the terminal comparison, no incoming jump into a loop body, and nested/disjoint intervals. It multiplies enclosing trip limits for every instruction, charges both arms of forward branches, and accounts for HASH separately. The base bounds are from the pinned promoted entry; the [combined local analysis](evidence/cfg.json) is not itself an organizer proof. The [signing arithmetic](evidence/SignerCeiling.lean) upper-bounds each original straight-line block by its own declared fuel; there is no M instruction in the original signer and a HASH ends the symbolic block. It preserves the original formulas for both searches and all five trees.

Two independent synthetic keys produce identical Python/RV bytes. Public SHA-256 verifications take 606,554 and 602,872 cycles. One synthetic oracle makes both searches first succeed on their final attempt and attains all 3,421 compressions (613,245 cycles); another makes multiple attempts succeed to check the canonical choice. Both use the highest representable counter blocks. Modified messages, keys and signature bytes, constant oracles, and truncated/extended signatures are covered. For successful cases the test compares the entire oracle-query stream by hash and compares all 16 MiB of RAM and all 32 registers at entry to the original verifier with a fresh base execution.

**Replay from the parent challenge directory**, using Python 3.10+, a C compiler, and OpenSSL development headers for the independent machine runner. The image assembler itself is pure Python and has no compiler dependency:

```sh
python3 -B packed/images.py
diff -r packed/images .cache/packed-images
python3 -B packed/evaluate.py
python3 -B packed/sign_reference.py
python3 -B packed/raw_bounds.py
python3 -B packed/signer_budget.py
python3 -B packed/check_proofs.py --lean /absolute/path/to/pinned/lean
```

The real blockers are the official machine refinement for the modified images, the scheme/game proof in the trusted game types, and then an accepted isolated Linux checker run. The kernel, exact target, measured traces and source-format audit have different scopes. No public submission has been made.
