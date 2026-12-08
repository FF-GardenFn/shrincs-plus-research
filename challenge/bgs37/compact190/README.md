# BGS37-C14: a 2,981-byte local candidate

Two public SHA-256 fixtures produce 2,981-byte signatures and verify with exactly 2,445 compressions. The three RV64IM images occupy 9,860 bytes. The organizer's [#195 receipt](https://github.com/Layr-Labs/shrincs.golf/pull/195#issuecomment-7415057336) had 2,944 signature bytes. C14 is 37 bytes larger; its fixed prefix alone is 23 bytes larger. The older [#194 receipt](https://github.com/Layr-Labs/shrincs.golf/pull/194#issuecomment-7414726047) has **2,982 signature bytes**, 8,672 program bytes and a 596,400-cycle declaration. **C14 has no official score or complete security certificate.** The byte target is the challenge's fixed signature size, not a deployed Bitcoin Script or witness serialization.

The direct source is the #190 promotion. The #194 snapshot changes the code size, not the underlying signature scheme; the receipt hashes six unchanged mathematical source modules. C14 uses the same public verification model: a 16-byte public key, 32-byte message and the signature suffice. No auxiliary witness, off-chain server or stateful signer is required.

## Construction

Keep the randomizer and all 183 authenticated 129-bit nodes of #190. The prefix, including the reserved high-node bit, occupies 2,967 bytes. Keep the hypertree heights (10, 10, 9, 8), chain counts (22, 22, 20, 20), radices (44, 44, 66, 68), BGS gate and guard parameters. Change the required digit sum at the **top** layer from 578 to 577; the other sums are 444, 444, 588. This changes the top WOTS codebook and the signer, while the key generator remains byte-identical to #190.

Keep 19 low bits of each counter, in message-to-top order. For each high part use radix (31, 9, 9, 8, 6). Encode the five high parts in a 17-bit rank, after the 95 low bits, little endian. Reject ranks from 120,528 upwards and reject a set reserved node bit. The signer uses the original search ceiling, then returns failure on an unrepresentable counter. It never repeats a hash to encode the signature; expansion is public, deterministic and hash-free. The record is exactly 2,967 + 14 = 2,981 bytes.

The reduced sum saves one chain hash on every complete verifier traversal. Including four six-block WOTS leaf hashes, the total is 327 + 461 + 461 + 604 + 592 = 2,445 blocks. The cap is floor(4,121 × 2,981 / 5,024) = 2,445. The unchanged 578-sum parent genuinely reaches 2,446 (see the deterministic diagnostic fixture), so repacking counters alone cannot do this. A further cut to 2,980 bytes also needs fewer compressions: its cap is 2,444.

## Reproduce

Run from the challenge directory; all data are public. Python 3.10+, a C compiler and OpenSSL libcrypto are needed for the RV replay. The native Lean checks use the pinned Lean 4.33.1 compiler, commit 819816b2; pass `--lean /path/to/lean` if not using the local toolchain cache.

```sh
python3 -B bgs37/compact190/design.py --out .cache/c14-build
python3 -B bgs37/compact190/replay.py
python3 -B bgs37/compact190/prove.py
python3 -B bgs37/compact190/machine.py
python3 -B bgs37/compact190/adapters.py
python3 -B bgs37/compact190/rank_check.py
```

[Reference CLI](reference.py) accepts only a public key, message and signature. [Vector receipt](vectors/receipt.json) contains the full public synthetic seed, public key, message, signature digest, program charges and ordered query digest for each binary signature. The verifier is independent Python code: it enumerates the 4,604 valid BGS codewords, builds every hash frame and recomputes the root. Its entire ordered verifier query stream is compared byte for byte with the independent RV interpreter. The tested expanded 577-sum signer produces exactly the same hash transcript as the compact signer. The 21 additional cases include changed message/key/node/counter/padding, last legal and first illegal ranks, all five signer cutoffs, and deterministic oracles distinguishing 577 from 578.

| Local measurement | Ascending fixture | Tagged fixture |
|---|---:|---:|
| Keygen compressions | 347,391 | 347,391 |
| Sign compressions | 3,715,356 | 3,675,481 |
| Verify compressions | 2,445 | 2,445 |
| Verify cycles | 379,964 | 379,851 |

[Wire and arithmetic kernel receipt](kernel.json): 23 exported theorems, including bidirectional uniqueness on the accepted subset. Lean evaluated the promoted sliding-window recurrence at the changed top sum in 20 small stages: it gives **11,658,022,268,255,524,712,153,617,995,976,140** accepted 128-bit words. Each tail bound uses 512-bit upward rounding with a kernel proof of every power-composition step. For the five caps the single-site exponents are 393, 169, 169, 157 and 155. Weighting by the parent's site counts (2^256, 2^37, 2^27, 2^17, 2^8) gives at most 2^-131 under the parent's fresh-frame argument. The fixed signing graph costs 3,511,612 blocks; the checked moment factors allow a top trial factor of 1.096. These are inequalities for re-instantiating the game, not an independent security proof.

[Machine kernel receipt](machine.json): all 2,465 image words decode, price and fit the official Admission predicate under the pinned definitions. For both the actual sign and verify images, [TopOps](TopOps.lean) plus concrete fetch bindings establish: the 2-instruction initialization writes 577 only to the top sum slot (0x2d98); the 1-instruction load reads that value into x13 given the top-row pointer; and the 3-instruction exit returns 1 iff the accumulator is 577, given x13 = 577. All state preconditions are explicit. In particular these three segments do not prove the intervening loops preserve x13 and construct the exact digit sum. The unchanged source-file policy passed; it does not check the eight-field certificate.

[Rank-gate kernel receipt](rank-gate.json): from entry PC 4096, for every initial state with the indicated three input bytes, the actual verifier loads the exact wire rank. It reaches the legal continuation in 13 ordinary cycles, or the failure ECALL in 15 with x5=x10=1; HALT costs one more cycle. Neither path changes memory. The receipt lists the compiler, source/image digests and 28 checked declarations. [Adapter solver receipt](adapters.json): eight feasible paths, no counterexample in the local instruction model. This also prices the accepted and rejected verifier paths at 157 and 16 cycles including entry. A bound of 537,376 cycles for the complete verifier depends on a still unproved port of the core loop bounds.

**Open obligations.** Port the 577-sum codebook and counter caps through the complete all-message, moment and adaptive strong-forgery games. In a reduction, a suppressed signing result must be shown outside the expansion image even though the parent may record it as signed. Prove that the actual adapters implement the checked wire on every input, and compose the unchanged core routines with the new table and all counter branches. Prove the resulting worst-case cycles, compression bound and termination in the official model, then obtain a positive unchanged Linux checker receipt. [The existing macOS preflight](../../window42/preflight.json) is a host limitation. Neither two vectors, admission nor the native kernel receipts replace that run.
