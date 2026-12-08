# Tail7: a 2,887-byte signature from seven bits of sibling agreement

The release criterion was local acceptance of the exact files by the unchanged organizer verifier.

The 2,887-byte version uses the same proof strategy intended for Match15’s 2,886-byte version. Its parent is the promoted #375 (`c0bf98a5`, 2,888 bytes, 20,294 program bytes), which has #370’s scheme.

**Revision 2.** The search handle moved. Revision 1 put the counter in the pair-index field of the PRF frame of pad leaf 511. That field is 5 bits wide (`Bgs4/Wire.lean` 122 to 131, `idx2 % 32`), so counters 32 and 0 would be the same query: a design error. The counter now sits in the 64-bit tree word of one node frame, which also cuts a trial from 15 hash blocks to 3.

## What changes, and only this

The two children of the top tree's root are made to agree on seven bits. The signature drops its last byte. The verifier copies the seven bits from the child it has computed.

| Item | Value | Source of the constraint |
|---|---|---|
| Signature bytes `S` | 2,887 | parent payload is 23,103 bits plus one zero pad bit (`Params.lean`, `BIT_PAD`, `PAD_BITS`); the last byte holds raw bits 99 to 105 of Merkle slot 39 and the pad bit |
| Cycle bound `C` | at most 577,400 | `200 * S`; the parent's internal bound is 569,000 (`VerifyProof.lean` 1419) |
| Verifier blocks | 2,367, unchanged | ceiling at 2,887 is `floor(4121 * 2887 / 5024) = 2,368` |
| Agreed field | node bits 99 to 105 of each root child | a tree node keeps answer bits 0 to 119 verbatim (`merkleNodeOf`, `Params.lean` 592); the message carry reads bits 106 and up (`auth38Carry`, `SchemeCodec.lean` 247) |
| Handle | the root of the pad-only subtree: leaves 448 to 511 of the top tree, node index 7 at height field 5 | both its children are pad-only, so neither is ever in a signature; no signing leaf lies under it (`htN 3 = 416`); a verifier never recomputes it (it only ever arrives as a sibling, for leaves 384 to 415) |
| Counter field | the tree word (word 1, 64 bits) of that node's frame: `wireH 3 c 7 5 left right` | `c = 0` is the parent's node, so the fixed tree is the parent's tree unchanged. The parent's model decodes a layer-3 node frame only when the tree word is 0 (`Security/Circuit.lean` 662, `htTreeBits 3 = 0`), so every `c >= 1` is outside its address space: a plain oracle point, no new frame format, no new tag |
| Trial | 3 node hashes | the pad-subtree root with counter `c`; its parent `wireH 3 0 3 6`; the right root child `wireH 3 0 1 7` |
| Cap | 12,288 trials | miss probability `(127/128)^12288 = 2^-139.04`, inside the `2^-129` the parent's completeness tail leaves |

## The search (one definition, used by key generation and by the signer)

Input: the parent's top-tree cache (`buildL3CacheM`, 392,639 blocks, unchanged). Write `K = (kl, kr)` for the two children of the handle (nodes 14 and 15 at height field 4), `s6` for node 6 at height field 5 (leaves 384 to 447), `s7` for node 2 at height field 6 (leaves 256 to 383), `xL` for the left root child, and `f(x)` for bits 99 to 105 of a node.

For `c = 0, 1, 2, ...` below the cap:

1. `a = H(wireH 3 c 7 5 kl kr)`, `p = merkleNodeOf a`.
2. `b = H(wireH 3 0 3 6 s6 p)`, `q = merkleNodeOf b`.
3. `y = H(wireH 3 0 1 7 s7 q)`, `xR = merkleNodeOf y`.
4. If `f(xR) = f(xL)`: write `a`, `b`, `y` into the three cache entries and stop.

If the cap is reached, fail. The loop starts at `c = 0`, whose three queries repeat queries of the cache build (charged again, 3 blocks); there is no separate first check.

Query order is part of the definition: the parent's post-order build, then per trial the three frames above in that order.

## The three programs

- **Key generation:** build the cache, run the search, hash the root from the two children (`wireH 3 0 0 8 xL xR`), output its low 128 bits. Fails only on the cap. Cost `392,639 + 3 * (failed trials + 1) + 1`.
- **Signing:** the parent's signer with the search inserted after its cache build. Nothing else changes; the stale root value in the cache is never read (`authPath`, `leftChild`, `rightChild` read children only). The packer still writes 2,888 bytes; the contract reads the first `S = 2,887` (`ShrincsGolf/Programs.lean`, `readOutput`), so the dropped byte is the one that holds the agreed bits and the pad bit. No compress routine.
- **Verification:** the parent's verifier on the signature followed by one zero byte. The contract's initial memory is zero outside the inputs (`ShrincsGolf/Programs.lean`, `initialState`), so the unchanged unpacker reads that zero. One change: in the top layer, climb eight siblings to the on-path child, set bits 99 to 105 of the last sibling from that child, then do the final root hash. No expand routine, no extra hash.

So `verify7(m, pk, s) = verifyParent'(m, pk, s ++ [0])`, where `verifyParent'` differs from the parent only by the copy before the last hash; appending a byte is injective.

## Numbers (ideal model: independent uniform answers; `python3` check)

- Key generation moment: exponent 15.9095 against 16. Margin 0.0905 (about 2,237 blocks). Mean cost 393,024; worst case at the cap 429,504. (Revision 1, 15 blocks a trial: 15.974, margin 650 blocks.)
- Signing: the same search adds 0.0016 to an exponent whose proven value in the parent is 15.779.
- Completeness: one new term, the cap, `2^-139.04`.
- Room left in the same handle: 8 agreed bits would cost 15.925 and 9 bits 15.957; 10 bits do not fit. Not used here; a byte needs 7.

## Security requirements

- For a fixed oracle the searching scheme is the parent's scheme with the handle at the winning counter. That fixed scheme is the parent composed with the query swap of tree words `c` and 0 in the handle frame, so the parent's theorem covers it with no change.
- The discarded handle values are oracle answers at points keyed by `K`, which is never disclosed; they are independent and uniform by construction (distinct counters, distinct queries).
- The two frames above the handle have siblings (`s6`, `s7`) that signatures disclose. An adversary can therefore reach a discarded point there with probability about `c / 2^127` per query, too much to charge as a failure. Those points must be shown harmless: a discarded final answer is, given the search outcome, uniform on values whose seven bits differ from the left child's, so it can never equal the winner's right child.
- The parent's numeric slack is about `2^-136.5` per query, so no additive error term of the usual size is available.

## Differences from the 2,886-byte construction

No change to where leaves sit in the top tree, no two-sided search, no change to the packer, the unpacker or any codec table, no change to any pad leaf. Those belong to the 2,886-byte step.
