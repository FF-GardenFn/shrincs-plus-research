# Tail9: recovering the tail byte without a top-tree cache

Delta against [../tail8/SPEC.md](../tail8/SPEC.md) and [../tail7/SPEC.md](../tail7/SPEC.md); the security route is unchanged in outline ([../tail7/SECURITY-ROUTE.md](../tail7/SECURITY-ROUTE.md)). Facts and line references: [maps/feasibility-on-414-and-883.md](maps/feasibility-on-414-and-883.md). Names keep the label `7`.

## 1. Coordinates in the new family

`wireH layer tree base h left right` hashes two nodes of 0-indexed merge height `h` into the node of index `base` one level up. `treehashM skSeed layer tree target saveV h base` builds the subtree of height `h` and index `base`, leaves `[base·2^h, (base+1)·2^h)`. The top layer is layer 3, one tree (`tree = 0` always; the decoder requires the tree word below 1, so any `c ≥ 1` in that word is a point the parent never queries; the word is 64 bits).

| Name | Node | Built by | Frame that consumes it |
|---|---|---|---|
| `xL` | leaves 0..255 | `treehashM … 8 0` | root: `wireH 3 0 0 8 xL y` |
| `s7` | leaves 256..383 | `treehashM … 7 2` | `y = wireH 3 0 1 7 s7 b` |
| `s6` | leaves 384..447 | `treehashM … 6 6` | `b = wireH 3 0 3 6 s6 a` |
| `kl`, `kr` | leaves 448..479, 480..511 (pad only) | `treehashM … 5 14`, `… 5 15` | the handle: `a = wireH 3 c 7 5 kl kr` |

Pad leaves are secret pad leaves (`padLeafM`, 7 blocks each) in all three trees. Real leaves: 418 (#405, #425), 416 (#414).

## 2. The three ideal programs

- **Search** (`matchLoop kl kr s6 s7 xL fuel c`): as before, three hashes a trial (`a`, `b`, `y`), stop when the agreed field of `merkleNodeOf y` equals that of `xL`. Trial `c = 0` is the parent's own tree.
- **Key generation**: the five subtrees by five `treehashM` calls without target (the whole tree less its four upper hashes: 392,635 blocks on #414), the search, the root hash. Total `392,636 + 3T` on #414.
- **Signing**: the parent's signer with the top layer's `treehashSkipM` replaced by: the five subtrees, the one that holds the target built with the target (its inner path and saved chains come out of `treehashM`), the search, then the path = inner path, followed by
  - target in `xL`: `y`;
  - target in `s7`: `b`, `xL`;
  - target in `s6`: `a`, `s7`, `xL`.
  The encoded signature loses its last byte. The parent's budget proof already charges layer 3 at the full tree (`htTreeCost 3`), so the deterministic extra is about nothing; the search adds a factor 1.0011 (p = 1/128) against room 1.044 on #414 and 1.006 on the #405 family.
- **Verification**: the parent's verifier on the signature padded back to its size, with the agreed field of the last top-layer sibling (wire slot 40, `auth[3][8]`) copied from the root child the verifier has just computed. Same blocks as the parent.
- **Reduction**: unchanged in shape. Under the oracle with the handle's point `c` swapped with point 0, the parent's programs are ours: the parent's signer builds every sibling subtree in full, so it returns `a`, `b` or `y` computed with `c` wherever they are siblings.

## 3. Per parent

| Parent | Field of `auth[3][8]` | Bits | Hit probability | Result | State |
|---|---|---|---|---|---|
| #414 (radix 134, one pad bit) | node bits 114..120 (raw bits 23048..23054 of the signature, then the pad bit) | 7 | exactly 1/128 | 2,881 | fits all budgets; verifier 2,362 ≤ 2,363 blocks, 536,447 ≤ 576,200 cycles; cap 12,288 trials (miss 2^-139) |
| #405 (radix 138, two pad bits) | node bits 115..120 | 6 | exactly 1/64 | 2,882 | **blocked by the verifier's block limit** (2,364 > 2,363) |
| #425 (#405 plus the gate carry; no pad bit; the node already sent 16 bits shorter) | 8 more bits | 8 | 1/256 | 2,880 | key-generation exponent 16.0009 > 16: does not fit. A route that fits (agree on the node's high digit, radix 69, and on its low byte modulo 3, p ≈ 1/207; the mixed-radix block swaps a radix-69 digit for a radix-86 digit and eight raw bits go) changes the parent's codec and remains unexplored |

## 4. Machine layer (partial design)

- Key generation on #414: its submitted key generator is a 484-byte recursive routine (height in `x18`, index in `x19`); the five nodes are five calls. On the #405 family the key generator is the shared iterative builder (`ht_build_tree`, height-indexed stack `TSTACK[h]` at `0x1600 + 32h`).
- Signing: one `jal ht_build_tree` per layer at sign word 291; skip handling is in code (`beq s1,3` tests), not a table. After a non-skip build of layer 3 the stack should hold `kl`, `s6`, `s7`, `xL` in `TSTACK[5..8]` and the right spine's left siblings in `TSTACK[0..4]` (so `kr` is one pad leaf and five merges, 12 blocks); this is read from the code's structure and is not a lemma of the parent.
- Verification: one `jal ht_ver_tree` at verify word 318; `auth[3][8]` is NARR slot 179; the public-key check is at word 323.

## 5. Proof packages and what each rests on

1. Start disclosure widened to the top tree's heights 4 to 8 (`WotsPatch2899`), then the parent's final security theorem rebuilt on it. On #414 the final chain lives in `IdealSecureV5` with private lemmas and two new hypotheses.
2. Ideal programs and their lemmas; static swap facts for the new tree builder; completion; completeness.
3. Budgets: key generation (new count), signing (copies of about five per-attempt lemmas with the search factor), the cap.
4. Weighted security chain (front, back, weighted potential) against the new family's games.
5. Machine: search, key generation, signer top layer, verifier tail, images and layout.
