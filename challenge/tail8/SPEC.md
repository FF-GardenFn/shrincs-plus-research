# Tail8: applying Tail7 to the 2,887-byte parent

The release criterion was local acceptance of the exact files by the organizer's unchanged verifier.

**Parent.** The organizer's master `8de4a0485b0f64bab3a05348953dcde813305482` (accepted pull request #403; `S` 2887, `C` 577400, `A` 20500). Its contract, verifier and lake files are identical to those of the first parent (#375, `c0bf98a5`).

**What changes against [the first version](../tail7/SPEC.md).** The technique is the same: the two children of the top tree's root agree on a field, the signer and key generator search for it with a counter in the tree word of the pad-only subtree root's frame, the signature drops its last byte, and the verifier copies the field from the child it computed. Only the numbers differ.

| | Tail7 on #375 | Tail8 on #403 |
|---|---|---|
| Parent signature | 2,888 bytes, 23,103 payload bits and one zero pad bit | 2,887 bytes, 23,096 payload bits, no pad bit |
| Merkle slot 39 (the top tree's ninth sibling) | 106 raw bits, the last of the payload | 96 raw bits, the last of the payload: signature bits 23,000 to 23,095 |
| Agreed field `f7` | node bits 99 to 105 (7 bits; `lo1` bits 35 to 41) | node bits 88 to 95 (8 bits; `lo1` bits 24 to 31), the signature's last byte |
| Dropped byte | 7 raw bits and the pad bit | 8 raw bits |
| Signature | 2,887 bytes | **2,886 bytes** |
| A trial hits with probability | 1/128 | 1/256 |
| `SEARCH_CAP` | 12,288 (miss `2^-139`) | 28,672 = `0x7000` (miss `(255/256)^28671 = 2^-161.9`) |
| Verifier blocks | 2,367 (limit 2,368) | 2,367 (limit `⌊4121·2886/5024⌋` = 2,367) |
| Verifier cycles `C` | 577,400 | 577,200 (the parent's internal bound is 573,000) |

**Budgets (ESTIMATE, to be proved).** Key generation: a 3-block trial at probability 1/256 multiplies the moment by about 1.0221; the parent's key generation sits near exponent 15.894, so about 15.926 against 16. Signing: the factor is about 1.0023; the parent's closing number is 64,465 against 65,536, which leaves 1.0166.

**Names.** The Lean modules keep the directory and the names of the first version (`Tail7/`, `f7`, `copy7`, `S7_BYTES`, `sizes7`, `idealProgram7`, …); the `7` is a label, not a bit count.

**Not changed.** Frames, slots, the search's query order, the security route (`../tail7/SECURITY-ROUTE.md`), the machine layout of the search routine, the trampoline and the verifier's tail.
