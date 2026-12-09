# Review of the three lane reports (received 2026-12-08; figures rechecked independently)

**On lane B.** Lane B made one consequential simplifying assumption: every layer used the same chain format. Relaxing
it, and checking a claim made about B's 4,987-byte design: that design is cheaper to verify in the worst case, but
costs 42.4% more than the draft on an average valid signature.

| Design | Size | Average verification, valid signature | Maximum verification | Mean signing |
|---|---:|---:|---:|---:|
| Pinned draft | 5,777 B | 1,577.6 | 2,792 | 1,707,229 |
| Lane B's smallest conventional combination | 4,987 B | 2,247 | 2,247 | 1,452,197 |
| Mixed-layer configuration | 5,131 B | 1,571 | 1,571 | (not given) |

Work is counted in modeled SHA-256 compressions under lane B's assumptions. The 5,131-byte design uses three lower
layers of height 8 with radix 32, then two upper layers of height 9 with radix 16. In lane B's notation: 3 x C5+81,
2 x C4+53, and nine height-14 FORS trees with a nine-bit message filter. An independent calculation reproduced the byte
count, verification cost, signing mean and 267,263 key-generation compressions. Under the same fresh-hash model, the
99th-percentile signing cost is at most 1,651,448; the 4,987-byte design's is at least 1,924,137. The extra 144 bytes
over 4,987 buy cheaper routine verification and a shorter signing tail; against the draft the saving is 646 bytes per
signature. Reason to hold off: the modeled FORS reuse term clears its 128-bit screen by only 0.338 bits. That is one
term, not a margin for the complete scheme. The accounting and the layer-specific address encoding should be checked
first.

**On lane C.** Lane C asked how much independent signatures share by chance: about 49 bytes for two inputs under one
key. The question that emerged: can the signer CHOOSE that overlap before it does the expensive signing work?

If two signatures take the same top nine tree-address bits, their top one-time signature authenticates the same child
root. It does not sign two different messages. Its 560 bytes and nine 16-byte siblings are therefore identical. Each
transaction input still gets its own authorization. A signer that privately tests randomizers before building each
signature needs 512 trials on average per additional input to match the first route.

A grouped witness could then carry those 704 bytes once: 13,376 gross bytes saved for 20 same-key inputs, before
framing. The proposal gives this a real use case: a static backup key shared across outputs. There is no saving for a
single input or for unrelated keys. A stock signing-only hardware interface cannot perform the prefilter cheaply, and
ordinary witnesses get zero on-chain savings without consensus support for the grouped encoding.

At 2^40 signatures the reuse calculation gives 130.23771822 bits for independent routes and 130.23771820 bits for fair
batches of 20; a second check with factorial moments agreed. Why this is not yet called secure: that calculation
assumes groups fixed in advance and a fresh, fair prefix for each group. It does not cover a host that can see partial
results, abandon a group, and retry. The first useful experiment is to produce two signatures on different input
messages, verify each with the unchanged draft verifier, and show the literal 704-byte match. The next proof obligation
is to account for retries and partial releases over the key's lifetime.

**On lane A.** Header packing is secondary. A larger wallet decision is available under the existing verifier: with two
prescribed trees of equal 32-use capacity, the unbalanced tree wins through eight consecutive spends; the balanced tree
overtakes it on spend nine and saves 5,920 cumulative bytes if all 32 slots are used. The useful contribution would be
testing that crossover against actual wallet histories, including abandoned signatures and restores.
