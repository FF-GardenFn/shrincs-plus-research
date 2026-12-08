# UpperPad7: four complete 2,887-byte local signatures

**Question.** Can agreement on seven bits of the two top root children shorten the verified compact #370 signature?

**Approach.** The key generator searches pad subtrees at the top of the tree. The public verifier recovers the omitted bits from the child it computes.

**Result.** Two deterministic synthetic keys produced four 2,887-byte signatures, one byte below #370. Both verification paths agreed on every ordered hash frame; all four used **2,367 compressions** and **513,147–514,671** cycles.

**Status.** LOCAL, unfinished.

The three programs total **25,328 bytes**. **There is no official score or complete security/resource proof for UpperPad7.**

| Fixture | Logical → physical top leaf | Keygen attempts, left / right | Verify cycles |
|---|---:|---:|---:|
| right | 342 → 374 | 76 / 44 | 514,545 |
| left | 213 → 213 | 76 / 44 | 513,147 |
| crossed boundary | 234 → 266 | 76 / 44 | 513,170 |
| fresh key and message | 13 → 13 | 257 / 71 | 514,671 |

[RV images](images/manifest.json) · [signatures and ordered digests](vectors/receipt.json) · [independent top-tree control](top-receipt.json) · [source of the new machine code](pad.c). From the challenge directory run:

```sh
python3 -B upperpad/replay.py
python3 -B upperpad/full.py
```

The first command independently reconstructs every ordered hash in the public 484-byte #370 keygen and tests both modified trees on all 416 logical paths. The second builds all three candidate images in a temporary directory, checks them against the frozen bytes, signs again, and compares both keygen transcripts to Python and every verify frame to a [public reference](lab.py). That reference runs the **unmodified** parent verifier on the expanded wire for the common prefix and the transmitted siblings, then recomputes the nine physical-path hashes in Python. For the two relocated fixtures, using the original logical path to the root rejects. Wrong messages, wrong public keys, changed last fields and reserved encodings were also checked. The public reference uses only the public key, message, signature and published algorithms. The checker was not changed.

**Why a byte can be omitted.** There are 416 active WOTS leaves in 512 physical slots. Logical leaf `i` occupies slot `i + 32·[i ≥ 224]`. All BGS, PRF, WOTS and message-digest addresses stay **logical**; the public Merkle climb, cached siblings and choice of opposite root child use the **physical** index. The two all-pad subtrees (32 leaves on the left, 64 on the right) each get one pad root from a secret-seeded, side- and counter-tagged oracle frame (tag 5). Key generation redraws each root until bits 16…22 of its half-root are zero, at most 16,384 attempts per side. Signing deterministically repeats this computation. The verifier restores seven zero bits and one padding bit. It leaves the parent’s message carry `(sibling >> 106) % 82014` intact and performs no extra terminal hash search. The first key cost 392,304 blocks to generate, the second 393,109. These are observations; keygen is regulated by an exponential moment, not a fixed per-key block cap.

[23 native Lean declarations, exact retry arithmetic and the outstanding oracle obligation](PROOFS.md).

**What the proof must still establish.** A distinct pad counter makes its PRF frame distinct. Reduced intermediate nodes can collide, so subsequent Merkle inputs may repeat. The two retries are not assumed independent geometric draws. Preserve the complete table of failed **and** winning queries in the shared-oracle security argument, as well as the winning pad root if it is later disclosed as a sibling. Budget every retry in keygen and again in signing. Prove joint completeness for every message per key, the signing moment, all-input cycle and compression bounds and the machine refinement.
