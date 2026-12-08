# Match15: four 2,886-byte signatures

**Question.** Can agreement between the top root’s two children save 15 sibling bits without adding a verifier hash?

**Approach.** The key generator searches two pad subtrees for a common 15-bit value. The verifier restores the omitted field from the child it computed.

**Result.** Two synthetic keys produced four complete 2,886-byte signatures. RV64IM and a second public check using the unchanged parent prefix and an independent implementation of the final nine hashes agreed on every ordered verifier trace.

**Status.** LOCAL, unfinished.

[Receipt and signatures](vectors/receipt.json) · [three executable images](images/manifest.json). The implementation parent is #370. Its promoted successor #375 had 2,888 signature bytes and 20,294 program bytes. The **two-byte local difference** carries no official score or complete security proof.

| Fixture | Top leaf, logical → physical | Verification cycles | Hash blocks |
|---|---:|---:|---:|
| right | 394 → 426 | 512,525 | 2,367 |
| left | 135 → 135 | 513,544 | 2,367 |
| crossed boundary | 248 → 280 | 514,007 | 2,367 |
| fresh key | 63 → 63 | 513,133 | 2,367 |

**How the verifier recovers 15 bits.** Each signature opens a path to one of the public root's two children. Before the last hash, the verifier has already computed that child. Match15 chooses a key for which bits 16…30 of *both* children agree. It omits those bits from the transmitted sibling and restores them from the computed child. It also omits the parent's padding bit. The parent payload of 23,103 bits becomes 23,088 bits, exactly 2,886 bytes. There is one final root hash and no terminal search. The 15 bits do not overlap the message carry `(x >> 106) % 82014`.

**How the key generator finds the match.** The [physical tree](../upperpad/README.md) has two independently addressed pad subtrees; WOTS and message positions remain logical. On the left, the key generator collects **160 distinct** 15-bit values, keeping the first counter for each. It tries the right path until it reaches a value in that set. It replays and charges the winning left path so the retained cache is correct. The caps are 1,024 left trials and 32,768 right trials. Exhaustion returns failure. The same deterministic process runs inside every signing request; public verification needs no keygen state. All arithmetic and source data are local and public apart from the ordinary signing secret. See [the reference keygen](tree15.py) and [freestanding implementation](match.c).

On the first key the sides took 160 and 576 trials; the winning left counter was 140 and the shared value was 9,693. On the second the sides took 160 and 137 trials; the winning counter was 27 and the value was 28,458. Keygen charged 394,240 and 392,923 blocks respectively, including the replay. The source-level block count for a successful key is `391867 + 4L + 3R + 4 + 1`, where L and R are the observed numbers of trials. These two observations are not a proof of the randomized keygen budget.

**Reproduction.** From the challenge directory, run:

```sh
python3 -B match15/fullmatch.py
```

The command builds all three programs from frozen #370 and [UpperPad7 helpers](../upperpad/images/manifest.json), regenerates both keys and four signatures, and checks bit-for-bit against the saved files. It verifies all 416 top paths on each key. The [second public verifier](lab15.py) expands the short wire and uses the **unchanged** #370 verifier for the common prefix and published siblings, then computes the nine physical-path hashes and the matching field in Python. The old unconditioned zero-filled completion rejected on all four. Restoring the proper full field also gives an acceptance on the unmodified parent when its physical addressing agrees. All sixteen wrong-key/message/field and reserved-wire checks rejected. Program bytes total **25,500**. At 2,886 bytes the official limits are 577,200 cycles and **2,367 blocks**, so the measured paths have no hash-block headroom.

**Checked components.** The [kernel receipts](PROOFS.md) establish the mathematical wire inverse for every 15-bit label and the actual recovery call's exact result in 5, 7 or 10 ordinary cycles. The [terminal caller proof](TERMINAL.md) extends this to the complete 64-byte input of the final hash in either physical ordering (54 or 53 ordinary cycles before the ECALL). The numerical keygen envelope still depends on explicit per-history freshness assumptions.

**Open proof.** The two half-root values share a 15-bit field, which changes keygen's stopped oracle table and subsequent disclosures. Failed path trials and the charged winning replay must be carried through the security game. They cannot be replaced by independent samples of two matching children. The [stopped transcript proof](STOPPED.md) now preserves concrete pad and Merkle answers, failure results and charged replay under compatible table extensions. It does not bound the adaptive binding losses. The signer moment, joint all-message completeness, all-input machine refinement and the unmodified official checker remain open. Do not describe the timings or wire size as a scored result.
