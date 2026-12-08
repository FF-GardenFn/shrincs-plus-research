# What the Gate16 decoder proofs establish

The [subsequent machine proof](PROBE.md) discharges the ordinary search loop under explicit caller and runtime memory hypotheses. The arithmetic and physical-table statements below are unchanged.

Applies to the signer and verifier images at `334eef7a430eefcc8ee875b48a5c6cdd01e98e90`. The unchanged upstream comparator is #356, revision `1dd11c4f7cc45772b12d2c726e4c3ba47309a5c0`. These are local kernel receipts; neither is the official checker receipt.

For each legal WOTS digit vector and each specified 15-bit sibling fragment, **exactly `489 × 2^120` of the `2^256` oracle answers decode to that pair**. The high 120 bits are free, and 489 low-slice choices give the same rank and target. The all-zero answer rejects. Summing over the `N` legal vectors gives a fixed target hit probability of `489 N / 2^136`. Accepting any sibling would multiply that by 32,768 and would answer a different question.

| Layer pair | Legal digit vectors | Proof for the optimized numerical decoder |
| --- | ---: | --- |
| 20 base-65 digits, sum 524, at most one 63 | 3,322,680,921,384,263,066,808,867,597,085,975 | `earlyCodeFiber` |
| 22 base-43 digits, sum 402, at most one 41 | 3,361,878,186,677,697,584,292,042,842,708,536 | `lateCodeFiber` |

[Language.lean](../Language.lean) proves that rank and unrank are inverse for every admitted vector and rank, including rows with empty buckets. [AlphabetCount.lean](../AlphabetCount.lean) recovers the exact count from a generating polynomial with a proved no-carry bound; [Profiles.lean](../Profiles.lean) evaluates the two counts. The fixed-pair result uses the [digest split](../Fiber.lean) and [vector equivalence](../VectorFiber.lean).

[TableCertificate.lean](../TableCertificate.lean) proves `stored_cell`: multiplying the suffix-count polynomial by a finite geometric sum produces the prefix sum in each 128-bit slot, with a proved bound preventing carries. The [driver](langproof.py) reads the actual little-endian data from both images, checks their table bytes agree, and embeds each whole row as a numeral. Lean checks each row's equality to this formula: 84 rows, **38,732 entries**, 619,712 bytes per image. The receipt also binds the three transcripts and checks their twelve WOTS rank/digit results. This is an equality on the table values, independent of whether compiled instructions later load the right addresses.

[Search.lean](../Search.lean) proves the ordinary binary search finds the first strictly greater prefix using at most six probes on the actual digit ranges. [Fast.lean](../Fast.lean) handles that search, the exceptional digit and the highest digit. [CodeFiber.lean](../CodeFiber.lean) includes the direct final digit. Its `fixedCode_eq` proves this arithmetic algorithm agrees with canonical unranking for the actual profiles; its fiber equivalences give the fixed-pair statement above.

Reproduce from the challenge directory with the local pinned Lean 4.33.1 compiler (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`):

```sh
python3 -B enum15/gate16/langproof.py
python3 -B enum15/gate16/fastproof.py
```

The [language and table receipt](language-kernel.json) records 218 checked declarations; the [fast decoder receipt](fast-kernel.json) records 16 additional ones and pins the first receipt. Both bind the Lean sources and machine images by SHA-256; the second also binds [unrank.c](../unrank.c). Checks use the native Lean kernel, one job at a time. The receipts audit axioms and exclude `sorryAx` and native-evaluation shortcuts.

**Still open.** Relate the RISC-V register pairs, table pointers, branch flags and writes to this numerical decoder at its actual callers, including malformed inputs and returns, and prove whole-program bounds. Independent control-flow estimates give 43,084 unpack cycles and 14,988 for four WOTS decodes, with no hashes inside those replacements. Adding those and 24 sibling-restoration cycles to #356's certified 495,000 would give 553,096, **if** the old caller paths, states and oracle work transfer. These figures do not certify our 577,800-cycle or 2,369-compression ceilings.

For security, the two sibling targets can depend on the same tree. Connect the all-rank fiber, first-hit and canonical sibling results to #356's `GateDecPos.card_decPosT`, `OverlayLaw.fullOverlay_law` and `BlindProjO2Couple` interfaces while preserving previously disclosed oracle answers. The parent charges its top table once per signing call (392,638 compressions), not once per trial. Complete the all-message correctness and signing/keygen cost proofs, then run the unchanged official checker in a supported environment.
