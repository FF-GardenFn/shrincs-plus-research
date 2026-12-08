# Enum15 · fixed-target decoding for a 2,891-byte signature

**Question.** Can four WOTS digests carry enough of their Merkle siblings to shorten the 2,892-byte entry certified by the #338 archive and organizer receipt?

**Approach.** The signer searches for a digest that encodes both a legal digit vector and a fixed 15-bit sibling fragment. The verifier reconstructs the four fragments from the selected digests.

**Result.** The complete RV64IM images reproduced the 2,891-byte layout on two synthetic signatures. With an additional 16-bit message-gate fragment, Gate16 produced three 2,889-byte signatures.

**Status.** LOCAL, unfinished.

The results below concern the original standalone decoder. There is no full security certificate, universal machine bound or official score.

**Construction.** Two layers use 20 digits in base 65, with sum 524; the next two use 22 digits in base 43, with sum 402. All digits lie in `[0,w-1]`, and at most one may equal `w-2`. Index precisely those vectors in lexicographic order. Their counts, respectively, are 3,322,680,921,384,263,066,808,867,597,085,975 and 3,361,878,186,677,697,584,292,042,842,708,536. The executable counts match the two constants in the archived codebook and an independent count.

Interpret the low 136 bits of a public 256-bit answer as `32768*u+c`, with the upper 120 bits free. Reject unless `1 <= u <= 489*N`; otherwise the decoded vector index is `(u-1)//489` and the 15-bit sibling fragment is `c`. A signer searching for a particular fragment also rejects a mismatched `c` before looking up any vector. A verifier recovers `c` from the chosen digest. Reserving zero preserves rejection of the all-zero answer. In each of four designated siblings keep the high base-67 digit and the lowest 106 bits; restore the omitted middle 15 bits from the digest. [Wire.lean](Wire.lean) proves extraction and reconstruction in both directions for canonical fields.

**Security result and its limit.** For one fixed target and one fixed legal index, the accepted 256-bit answers are in bijection with 489 copy numbers and every 120-bit high limb. For one fixed target and all legal indices the domain also has an independent index in `Fin N`. Thus uniform success for a specified index/target pair is exactly `489/2^136`, and for any index with a specified target it is `489*N/2^136`. Omitting the condition on the target multiplies the latter probability by 32,768. XOR the carry only on accepted hash answers and fix all rejected answers. The resulting permutation on an addressed table preserves the first matching address and index for the correspondingly shifted, fixed targets, including repeated addresses. [Fiber.lean](Fiber.lean) proves this; the [native receipt](kernel.json) names both finite bijections. In the pinned parent's `Bgs4/Ext2899/BlindProjO2SiteCost.lean:1035`, the target is fixed by `sv` before the independent answer is sampled. Our proofs do not assert equality of the old and new public decoder laws, nor do they transfer the full adaptive security game. Connecting the ranking function to legal digit vectors for every rank remains open.

**Wire and budget.** The original fields leave 21,942 raw bits and 1,186 mixed-radix bits. Moving one parity bit from each of the two even counter ranges into the raw fields gives 21,944 raw and 1,184 mixed bits: 23,128 bits exactly. No padding byte is available. Under the 2,891-byte rules, the maxima are 578,200 cycles and 2,371 hash compressions. The parent's proven internal ceilings of 542,518 and 2,356 leave 35,682 net cycles and 15 compressions if every other path keeps its certified cost. These differences are allowances, not measurements of an integrated Enum15 verifier.

**RISC-V evidence.** [unrank.c](unrank.c) uses suffix-count prefix sums and at most six ordinary binary-search comparisons at each nonfinal digit. It treats the exceptional digit separately. The two tables total 619,712 bytes; the [component image](images/manifest.json) has 1,308 code bytes and 619,744 data bytes, below one MiB. This footprint must be charged to each complete image that embeds the tables. The [replay](vectors/receipt.json) compares 27 four-layer cases with an independent ranking direction, plus 111 exhaustively listed small vectors. A legal input taking all 480 ordinary search probes took 12,527 cycles for four calls. A SHA-256 first-hit example on four public synthetic frames took 12,390 decoder cycles after the answers were found. Zero, rank overflow, wrong targets and exceptional digits in the first, middle and last positions were included. None of these finite measurements is a universal cycle proof.

[Gate.lean](Gate.lean) checks the target comparison in the **emitted instructions** at PCs `0x1124..0x113c`, using the organizer's instruction semantics. On entry to this gate, public mode continues in four cycles, a matching fixed target continues in five, and a mismatch returns zero in seven without changing memory. The [machine receipt](machine.json) binds the statement to the complete 327-word instruction array and both image hashes. The theorem is valid for arbitrary embedded data. It starts after the range gate and does not cover the preceding admission test or the later unranking loop.

From the challenge directory, reproduce with:

```sh
python3 -B enum15/proof.py
python3 -B enum15/replay.py
python3 -B enum15/gateproof.py
```

The replay rebuilds the component and compares every image, input and output byte before checking the receipt. The two proof commands start with fresh module directories. The local machine proof uses source-pinned definitions from the challenge; it does not invoke the official checker. The [integrated replay](full/vectors/receipt.json) covers both complete signer/verifier images and the 37-word packing. Its observed costs do not certify all paths. The full adaptive security transfer and supported unchanged Linux checker are still required.
