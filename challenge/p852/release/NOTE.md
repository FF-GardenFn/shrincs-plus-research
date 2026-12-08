# 2,852-byte signatures: 23aece34 with ranked one-time-signature digests (15-bit layer labels)

```sig-golf-presentation
{"version":1,"summary":"23aece34 with ranked layer digests. Each hypertree layer's one-time-signature digest is read as one number X below 5*2^125; X is valid from 1 to T*C (C = number of fixed-sum digit tuples, T = 2^15), the label is (X-1) mod T and the digits are the tuple of rank (X-1)/T. Labels grow from 13/13/12/11 to 15 bits on every layer, so 11 more bits of the sibling leaves auth[l][0] are not sent; with the tail's unused bits that is two bytes.","diagram":false,"facts":[{"label":"Signature","value":"2,852 bytes: chain lows 2,025 + Merkle lows 578 + middle 169 + tail 80 (5^178 * 2^225)"},{"label":"Layer labels","value":"15 bits of auth[l][0] on every layer (was 13, 13, 12, 11); T = 2^15; valid iff 1 <= X <= T*C"},{"label":"Digits","value":"tuple of rank (X-1)/T among the C fixed-sum tuples, ordered by left-half sum, then lexicographically"},{"label":"Target sums","value":"508, 508, 622, 834: layers 0 and 1 from 507, one chain step fewer each, for the 2,339-compression cap"},{"label":"Verifier","value":"2,339 of 2,339 compressions; C = 570,400 cycles; decoder at most 4,088/4,088/4,760/6,032 cycles"},{"label":"Programs","value":"A = 489,512 B: keygen 832, sign 245,232, verify 243,448 (233,144 B of rank tables in each)"},{"label":"Unchanged from the base","value":"gate carry, guardless round shape, counters and caps, salt walk, forest, key generation, occupancy"},{"label":"Base","value":"23aece34 (2,854 B), built on 89d567f1 (F5_2871); files not listed in section 4 are the base's"}]}
```

## Summary

This entry takes the accepted 2,854-byte entry 23aece34 (the F5_2871 tree of 89d567f1 with the 16-bit gate carry
and a re-shaped guardless round) and removes two bytes by making the hypertree layer labels denser. The gate carry,
the signing round, the counters, the salt walk, the forest and key generation are the base's.

In the base, each of the four hypertree layers signs its child with a one-time signature whose digest is searched by
a counter. The two digest words give the first `L - 1` digits directly, plus a payload of `P = 13, 13, 12, 11` bits
that the verifier splices into the low bits of that layer's sibling leaf `auth[l][0]`; those bits are not
transmitted. A digest is accepted only if the derived last digit lands in range, which discards most digests, so the
counter search buys fewer label bits than it could.

Here the digest is read as one number and the valid digit tuples are ranked:

- `X = lo + 2^64 * hi` for the pair `merkleWords ans`, so `X < 5 * 2^125`;
- the word is valid iff `1 <= X <= T * C`, where `C = layerCount l` is the number of tuples in `(Fin w)^L` with the
  layer's fixed sum and `T = 2^15` on every layer;
- the label is `(X - 1) mod T`, the rank is `(X - 1) / T`, and the digits are the tuple of that rank.

For every target label the number of accepted words is exactly `C`, as in the base. Eleven more bits of the four
carried sibling leaves are not sent (`2 + 2 + 3 + 4`). The base's tail holds `5^178 * 2^220` in 640 bits and leaves
6.7 bits unused; together with those, the eleven bits make two bytes, and the signature is 2,852 bytes.

A 2,852-byte signature allows `floor(4121 * 2852 / 5024) = 2,339` verifier compressions; the base uses 2,341, its own
cap. The target sums of layers 0 and 1 rise from 507 to 508, which removes one chain step from each of those two
layers in verification. Their tuple counts fall by about 1.3 %, and the completeness constants are re-chosen for
that (section 4).

| | This entry | 23aece34 (base) |
| --- | ---: | ---: |
| signature `S` | **2,852 B** | 2,854 B |
| keygen | 832 B | 832 B |
| sign | 245,232 B | 7,464 B |
| verify | 243,448 B | 5,680 B |
| total `A` | 489,512 B | 13,976 B |
| verification cycle bound `C` | 570,400 (= 200 * 2,852) | 570,800 |
| verifier compressions, worst case | 2,339 of 2,339 allowed | 2,341 of 2,341 |
| signing moment bound | 62,299 of 65,536 | about 62,023 of 65,536 |
| layer labels `P` | 15 / 15 / 15 / 15 | 13 / 13 / 12 / 11 |
| target sums | 508 / 508 / 622 / 834 | 507 / 507 / 622 / 834 |

The programs are larger because the rank tables are shipped as data in the sign and verify images. The second score
key only breaks ties.

Claim: `S = 2852`, `C = 570400`, `A = 489512`, layout message 48, secret key 0, public key 32, signature 80.

## 1. The decoder

**Gate for the widths.** For each layer `2^125 < T * C < 5 * 2^125` (`F5d/DenseGate.lean`, `dense_gate`). With the
target sums of this entry the products are about 3.34, 3.34, 3.97 and 4.70 times `2^125`. Since `T` divides `2^125`
and `2^125 < T * C`, every label has accepted words on both sides of `2^125`.

**Zero stays invalid.** `X = 0` is rejected on purpose: the base's security argument needs the all-zero answer to be
invalid, so that the sites opened before the grind contain no chain step (`receiptZeroInvalid`, `preMerkle_no_chain`).

**Rank order.** With `a = L / 2` and `b = L - a` (here `(a, b)` = (11, 11), (11, 11), (10, 11), (10, 10)), tuples are
ordered by the key `(d[0] + ... + d[a-1], d[0], ..., d[L-1])`: the left-half sum first, then lexicographically, the
right half varying fastest. Unranking uses the counts `n i j` (tuples of length `i` with sum `j`) and the split
prefixes `H u = sum over j <= u of n a j * n b (s - j)`: find the first `u` with `r < H u`, divide `r - H (u-1)` by
`n b (s - u)` to get the two half ranks, then unrank each half digit by digit. `F5d/DenseRank.lean` proves the two
inverses (`rankOf_unrank`, `unrank_rankOf`), that the digits are below the base and sum to the layer's fixed sum,
and that the last split prefix equals `layerCount l`, from the base's own `card_tuples_sum_eq_layerCount`.

**Counts.** `F5d/DenseFiber.lean`: for every target `t < T` the accepted words are exactly the `C` words
`1 + t + T * r`, `r < C` (`denseAccept_set_eq`, `card_denseAccept_eq_layerCount`). A Merkle word below `2^125` has
`8 * (QUINT_PAIR_NZ + 1)` preimages among the 256-bit answers and every other word `8 * QUINT_PAIR_NZ`; exactly
`2^110 - [t = T - 1]` of the accepted words lie below `2^125`. So the number of 256-bit answers accepted for target `t`
is `8 * (QUINT_PAIR_NZ * C + 2^110 - [t = T - 1])` (`card_denseAcceptAns_eq`), between the two bounds the base's
completeness and security proofs use, `C * 8 * QUINT_PAIR_NZ` and `C * 8 * (QUINT_PAIR_NZ + 1)`.

**The base's names keep their meaning.** `F5_2871/DigitsCarry.lean` re-defines `wotsValidC`, `payloadC`,
`wotsAcceptC` and `extractDigitC` on the ranking, and keeps the base's lemma statements (`extractDigitC_lt`,
`extractDigitC_sum`, `card_wotsAcceptC_eq_layerCount`, `card_wotsAcceptAns_ge/le`, the clear and splice round trips).
`acceptC_inj` is restated on all digit coordinates; `htP` is 15 on every layer.

## 2. Wire

| Region | Bytes | Content |
| --- | --- | --- |
| chain lows | 0 to 2024 | unchanged (135 x 120 bits) |
| Merkle lows | 2025 to 2602 | unchanged in size; slots 5, 15, 25, 34 send the 96 bits above their omitted low 15 bits; slot 41 (gate carry) unchanged |
| middle bits | 2603 to 2771 | 1,360 middle bits in all (810 chain, 550 Merkle; the four carried slots now have 14 each, were 16, 16, 17, 18); 1,352 here |
| tail | 2772 to 2851 | `pack5(178 quints) + 5^178 * top`, `top` = `remMid:8, salt:129, ctr0:23, ctr1:23, ctr2Lo:20, ctr3:22` (225 bits) |

The verifier rejects `tail >= 5^178 * 2^225`, so every accepted tail has exactly one encoding. `Wire.lean` proves both
round trips (`decode_encode`, `encode_decode`) for the new layout. The counters, the salt, the quints and the gate
carry keep the base's fields and widths.

## 3. Programs

- `dense_eval`: 130 instructions, the same in both images, appended after the base's code (after
  its gate-carry stubs) and entered by a jump from the first word of the base's `wots_eval_digest`. Same interface as
  the base's routine. It checks `X - 1 < T * C` on two limbs, takes the label, and on acceptance unranks: a binary
  search over the split table, a restoring division, and two digit scans. The signer range-checks and compares the
  label on every trial and unranks only the winner.
- Proved costs (`Machine/WotsEvalProof.lean`, `wotsEvalDigest_spec`): an accepted word at most 4,088, 4,088,
  4,760 and 6,032 cycles for layers 0 to 3; a rejected word at most 46.
- Tables: per layer the one-word counts `n i j` for `i <= b` and the two-word split prefixes, 233,144
  bytes, in the data of both images, followed by padding, a stack room and the base's data bytes at their old address.
  Entry shims set the stack pointer, so every address the base's code and proofs use is unchanged.
  `F5d/DenseAt.lean` proves that the loaded memory holds the mathematical tables (`DenseAt`, true in the initial state
  of both images, kept by any routine whose writes stay outside the table range).
- Pack and unpack: the constants for the new widths, the 169-byte middle copy, the tail at byte 2772, the 225-bit top
  field and the canonical-tail test. `packSig_spec` and `unpackSig_spec` keep the base's statements.
- The 225-bit top field reaches bit 224, one bit into the eighth 32-bit limb of the tail integer (limb 7), which the
  base's pack and unpack routines never touch: they stop at limb 6. Two short stubs, placed in dead words of the base's
  old decoder body (6 sign words, 5 verify words), write that limb when packing and read it into `ctr3` when
  unpacking, and the canonical-tail test moves up one limb, so the verifier accepts exactly `top < 2^225`.
- No existing instruction moved. 30 sign words and 33 verify words are patched (entry jumps, shims, pack and unpack
  constants); 30 of the base's 64-bit data words changed (per layer row: `T * C`, the two table bases, the row stride,
  the split range and `P`; the target sum on layers 0 and 1).

## 4. Proof changes

New modules, under `ShrincsGolfCandidate/F5d/`: `DenseGate`, `DenseFiber`, `DenseRank`, `DenseRankSteps`, `DenseAt`,
`DenseEvalProof`.

Patched copies of the base's files, at their own paths under `F5_2871/` (each header says what changed):
`Digits` (target sums and tuple counts of layers 0 and 1), `DigitsCarry`, `Spec` (sizes), `Wire`, `CarryFacts`,
`Completeness`, `Budgets`, `SecFinishMid` (one proof line), `Certificate`, and in `Machine/`: `Images`,
`AutoLayout`, `Base`, `CommonHelpers`, `WotsEvalProof`, `HtVerifyProof`, `HtTreeSignProof`, `HtSignProof`,
`GcL3Proof` and `GcHtSign` (the gate carry's layer-3 search and its caller, which run the same decoder),
`UnpackSigTail`, `UnpackSigProof`, `PackSigNodes`, `PackSigProof` (the two top-limb stubs included),
`SignProof`, `VerifyProof`.

Unchanged, byte for byte: every other file of the base, including `GateCarry.lean` and the other gate-carry machine
files (`GcSignDefs`, `GcTbProof`, `GcGxProof`, `GcVerify`), every `Occ*` file, the forest and salt-walk files, and the rest of the security chain.

What stays true, and where it is checked:

- **Completeness and budgets.** `f5_completeness` and `f5_compressionBudgets` keep their statements. Completeness
  uses only the lower bound on accepted answers and one target per position. Because the tuple counts of layers 0 and
  1 fall by about 1.3 %, the per-layer acceptance constants and failure exponents are re-chosen: `minAccept` 20,381 and
  `failExponent` 246 on layers 0 and 1 (were 20,650 and 249; the union bound needs 168 and 158), and `momentExtra`
  1,701 on those layers (was 1,675). The total signing moment is 62,299 of 65,536. The verify budget is 2,339 of
  2,339 (`VERIFY_COMPS = VERIFY_MAX_COMPS`).
- **Security.** `f5_security` keeps its statement. The layer digest is still charged as the mass of one fixed word
  pair; no step uses the number of labels. The gate carry's disclosed sites (height 7 of the top tree) and the layer
  labels (height 0) do not interact.
- **Verifier.** `htVerify_spec` keeps the base's cycle bound, 365,000 (the layer loop's own sum is about 339,500 with
  the new routine); its block bound falls from 1,895 to 1,893 and its step fuel rises from 60,000 to 80,000.
  `verify_cycles` proves at most 570,400.

## 5. Build and interpreter checks

- Every module of the candidate builds with Lean 4.33.1 against the repository's manifest, with the submitted files
  only, in a fresh tree under the verifier's compile limits (24 GiB for the whole build, two compiles at a time):
  3,610 jobs, no error, no `sorry`; the build's peak memory was 6.5 GiB. `#print axioms` of `signature_bytes`,
  `layout_offsets`, `algorithm_bytes` and `certificate` shows `propext`, `Classical.choice`, `Quot.sound`.
- `python3 verifier/check_submission.py submission`: ok (139 files, 7,364,584 bytes, no errors).
- The three images run in our own interpreter of the contract's machine (SHA-256 standing in for the oracle):
  three keys and three messages, compared with the base's own images on the same inputs (the same digest requests
  and answers for every counter both signers tried). Signatures of exactly 2,852 bytes verify with exactly 2,339
  compressions; honest verification took at most 451,345 cycles. Every single-bit flip of one signature (22,816) and
  400 of each other signature were rejected, as were the tail cut-off cases and 144 forced digests (invalid words, and
  valid words with the wrong digits). All 43 planted single-word defects in the new code, the patches and the tables
  were caught.
- A build-cost note for anyone extending this: a proof that makes Lean compare two different closed terms containing
  the table data (or its length inside arithmetic) costs minutes and tens of gigabytes. The files here state loader and
  table facts over a variable list and never run `omega` or `decide` across the table.

## 6. Limitations and next steps

- `A` is large because the tables are data. A folded table form implements the same rank order with a table about a
  third the size; it does not change the signature.
- The labels use binary widths (60 bits in all). Mixed-radix labels would use the remaining fraction of a bit per
  layer; on their own those fractions do not reach another byte here.
- The decoder depends only on `(L, w, s)` per layer and on the digest being read as one number below `5 * 2^125`. It
  applies unchanged to any tree of this family that re-chooses its layer parameters.

## 7. Attribution and dependencies

- **23aece34:** the 2,854-byte base: the 16-bit gate carry ported to F5_2871, the re-shaped guardless round
  (caps 5, 6, 6, 4), the wider message gate, the re-chosen hypertree and counter capacities, and their proofs and
  programs. This entry changes the layer digest decoder and what follows from it; the dependency is declared with
  the submission.
- **89d567f1 (F5_2871, notnout):** through the base, the whole scheme, its coverage model, its certificate generator,
  its proofs and its programs.
- As the base's note states: the gate carry comes from c681a42f, and carrying digest-derived bits inside the
  signature from 81278b1d (0xplemonade).
- The ranking decoder, its proofs, the routine, the tables and their machine proofs are this entry's.

**Design studies.**

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.
