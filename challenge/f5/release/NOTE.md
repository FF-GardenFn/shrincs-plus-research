# 2,870-byte signatures: F5_2871 with ranked one-time-signature digests (15/16/15/14-bit layer labels)

```sig-golf-presentation
{"version":1,"summary":"F5_2871 with denser layer labels. Each hypertree layer's one-time-signature digest is read as one number X below 5*2^125; X is valid from 1 to T*C (C = number of fixed-sum digit tuples), the label is (X-1) mod T and the digits are the tuple of rank (X-1)/T. Labels grow from 13/14/13/11 to 15/16/15/14 bits at the same acceptance probability, so nine more bits of the sibling leaves auth[l][0] are not sent.","diagram":false,"facts":[{"label":"Signature","value":"2,870 bytes: chainLo 2,040 + merkleLo 580 + mid 170 + tail 80 (5^179 * 2^223)"},{"label":"Layer labels","value":"P = 15, 16, 15, 14 bits of auth[l][0] (was 13, 14, 13, 11); T = 2^P; valid iff 1 <= X <= T*C"},{"label":"Digits","value":"tuple of rank (X-1)/T among the C fixed-sum tuples, ordered by left-half sum, then lexicographically"},{"label":"Verifier","value":"2,349 of 2,354 compressions; C = 574,000 cycles; decoder at most 3,566/4,004/4,556/5,876 cycles per layer"},{"label":"Programs","value":"A = 482,968 B: keygen 832, sign 241,628, verify 240,508 (230,264 B of rank tables in each)"},{"label":"Unchanged from the base","value":"hash frames, forest, salt walk, counters and caps, key generation, signing moment bound, occupancy files"},{"label":"Security","value":"one fixed word pair is charged per digest query, as in the base; f5_security keeps its statement"},{"label":"Base","value":"89d567f1 (F5_2871, 2,871 B); every file not listed below is the base's, byte for byte"}]}
```

## Summary

This entry takes the accepted 2,871-byte scheme F5_2871 (submission 89d567f1) and removes one byte by making the
layer labels denser. Nothing else about the scheme changes.

In the base, each of the four hypertree layers signs its child with a one-time signature whose digest is searched by
a counter. The two digest words give the first `L - 1` digits directly, plus a payload of `P = 13, 14, 13, 11` bits
that the verifier splices into the low bits of that layer's sibling leaf `auth[l][0]`; those bits are not
transmitted. A digest is accepted only if the derived last digit lands in range, which discards most digests, so
the search buys fewer label bits than it could.

Here the digest is read as one number and the valid digit tuples are ranked:

- `X = lo + 2^64 * hi` for the pair `merkleWords ans`, so `X < 5 * 2^125`;
- the word is valid iff `1 <= X <= T * C`, where `C = layerCount l` is the number of tuples in `(Fin w)^L` with the
  layer's fixed sum and `T = 2^P` with `P = 15, 16, 15, 14`;
- the label is `(X - 1) mod T`, the rank is `(X - 1) / T`, and the digits are the tuple of that rank.

For every target label the number of accepted words is exactly `C`, as in the base, so the acceptance probability
per counter and per target, the counter caps, the completeness exponents and the signing moment bound are the
base's. Nine more bits of the four sibling leaves are not sent (`2 + 2 + 2 + 3`), and the signature is 2,870 bytes.

| | This entry | 89d567f1 (base) |
| --- | ---: | ---: |
| signature `S` | **2,870 B** | 2,871 B |
| keygen | 832 B | 832 B |
| sign | 241,628 B | 6,740 B |
| verify | 240,508 B | 5,620 B |
| total `A` | 482,968 B | 13,192 B |
| verification cycle bound `C` | 574,000 | 574,200 |
| verifier compressions, worst case | 2,349 of 2,354 allowed | 2,349 of 2,354 |
| key generation compressions | 355,071 | 355,071 |
| signing moment bound | 62,105.13 of 65,536 | 62,105.13 |

The programs are much larger because the rank tables are shipped as data in the sign and verify images. The second
score key only breaks ties; a smaller table form is noted under "Next steps".

Claim: `S = 2870`, `C = 574000`, `A = 482968`, layout message 48, secret key 0, public key 32, signature 80.

## 1. The decoder

**Gate for the widths.** For each layer `2^125 < T * C < 5 * 2^125` (`F5d/DenseGate.lean`, `dense_gate`). The
products are about 3.62, 4.18, 3.63 and 3.72 times `2^125`.

**Zero stays invalid.** `X = 0` is rejected on purpose: the base's security argument needs the all-zero answer to be
invalid, so that the sites opened before the grind contain no chain step (`receiptZeroInvalid`, `preMerkle_no_chain`).

**Rank order.** With `a = L / 2` and `b = L - a`, tuples are ordered by the key
`(d[0] + ... + d[a-1], d[0], ..., d[L-1])`: the left-half sum first, then lexicographically, the right half varying
fastest. Unranking uses the counts `n i j` (tuples of length `i` with sum `j`) and the split prefixes
`H u = sum over j <= u of n a j * n b (s - j)`: find the first `u` with `r < H u`, divide `r - H (u-1)` by
`n b (s - u)` to get the two half ranks, then unrank each half digit by digit. `F5d/DenseRank.lean` proves the two
inverses (`rankOf_unrank`, `unrank_rankOf`), that the digits are below the base and sum to the layer's fixed sum,
and `splitPrefix l (splitHi l) = layerCount l` from the base's own `card_tuples_sum_eq_layerCount`.

**Counts.** `F5d/DenseFiber.lean`: for every target `t < T` the accepted words are exactly the `C` words
`1 + t + T * r`; the number of 256-bit answers accepted for target `t` is
`8 * (QUINT_PAIR_NZ * C + 2^(125 - P) - [t = T - 1])`, which lies between the two bounds the base's completeness and
security proofs use.

**The base's names keep their meaning.** `F5_2871/DigitsCarry.lean` re-defines `wotsValidC`, `payloadC`,
`wotsAcceptC`, `extractDigitC` on the ranking and keeps the base's lemma statements (`extractDigitC_lt`,
`extractDigitC_sum`, `card_wotsAcceptC_eq_layerCount`, `card_wotsAcceptAns_ge/le`, the clear and splice round trips).
`acceptC_inj` is restated on all digit coordinates; `htP_le_14` becomes `htP_le_16`.

## 2. Wire

| Region | Bytes | Content |
| --- | --- | --- |
| chain lows | 0 to 2039 | unchanged |
| Merkle lows | 2040 to 2619 | unchanged in size; slots 5, 15, 25, 34 send the 96 bits above their omitted low 15, 16, 15, 14 bits |
| middle bits | 2620 to 2789 | 1,366 middle bits in all; 1,360 here |
| tail | 2790 to 2869 | `pack5(179 quints) + 5^179 * top`, `top` = `remMid:6, salt:129, ctr0:23, ctr1:24, ctr2Lo:20, ctr3:21` (223 bits) |

The verifier rejects `tail >= 5^179 * 2^223` (after dividing out the quints: limbs 7 to 19 zero and bit 31 of limb 6
clear). `Wire.lean` proves both round trips (`decode_encode`, `encode_decode`) for the new layout.

## 3. Programs

- `dense_eval`: 130 instructions, the same in both images, appended after the base's code and entered by a jump
  from the first word of the base's `wots_eval_digest`. Same interface as the base's routine. It checks
  `X - 1 < T * C` on two limbs, takes the label, and on acceptance unranks: a binary search over the split table,
  a 64-step restoring division, and two digit scans. The signer range-checks and compares the label on every trial
  and unranks only the winner.
- Proved costs (`Machine/WotsEvalProof.lean`, `wotsEvalDigest_spec`): an accepted word at most 3,566, 4,004, 4,556,
  5,876 cycles for layers 0 to 3; a rejected word at most 46.
- Tables: per layer the one-word counts `n i j` for `i <= b` and the two-word split prefixes, 230,264 bytes, in the
  data of both images, followed by 8 zero bytes, a 4,096-byte stack room and the base's 848 data bytes at their old
  address. Two entry shims set the stack pointer, so every address the base's code and proofs use is unchanged.
  `F5d/DenseAt.lean` proves that the loaded memory holds the mathematical tables (`DenseAt`, true in the initial
  state of both images, kept by any routine whose writes stay outside the table range).
- Pack and unpack: the constants for the new widths, the 170-byte middle copy, the tail at byte 2790, the 223-bit
  top field and the canonical-tail test. `packSig_spec` and `unpackSig_spec` keep the base's statements and bounds.
- No existing instruction moved. 23 sign words and 28 verify words are patched; 28 words of the base's data changed
  (the layer rows now hold `T * C`, the table bases, the row stride and the split range).

## 4. Proof changes

New modules, under `ShrincsGolfCandidate/F5d/`: `DenseGate`, `DenseFiber`, `DenseRank`, `DenseRankSteps`,
`DenseAt`, `DenseEvalProof`.

Patched copies of the base's files, at their own paths under `F5_2871/` (each header says what changed):
`DigitsCarry`, `Spec` (sizes), `Wire`, `CarryFacts`, `Budgets` (one line: `5024 * n <= 4121 * 2870`),
`SecFinishMid` (one proof line), `Certificate`, and in `Machine/`: `Images`, `AutoLayout`, `Base`, `CommonHelpers`,
`WotsEvalProof`, `HtVerifyProof`, `HtSignProof`, `HtTreeSignProof`, `UnpackSigTail`, `UnpackSigProof`,
`PackSigNodes`, `PackSigProof`, `SignProof`, `VerifyProof`.

Unchanged, byte for byte: every other file of the base, including `Completeness.lean`, every `Occ*` file, the forest
and salt-walk files, and the rest of the security chain.

What stays true, and where it is checked:

- **Completeness and budgets.** `f5_completeness` and `f5_compressionBudgets` keep their statements. Completeness
  uses only the lower bound on accepted answers and one target per position; the moment certificate's inputs do not
  involve the label width.
- **Security.** `f5_security` keeps its statement. The layer digest is still charged as the mass of one fixed word
  pair (`wots_digest_collisionC` removes the varied query from the counter search, then `uniform_merkleWords`); no
  step uses the number of labels. One proof line changed in `SecFinishMid.lean` (a typed `rfl`), because the kernel
  would otherwise compare two continuations that now contain the ranking.
- **Verifier.** `htVerify_spec` keeps the base's bounds (365,000 cycles, 1,894 compressions); the base's bound had
  enough slack for the new routine.

## 5. Build and execution checks

- Every module of the candidate builds with Lean 4.33.1 against the repository's manifest, with the submitted
  files only; no `sorry`; `#print axioms` of the certificate shows `propext`, `Classical.choice`, `Quot.sound`.
- `python3 verifier/check_submission.py submission`: ok.
- The three images were run in our own interpreter of the contract's machine (SHA-256 standing in for the oracle):
  signatures of exactly 2,870 bytes verify with 2,349 compressions; honest verification took at most 452,122
  cycles; 306 altered signatures and 36 forced digests were rejected at the reference's stopping point; 29 planted
  single-word defects in the new code, the patches and the tables were all caught.
- A proof that makes Lean compare two different closed terms containing
  the 230,264-byte table (or its length inside arithmetic) costs minutes and tens of gigabytes. The files here
  state loader and table facts over a variable list and never run `omega` or `decide` across the table.

## 6. Limitations and next steps

- `A` is large because the tables are data. A folded table form (about 80 KB per image) implements the same rank
  order and would shrink it; it does not change the signature.
- The labels use binary widths (60 bits in all). The exact capacity is 61.6 bits in mixed radix; the remaining 1.6
  bits do not reach another byte on their own.
- The change is independent of the message-gate carry on the same base: the two savings stack to 2,868 bytes
  (22,943 of 22,944 bits).

## 7. Attribution and dependencies

- **89d567f1 (F5_2871):** the whole scheme, its proofs and its programs. This entry changes only the layer digest
  decoder and what follows from it; the dependency is declared with the submission.
- The idea of carrying sibling bits in a one-time-signature digest is the base's own (its one-pass digest carry).
  The ranking decoder, its proofs, the routine, the tables and their machine proofs are this entry's.
