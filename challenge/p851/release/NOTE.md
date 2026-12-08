# 2,851-byte signatures: 5e052658 with ranked one-time-signature digests (15-bit layer labels)

```sig-golf-presentation
{"version":1,"summary":"5e052658 with ranked layer digests. Each hypertree layer's one-time-signature digest is read as one number X below 5*2^125; X is valid from 1 to T*C (C = number of fixed-sum digit tuples, T = 2^15), the label is (X-1) mod T and the digits are the tuple of rank (X-1)/T. Labels grow from 13/13/12/11 to 15 bits on every layer, so 11 more bits of the sibling leaves auth[l][0] are not sent and the middle region loses a byte.","diagram":false,"facts":[{"label":"Signature layout","value":"chainLo 2,025 B + merkleLo 578 B + mid 59 B + tail 189 B (155^177 * 106964 * 2^204 < 2^1512)"},{"label":"Layer labels","value":"15 bits of auth[l][0] on every layer (was 13, 13, 12, 11); T = 2^15; valid iff 1 <= X <= T*C"},{"label":"Digits","value":"tuple of rank (X-1)/T among the C fixed-sum tuples, ordered by left-half sum, then lexicographically"},{"label":"Target sums","value":"507, 508, 624, 834: layer 1 from 507, one chain step fewer, for the 2,338-compression cap"},{"label":"Verifier","value":"2,338 of 2,338 compressions; C = 570,200 cycles; decoder at most 4,082/4,088/4,772/6,032 cycles"},{"label":"Programs","value":"A = 491,472 B: keygen 832, sign 246,180, verify 244,460 (233,128 B of rank tables in each)"},{"label":"Unchanged from the base","value":"radix-155 node map, H_msg gate 1,671, mixed-radix counters, gate carry, salt walk, forest"},{"label":"Base","value":"5e052658 (2,852 B), on 23aece34 and 89d567f1 (F5_2871); files not listed in section 4 are the base's"}]}
```

## Summary

This entry takes the 2,852-byte entry 5e052658 and removes one byte by making the hypertree layer labels denser. The
base's radix-155 node map, its rate split and H_msg gate, its mixed-radix counters, its 189-byte tail and its pack and
unpack routines are kept. So are the gate carry, the re-shaped guardless round, the salt walk and the forest that it
takes from 23aece34.

In the base, each of the four hypertree layers signs its child with a one-time signature whose digest is searched by
a counter. The two digest words (the base's `digestNodeM` parse, the radix-5 Merkle form, which the base keeps for
digests) give the first `L - 1` digits directly, plus a payload of `P = 13, 13, 12, 11` bits that the verifier
splices into the low bits of that layer's sibling leaf `auth[l][0]`; those bits are not transmitted. A digest is
accepted only if the derived last digit lands in range, which discards most digests, so the counter search buys
fewer label bits than it could.

Here the digest is read as one number and the valid digit tuples are ranked:

- `X = lo + 2^64 * hi` for the pair `merkleWords ans = packNodeM (digestNodeM ans)`, so `X < 5 * 2^125`;
- the word is valid iff `1 <= X <= T * C`, where `C = layerCount l` is the number of tuples in `(Fin w)^L` with the
  layer's fixed sum and `T = 2^15` on every layer;
- the label is `(X - 1) mod T`, the rank is `(X - 1) / T`, and the digits are the tuple of that rank.

For every target label the number of accepted words is exactly `C`, as in the base. Eleven more bits of the four
carried sibling leaves are not sent (`2 + 2 + 3 + 4`): their middle fields shrink from `24 - P` to 9 bits each, the
middle bits fall from 486 to 475, and the middle region from 60 to 59 bytes. The three middle bits left over move
into the tail's binary part, which shrinks from 207 to 204 bits; the tail stays 189 bytes with about 3.4 bits spare.
The signature is 2,851 bytes.

A 2,851-byte signature allows `floor(4121 * 2851 / 5024) = 2,338` verifier compressions; the base uses 2,339. The
target sum of layer 1 rises from 507 to 508, which removes one chain step from that layer in verification. Its tuple
count falls by about 1.3 %, and that layer's completeness and signing constants are re-chosen (section 4).

| | This entry | 5e052658 (base) |
| --- | ---: | ---: |
| signature `S` | **2,851 B** | 2,852 B |
| keygen | 832 B | 832 B |
| sign | 246,180 B | 8,428 B |
| verify | 244,460 B | 6,708 B |
| total `A` | 491,472 B | 15,968 B |
| verification cycle bound `C` | 570,200 (= 200 * 2,851) | 570,400 |
| verifier compressions, worst case | 2,338 of 2,338 allowed | 2,339 of 2,339 |
| layer labels `P` | 15 / 15 / 15 / 15 | 13 / 13 / 12 / 11 |
| target sums | 507 / 508 / 624 / 834 | 507 / 507 / 624 / 834 |
| signing moment | about 64,953 of 65,536 | about 64,810 of 65,536 |

The programs are larger because the rank tables are shipped as data in the sign and verify images. The second score
key only breaks ties.

Claim: `S = 2851`, `C = 570200`, `A = 491472`, layout message 48, secret key 0, public key 32, signature 80.

## 1. The decoder

**Gate for the widths.** For each layer `2^125 < T * C < 5 * 2^125` (`F5d/DenseGate.lean`, `dense_gate`). With the
target sums of this entry the products are about 3.38, 3.34, 3.85 and 4.70 times `2^125`. Since `T` divides `2^125`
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
`1 + t + T * r`, `r < C` (`denseAccept_set_eq`, `card_denseAccept_eq_layerCount`). Through the base's digest parse
`digestNodeM`, a word below `2^125` has `8 * (QUINT_PAIR_NZ + 1)` preimages among the 256-bit answers and every other
word `8 * QUINT_PAIR_NZ`; exactly `2^110 - [t = T - 1]` of the accepted words lie below `2^125`. So the number of
256-bit answers accepted for target `t` is `8 * (QUINT_PAIR_NZ * C + 2^110 - [t = T - 1])` (`card_denseAcceptAns_eq`),
between the two bounds the base's completeness and security proofs use, `C * 8 * QUINT_PAIR_NZ` and
`C * 8 * (QUINT_PAIR_NZ + 1)`. The radix-155 node map and the rate split do not enter: digests keep the radix-5 parse.

**The base's names keep their meaning.** `F5_2871/DigitsCarry.lean` re-defines `wotsValidC`, `payloadC`,
`wotsAcceptC` and `extractDigitC` on the ranking, and keeps the base's lemma statements (`extractDigitC_lt`,
`extractDigitC_sum`, `card_wotsAcceptC_eq_layerCount`, `card_wotsAcceptAns_ge/le`, the clear and splice round trips).
`acceptC_inj` is restated on all digit coordinates; `htP` is 15 on every layer.

## 2. Wire (2,851 bytes = 22,808 bits)

| Region | Bytes | Content |
| --- | --- | --- |
| chainLo | 0 to 2024 | unchanged (135 x 120 bits) |
| merkleLo | 2025 to 2602 | unchanged in size; slots 5, 15, 25, 34 send the 96 bits above their omitted low 15 bits; the gate node (16 bits) unchanged |
| mid | 2603 to 2661 | bits 0 to 471 of the 475 middle bits: one bit per chain node, 8 bits per uncarried Merkle node, 9 bits per carried node |
| tail | 2662 to 2850 | one little-endian integer `T < 155^177 * 106964 * 2^204` (about `2^1508.58`) |

The tail is the base's: `T = sum over i < 177 of sym_i * 155^i + 155^177 * (ctrHi + 106964 * topBits)`, where
`topBits` now has 204 bits (the 129-bit salt, the four 18-bit counter lows and the three leftover middle bits). Tails
at or above the bound are rejected, so every accepted tail has exactly one encoding. `Wire.lean` proves both round
trips (`decode_encode`, `encode_decode`) for the new layout. The node symbols, the counters, the salt and the gate
carry keep the base's fields and widths.

## 3. Programs

- `dense_eval`: 130 instructions, the same in both images, appended after the base's code (after
  its new pack and unpack routines) and entered by a jump from the first word of the base's `wots_eval_digest`. Same
  interface as the base's routine. It checks `X - 1 < T * C` on two limbs, takes the label, and on acceptance
  unranks: a binary search over the split table, a restoring division, and two digit scans. The signer range-checks
  and compares the label on every trial and unranks only the winner.
- Proved costs (`Machine/WotsEvalProof.lean`, `wotsEvalDigest_spec`): an accepted word at most 4,082, 4,088,
  4,772 and 6,032 cycles for layers 0 to 3; a rejected word at most 46.
- Tables: per layer the one-word counts `n i j` for `i <= b` and the two-word split prefixes, 233,128
  bytes, in the data of both images, followed by padding, a stack room and the base's data bytes at their old address.
  Entry shims set the stack pointer (the verify shim ends at the base's `unpack_sig2`), so every address the base's
  code and proofs use is unchanged. `F5d/DenseAt.lean` proves that the loaded memory holds the mathematical tables
  (`DenseAt`, true in the initial state of both images, kept by any routine whose writes stay outside the table range).
- Pack and unpack: the base's `pack_sig2` and `unpack_sig2` with the label widths and the constants for the new
  middle and top widths patched in place (7 words of `pack_sig2`, 8 of `unpack_sig2`).
- No existing instruction moved. 12 sign words and 13 verify words are patched in all (the entry jump, the jump into
  the routine, the three-word stack shim, and the pack or unpack constants); 29 of the base's 64-bit data words changed
  (the layer rows: `T * C`, the table bases, the row stride, the split range and `P`; the target sum on layer 1).

## 4. Proof changes

New modules, under `ShrincsGolfCandidate/F5d/`: `DenseGate`, `DenseFiber`, `DenseRank`, `DenseRankSteps`, `DenseAt`,
`DenseEvalProof`.

Patched copies of the base's files, at their own paths under `F5_2871/` (each header says what changed):
`Digits` (target sum and tuple count of layer 1), `DigitsCarry`, `Spec` (sizes), `Wire`, `CarryFacts`, `Completeness`,
`Budgets`, `SecFinishMid` (one proof line), `Certificate`, and in `Machine/`: `Images`, `AutoLayout`, `Base`,
`CommonHelpers` (header only), `WotsEvalProof`, `HtVerifyProof`, `HtTreeSignProof`, `HtSignProof`, `GcHtSign`,
`GcL3Proof`, `Unpack2Tail`, `Unpack2Proof`, `Pack2Nodes`, `Pack2Proof`, `SignProof`, `VerifyProof`.

Unchanged, byte for byte: every other file of the base, including its node-map and rate files, every `Occ*` file,
the gate carry, the forest and salt-walk files, and the rest of the security chain.

What stays true, and where it is checked:

- **Completeness and budgets.** `f5_completeness` and `f5_compressionBudgets` keep their statements. Completeness
  uses only the lower bound on accepted answers and one target per position. Because the tuple count of layer 1
  falls by about 1.3 %, that layer's constants are re-chosen: `minAccept` 20,381 and `failExponent` 169
  (were 20,650 and 171; the union bound needs 158), and `momentExtra` 1,701. The total signing moment is about 64,953
  of 65,536. The verify budget is 2,338 of 2,338 (`VERIFY_COMPS = VERIFY_MAX_COMPS`).
- **Security.** `f5_security` keeps its statement. The layer digest is still charged as the mass of one fixed word
  pair under the base's rate split; no step uses the number of labels.
- **Verifier.** `htVerify_spec` keeps the base's cycle bound, 365,000 (the layer loop's own sum is about 339,300 with
  the new routine); its block bound falls from 1,893 to 1,892 and its step fuel rises from 60,000 to 80,000.
  `verify_cycles` proves at most 570,200.

## 5. Build and interpreter checks

- Every module of the candidate builds with Lean 4.33.1 against the repository's manifest, with the submitted files
  only, in a fresh tree: 3,612 jobs, no error, no `sorry`. `#print axioms` of `signature_bytes`, `layout_offsets`,
  `algorithm_bytes` and `certificate` shows `propext`, `Classical.choice`, `Quot.sound`. The 2,852-byte entry
  8e750bc8, which has the same decoder files and tables, was also built under the verifier's compile limits (24 GiB,
  two compiles at a time) with a peak of 6.5 GiB.
- `python3 verifier/check_submission.py submission`: ok (141 files, 7,427,246 bytes, no errors).
- The three images run in our own interpreter of the contract's machine (SHA-256 standing in for the oracle):
  three keys and three messages, compared with the base's own images on the same inputs (the same digest requests
  and answers for every counter both signers tried). Signatures of exactly 2,851 bytes verify with exactly 2,338
  compressions; honest verification took at most 482,013 cycles. Every single-bit flip of one signature (22,808) and
  400 of each other signature were rejected, as were the tail cut-off cases and 144 forced digests (invalid words,
  and valid words with the wrong digits). All 35 planted single-word defects in the new code, the patches and the
  tables were caught.
- A build-cost note for anyone extending this: a proof that makes Lean compare two different closed terms containing
  the table data (or its length inside arithmetic) costs minutes and tens of gigabytes. The files here state loader and
  table facts over a variable list and never run `omega` or `decide` across the table.

## 6. Limitations and next steps

- `A` is large because the tables are data. A folded table form implements the same rank order with a table about a
  third the size; it does not change the signature.
- The labels use binary widths (60 bits in all). Mixed-radix labels would use the remaining fraction of a bit per
  layer; with the tail's 3.4 spare bits they do not reach another byte here.
- The signing moment is close to its limit, so a further target-sum step costs signing budget that this tree no
  longer has.
- The decoder depends only on `(L, w, s)` per layer and on the digest being read as one number below `5 * 2^125`. It
  applies unchanged to any tree of this family that keeps the radix-5 digest parse.

## 7. Attribution and dependencies

- **5e052658:** the 2,852-byte base: the radix-155 node top symbol and the rate split it pays for, the H_msg gate
  1,671, the mixed-radix counters, the 189-byte tail with its pack and unpack routines, the layer-2 target sum 624,
  and their proofs and programs. This entry changes the layer digest decoder and what follows from it; the
  dependency is declared with the submission.
- Through the base, as its note credits them: 23aece34 (ercumentyildirim) for the 2,854-byte tree it edits (the
  16-bit gate carry ported to F5_2871 and the re-shaped guardless round); fe463d55 (spynaz-png) for the 2,869-byte
  tree on which the base's mechanism was first developed; 89d567f1 (notnout) for the F5_2871 scheme, its rate split
  and its proof framework.
- As 23aece34's note states: the gate carry comes from c681a42f, and carrying digest-derived bits inside the
  signature from 81278b1d (0xplemonade).
- The ranking decoder, its proofs, the routine, the tables and their machine proofs first appeared in
  entry 8e750bc8 (2,852 bytes on 23aece34); this entry carries them onto 5e052658's tree. That dependency is
  declared too.

**Additional design studies.**

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.
