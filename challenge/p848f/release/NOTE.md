# 2,848-byte signatures, A = 175,492: ranked one-time-signature digests on ecf9306b with folded rank tables

```sig-golf-presentation
{"version":1,"summary":"ecf9306b with ranked layer digests. Each hypertree layer's one-time-signature digest is read as one number X below 35*2^122; X is valid from 1 to T*C (C = number of fixed-sum digit tuples, T = 2^14, 2^15, 2^15, 2^14), the label is (X-1) mod T and the digits are the tuple of rank (X-1)/T. Labels grow from 13/13/13/11 to 14/15/15/14 bits, so 8 more bits of the sibling leaves auth[l][0] are not sent and the middle region loses a byte.","diagram":false,"facts":[{"label":"Signature layout","value":"chainLo 2,040 B + merkleLo 564 B + mid 100 B + tail 144 B (35^177 * 2^244 < 2^1152)"},{"label":"Layer labels","value":"14, 15, 15, 14 bits of auth[l][0] (was 13, 13, 13, 11); valid iff 1 <= X <= T*C"},{"label":"Digits","value":"tuple of rank (X-1)/T among the C fixed-sum tuples, ordered by left-half sum, then lexicographically"},{"label":"Target sums","value":"446, 494, 588, 847: the base's; every completeness and budget constant is the base's"},{"label":"Verifier","value":"2,336 of 2,336 compressions; C = 569,600 cycles; decoder at most 7,473/8,125/9,421/13,039 cycles"},{"label":"Programs","value":"A = 175,492 B: keygen 844, sign 88,232, verify 86,416 (79,488 B of folded rank tables in each of sign and verify)"},{"label":"Unchanged from the base","value":"radix-35 nodes, 32 top owners, 144-byte tail with its 244-bit top, gate carry, salt walk, forest"},{"label":"Base","value":"ecf9306b (2,849 B), on 23aece34 and 89d567f1 (F5_2871); files not listed in section 4 are the base's"}]}
```

## Summary

This entry takes the 2,849-byte entry ecf9306b and removes one byte by making the hypertree layer labels denser.
The base's mechanism is kept whole: its radix-35 node alphabet, its 32 top component trees, its power-of-two layer parameters
and counters, its 144-byte tail with the 244-bit top field, its pack and unpack routines, and the 16-bit gate carry,
the salt walk and the forest it takes from 23aece34's F5_2871 tree.

In the base, each of the four hypertree layers signs its child with a one-time signature whose digest is searched by
a counter. The two digest words give the first `L - 1` digits directly, plus a payload of `P = 13, 13, 13, 11` bits
that the verifier splices into the low bits of that layer's sibling leaf `auth[l][0]`; those bits are not
transmitted. A digest is accepted only if the derived last digit lands in range, which discards most digests, so the
counter search buys fewer label bits than it could.

Here the digest is read as one number and the valid digit tuples are ranked:

- `X = lo + 2^64 * hi` for the pair `merkleWords ans = packNodeM (loNodeM ans)`, so `X < 35 * 2^122` (the base's
  radix-35 digest form: 64 + 58 bits and one base-35 symbol);
- the word is valid iff `1 <= X <= T * C`, where `C = layerCount l` is the number of tuples in `(Fin w)^L` with the
  layer's fixed sum and `T = 2^14, 2^15, 2^15, 2^14`;
- the label is `(X - 1) mod T`, the rank is `(X - 1) / T`, and the digits are the tuple of that rank.

For every target label the number of accepted words is exactly `C`, as in the base. Eight more bits of the four
carried sibling leaves are not sent (`1 + 2 + 2 + 3`): their middle fields shrink from `13, 13, 13, 15` to
`12, 11, 11, 12` bits, the middle bits fall from 832 to 824 and the middle region from 101 to 100 bytes. The 24
middle bits left over stay where the base puts them, at the bottom of the tail's 244-bit top field, so the tail, its
top field and its canonical check are the base's, unchanged. The signature is 2,848 bytes.

A 2,848-byte signature allows `floor(4121 * 2848 / 5024) = 2,336` verifier compressions, the same as the base uses
at 2,849, so no target sum changes and every completeness and budget constant is the base's.

| | This entry | ecf9306b (base) |
| --- | ---: | ---: |
| signature `S` | **2,848 B** | 2,849 B |
| keygen | 844 B | 844 B |
| sign | 88,232 B | 7,860 B |
| verify | 86,416 B | 6,044 B |
| total `A` | 175,492 B | 14,748 B |
| verification cycle bound `C` | 569,600 (= 200 * 2,848) | 569,800 |
| verifier compressions, worst case | 2,336 of 2,336 allowed | 2,336 of 2,336 |
| layer labels `P` | 14 / 15 / 15 / 14 | 13 / 13 / 13 / 11 |
| target sums | 446 / 494 / 588 / 847 | 446 / 494 / 588 / 847 |
| signing moment | about 64,445 of 65,536 (the base's) | about 64,445 of 65,536 |

The programs are larger because the rank tables are shipped as data in the sign and verify images. The second score
key only breaks ties.

Claim: `S = 2848`, `C = 569600`, `A = 175492`, layout message 48, secret key 0, public key 32, signature 80.

## 1. The decoder

**Gate for the widths.** For each layer `T * C < 35 * 2^122` (`F5d/DenseGate.lean`, `dense_gate_hi`): the products
are about 0.301, 0.478, 0.488 and 0.413 times `35 * 2^122`, so every valid word is a digest value.

**Zero stays invalid.** `X = 0` is rejected on purpose: the base's security argument needs the all-zero answer to be
invalid, so that the sites opened before the grind contain no chain step.

**Rank order.** With `a = L / 2` and `b = L - a` (here `(a, b)` = (11, 12), (11, 11), (10, 11), (10, 10)), tuples are
ordered by the key `(d[0] + ... + d[a-1], d[0], ..., d[L-1])`: the left-half sum first, then lexicographically, the
right half varying fastest. Unranking uses the counts `n i j` (tuples of length `i` with sum `j`) and the split
prefixes `H u = sum over j <= u of n a j * n b (s - j)`: find the first `u` with `r < H u`, divide `r - H (u-1)` by
`n b (s - u)` to get the two half ranks, then unrank each half digit by digit. `F5d/DenseRank.lean` proves the two
inverses (`rankOf_unrank`, `unrank_rankOf`), that the digits are below the base and sum to the layer's fixed sum,
and that the last split prefix equals `layerCount l`, from the base's own `card_tuples_sum_eq_layerCount`.

**Counts.** `F5d/DenseFiber.lean`: for every target `t < T` the accepted words are exactly the `C` words
`1 + t + T * r`, `r < C` (`card_denseAccept_eq_layerCount`). Through the base's digest form, a word below
`11 * 2^122` (the heavy part of the domain, since `2^128 = 35 * QUINT_PAIR_NZ + 11`) has `64 * QUINT_PAIR_0`
preimages among the 256-bit answers and every other word `64 * QUINT_PAIR_NZ`. So the number of 256-bit answers
accepted for a target lies between `C * 64 * QUINT_PAIR_NZ` and `C * 64 * QUINT_PAIR_0`
(`card_denseAcceptAns_ge`, `card_denseAcceptAns_le_pair0`): these are the two bounds the base's completeness and
security proofs use, and they are the base's own. On layer 0, `T * C` is about `10.53 * 2^122`, below the heavy
boundary `11 * 2^122`: every accepted value of that layer lies in the heavy part of the digest domain, and its count
is the upper bound. Neither completeness nor security assumes anything about where the accepted values lie beyond
these two bounds; the security charge is per fixed word pair and the heavy fibre is the one it already charges.

**The base's names keep their meaning.** `F5_2871/DigitsCarry.lean` re-defines `wotsValidC`, `payloadC`,
`wotsAcceptC` and `extractDigitC` on the ranking, sets `htP` to the label widths, and keeps the base's lemma
statements (`extractDigitC_lt`, `extractDigitC_sum`, `card_wotsAcceptC_eq_layerCount`, `card_wotsAcceptAns_ge/le`,
the clear and splice round trips). `acceptC_inj` is restated on all digit coordinates.

## 2. Wire (2,848 bytes = 22,784 bits)

| Region | Bytes | Content |
| --- | --- | --- |
| chainLo | 0 to 2039 | unchanged (136 x 120 bits) |
| merkleLo | 2040 to 2603 | unchanged in size; slots 4, 14, 24, 33 send the 96 bits above their omitted low 14, 15, 15, 14 bits; the gate node (slot 40, 16 bits) unchanged |
| mid | 2604 to 2703 | bits 0 to 799 of the 824 middle bits: 3 bits per chain node, 10 bits per uncarried Merkle node, 12, 11, 11, 12 bits for the carried nodes, 10 for the gate node |
| tail | 2704 to 2847 | the base's: one little-endian integer `T < 35^177 * 2^244`, 177 base-35 digits and the 244-bit top field (24 leftover middle bits, the 129-bit salt and the four counters) |

Tails at or above the bound are rejected, so every accepted tail has exactly one encoding. `Wire.lean` proves both
round trips (`decode_encode`, `encode_decode`) for the new layout. The node symbols, the counters, the salt and the
gate carry keep the base's fields and widths.

## 3. Programs

- `dense_eval`: 157 instructions, the same in both images, appended after the base's code and entered by a jump from
  the first word of the base's `wots_eval_digest`. Same interface as the base's routine. It reads the digest in the
  base's radix-35 form (the high word modulo `2^58` and the base-35 symbol), checks `X - 1 < T * C` on two limbs,
  takes the label, and on acceptance unranks: a binary search over the split table, a restoring division, and two
  digit scans. The signer range-checks and compares the label on every trial and unranks only the winner.
- Proved costs (`Machine/WotsEvalProof.lean`, `wotsEvalDigest_spec`): an accepted word at most 7,473, 8,125, 9,421 and 13,039
  cycles for layers 0 to 3; a rejected word at most 47.
- Tables, folded: the count of `i`-digit tuples with sum `j` is zero above `i * (w - 1)` and symmetric below it
  (`n i j = n i (i (w-1) - j)`, `F5d/DenseRank.lean`, `cnt_reflect`, by complementing every digit), so each layer
  stores, behind a four-word descriptor per row, only the half rows `j <= i (w-1) / 2` for `1 <= i <= b`, and the
  two-word split prefixes without the last one, which no path reads. The routine tests `j > i (w-1)` first and
  otherwise loads column `min(j, i (w-1) - j)`. 79,488 bytes per image instead of 227,936 for full rectangular
  rows. They sit in the data of both images, followed by a 256-byte stack room (the deepest frame of the base's code is 240 bytes below its data) and the
  base's data bytes at their old address. Entry shims set the
  stack pointer (`lui sp, 0x1000; addi sp, sp, -1200`; the sign shim ends at the base's `gc_tb`, the verify shim at
  its `unpack_sig`), so every address the base's code and proofs use is unchanged. `F5d/DenseAt.lean` proves that the
  loaded memory holds the mathematical tables (`DenseAt`, true in the initial state of both images, kept by any
  routine whose writes stay outside the table range).
- Pack and unpack: the base's `pack_sig` and `unpack_sig` with the four label widths, the middle byte count and the
  three leftover byte offsets, and the tail's byte address patched in place (9 words each).
- No existing instruction moved. 28 words are patched in all (in each image: the entry jump, the three-word stack
  shim, the jump into the routine and the nine pack or unpack words); 28 of the base's 64-bit data words changed (the
  layer rows: `T * C`, the table bases, the row stride, the split range and `P`).

## 4. Proof changes

New modules, under `ShrincsGolfCandidate/F5d/`: `DenseGate`, `DenseFiber`, `DenseRank`, `DenseRankSteps`, `DenseAt`,
`DenseEvalProof`.

Patched copies of the base's files, at their own paths under `F5_2871/` (each header says what changed):
`Digits` (comments only), `DigitsCarry`, `Spec` (sizes), `Wire`, `CarryFacts`, `Completeness` (header only),
`Budgets` (one literal of the size check), `SecFinishMid` (one proof line), `Certificate`, and in `Machine/`:
`Images`, `AutoLayout`, `Base`, `CommonHelpers` (two proofs of the initial state), `WotsEvalProof`, `HtVerifyProof`,
`HtTreeSignProof`, `HtSignProof`, `GcHtSign`, `GcL3Proof`, `UnpackSigTail`, `UnpackSigProof`, `PackSigNodes`,
`PackSigProof`, `SignProof`, `VerifyProof`.

Unchanged, byte for byte: every other file of the base, including its node and rate files, every `Occ*` file, the
gate carry, the forest and salt-walk files, and the rest of the security chain.

What stays true, and where it is checked:

- **Completeness and budgets.** `f5_completeness` and `f5_compressionBudgets` keep their statements and the base's
  constants (`minAccept`, `failExponent`, `momentExtra`): completeness uses only the lower bound on accepted answers
  and one target per position, and that bound is the base's. The verify budget is 2,336 of 2,336
  (`VERIFY_COMPS = VERIFY_MAX_COMPS`).
- **Security.** `f5_security` keeps its statement. The layer digest is still charged as the mass of one fixed word
  pair under the base's rates; no step uses the number of labels or where the accepted values lie.
- **Verifier.** `htVerify_spec` keeps the base's cycle bound, 365,000, and block bound, 1,807 (the layer loop's own sum
  is 346,168 cycles with the new routine); its step fuel rises from 60,000 to 94,408. `verify_cycles` proves at most
  569,600; the proved parts sum to about 523,200.

## 5. Build and interpreter checks

- Every module of the candidate builds with Lean 4.33.1 against the repository's manifest, with the submitted files
  only, in a fresh tree: 3,610 jobs, no error, no `sorry`. `#print axioms` of `signature_bytes`, `layout_offsets`,
  `algorithm_bytes` and `certificate` shows `propext`, `Classical.choice`, `Quot.sound`. Peak memory of that build, with ten compiles at a time: 6.8 GiB (the
  base's occupancy modules, unchanged here, were already compiled and are excluded from that figure).
- `python3 verifier/check_submission.py submission`: `ok: true`, no errors, 139 files, 7,505,138 bytes.
- The three images run in our own interpreter of the contract's machine (SHA-256 standing in for the oracle), compared
  with the base's own images on the same inputs: all tests pass (signatures of exactly 2,848 bytes, compressions, the honest
  verification's cycles, single-bit flips, forced digests, planted defects).
- A build-cost note for anyone extending this: a proof that makes Lean compare two different closed terms containing
  the table data (or its length inside arithmetic) costs minutes and tens of gigabytes. The files here state loader and
  table facts over a variable list and never run `omega` or `decide` across the table.

## 6. Limitations and next steps

- The tables are still data in both images. Building them at run time in the sign image (as 8f10f694 does for
  the unfolded tables) would remove the sign image's copy; the verify image's cycle budget does not allow that.
- The labels use binary widths, 58 bits in all. The gate `T * C < 35 * 2^122` admits 15, 16, 16, 15 (62 bits); this
  entry takes 14, 15, 15, 14 because 824 middle bits are a whole number of bytes, which keeps the base's top field
  and tail byte for byte, and the four further bits would not remove a byte. Non-power-of-two labels would add about
  1.1 bits more. A 2,847-byte signature needs 3.88 bits beyond the 62 and one more target-sum step (its compression
  cap is 2,335), which these do not reach.
- The decoder depends only on `(L, w, s)` per layer and on the digest being read as one number below the size of the
  digest domain. It applies to any tree of this family.

## 7. Attribution and dependencies

- **Relation to 896d32f2.** Both entries independently port the decoder from 8e750bc8 and c25fe452 to the
  same base and give 2,848-byte signatures. The two differ in the label widths (15 on every layer there;
  14, 15, 15, 14 here, which keeps the base's tail byte for byte) and in program size (479,860 bytes there, 175,492 here,
  from the folded tables and a smaller stack room). No file of 896d32f2 is used here.

- **Relation to ad1dcfa8.** The folded tables replace the unfolded tables of ad1dcfa8 (472,180 program bytes).
  This entry supersedes that submission with the same signature scheme and wire. The folded layout, routine and proofs were compiled and tested.

- **ecf9306b:** the 2,849-byte base: the radix-35 node alphabet and the rates it pays for, the 32 top component trees with
  their re-proved occupancy, the layer parameters, target sums and counters, the 144-byte tail with its 244-bit top
  field and its pack and unpack routines, and their proofs and programs. This entry changes the layer digest decoder
  and what follows from it; the dependency is declared with the submission.
- Through the base: 23aece34 for the F5_2871 tree it edits (the 16-bit gate carry and the re-shaped guardless round),
  and 89d567f1 (notnout) for the F5_2871 scheme, its rate split and its proof framework.
- The ranking decoder, its proofs, the routine, the tables and their machine proofs appeared in entry
  8e750bc8 (2,852 bytes on 23aece34) and on 5e052658's tree in entry c25fe452 (2,851 bytes); this entry
  carries them onto ecf9306b's tree. Both dependencies are declared too.

**Additional design studies.**

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.
