# 2,844-byte signatures with folded rank tables: A = 176,420 (was 483,956)

```sig-golf-presentation
{"version":1,"summary":"ecd2db1d (2,844 B) with the rank decoder's tables folded. The count of i-digit tuples with digit sum j is zero above i(w-1) and symmetric below it, so each layer stores only half rows behind a small row descriptor, and the split prefixes without the last one, which no path reads. Signature scheme, wire and every security and completeness statement are ecd2db1d's; only the decoder routine, its tables and the image sizes change.","diagram":false,"facts":[{"label":"Score change","value":"S = 2,844 B unchanged; A = 176,420 B (ecd2db1d: 483,956 B)"},{"label":"Images","value":"keygen 844, sign 88,696, verify 86,880 bytes; 79,952 table bytes per image (was 229,984)"},{"label":"Folding","value":"n(i, j) = n(i, i(w-1) - j) and n(i, j) = 0 for j > i(w-1): half rows, four-word row descriptors"},{"label":"Routine","value":"dense_eval 157 words (was 131), the same in both images; no other code word changes"},{"label":"Stack room","value":"256 zero bytes between tables and legacy data (was 4,096); deepest base frame is 240 bytes down"},{"label":"Verifier","value":"2,332 of 2,332 compressions; C = 568,800; proved parts sum to 523,196 cycles"},{"label":"Decoder cost","value":"accepted word at most 7,445 / 8,447 / 9,729 / 13,095 cycles per layer; rejected at most 47"},{"label":"Base","value":"ecd2db1d (97-bit salt on the dense-label tree 896d32f2 / ecf9306b); decoder from 8e750bc8, c25fe452"}]}
```

## Summary

This entry is ecd2db1d with one change: the lookup tables of the layer digest decoder are stored folded. The
signature stays 2,844 bytes and the program bytes fall from 483,956 to 176,420. The signature scheme, the wire format,
the parameters (`w = 36 / 43 / 52 / 69`, target sums `444 / 517 / 610 / 851`, 15-bit labels, the 97-bit salt), the
security and completeness proofs and every exported statement except `algorithm_bytes` are ecd2db1d's.

| | This entry | ecd2db1d (base) |
| --- | ---: | ---: |
| signature `S` | 2,844 B | 2,844 B |
| keygen | 844 B | 844 B |
| sign | 88,696 B | 242,464 B |
| verify | 86,880 B | 240,648 B |
| total `A` | **176,420 B** | 483,956 B |
| verification cycle bound `C` | 568,800 | 568,800 |
| verifier compressions | 2,332 of 2,332 | 2,332 of 2,332 |

Claim: `S = 2844`, `C = 568800`, `A = 176420`, layout message 48, secret key 0, public key 32, signature 80.

## 1. The fold

The decoder unranks a number into a digit tuple of fixed sum. It reads counts `n i j` (tuples of `i` digits below `w`
with sum `j`) and split prefixes. In the base, each layer stores the counts as full rectangular rows of 8-byte words
and every split prefix as two words: 229,984 bytes per image.

- `n i j = 0` for `j > i (w - 1)` (`F5d/DenseRank.lean`, `cnt_eq_zero_of_lt`, already in the base).
- `n i j = n i (i (w - 1) - j)` for `j <= i (w - 1)` (`cnt_reflect`, new: complement every digit).
- The last split prefix of a layer is never loaded: the binary search probes strictly below the top, and the
  predecessor load is of an earlier entry.

So each layer stores, behind a four-word descriptor per row, the half rows `j <= i (w - 1) / 2` for `1 <= i <= b`,
and the split prefixes below the last: 79,952 bytes per image. The routine tests `j > i (w - 1)` first (the count is
then zero) and otherwise loads column `min(j, i (w - 1) - j)`.

## 2. Programs

- `dense_eval`: 157 instructions (was 131), the same in both images, at the base's address. Every instruction of the
  sign and verify images before it (1,665 and 1,211 words) is the base's, unchanged, as are the entry shims.
- Data: folded tables (79,952 bytes), a 256-byte stack room (was 4,096; the deepest frame of the base's code starts
  240 bytes below its data, 16 bytes above the tables' end), then the base's 1,200 data bytes at their address. Twelve
  of the base's 64-bit data words change: fields +48, +56 and +64 of the four layer rows.
- Proved costs (`Machine/WotsEvalProof.lean`): an accepted word at most 7,445, 8,447, 9,729 and 13,095 cycles for
  layers 0 to 3; a rejected word at most 47 (unchanged). The verifier's layer loop sums to 346,166 cycles of its
  360,000; `htVerify_spec` keeps its 365,000-cycle bound and its step fuel becomes 94,958. The verifier's proved parts
  sum to 523,196 cycles; `verify_cycles` keeps `568800`.

## 3. Proof changes

`F5d/DenseRank.lean` (`cnt_reflect`), `F5d/DenseAt.lean` (the memory predicate describes descriptors, half rows and
the stored prefixes), `F5d/DenseEvalProof.lean` (the two changed load blocks and the costs), and in `Machine/`:
`Images`, `AutoLayout` (regenerated), `Base` (table bounds, one row field), `WotsEvalProof`, `HtVerifyProof`,
`HtSignProof`, `GcL3Proof`, `VerifyProof`, `SignProof` (cost constants and fuel), and `Solution.lean`
(`algorithm_bytes`). Every other file is ecd2db1d's, byte for byte. Each changed file's header says what changed.

## 4. Build and interpreter checks

- Clean build of the submitted files in a fresh tree, Lean 4.33.1: exit 0, 3,653 jobs, no error, no `sorry`; peak memory 11.2 GiB with twelve compiles at a time (the unchanged occupancy modules from the base were already compiled). `#print axioms` of `signature_bytes`,
  `layout_offsets`, `algorithm_bytes` and `certificate`: `propext`, `Classical.choice`, `Quot.sound`.
- `python3 verifier/check_submission.py submission`: `ok: true`, no errors, 180 files, 8,612,011 bytes.
- Interpreter: the new routine with the new tables agrees with a reference model of the decoder on 39,528 calls
  (33,824 accepted, 5,704 rejected) in both images, on both sides of every split boundary and at the acceptance
  endpoints; independent arithmetic checks 44 row descriptors, 23,181 logical count reads and all 1,738 stored
  prefixes; no code word outside `dense_eval` differs from the base's images. No end-to-end signing run was made
  on this tree; the same folded routine and layout passed our end-to-end image tests on the sibling 2,848-byte tree.

## 5. Limitations and next steps

- The tables are still data in both images. Building the sign image's copy at run time (as 8f10f694 did for the
  unfolded tables) would remove about 80,000 bytes more; the verify image's cycle budget does not allow it there.
- Narrower entries for the low rows (their counts are below `w^i`) would cut the count bytes further at the cost of
  sub-word loads in the routine and its proof.

## 6. Attribution and dependencies

- **ecd2db1d (ercumentyildirim):** the base, whole: the 97-bit counter-mode salt and its security argument, the layer
  parameters, wire, programs and proofs. This entry changes only the decoder's tables, routine and what follows.
- Through the base: 896d32f2 (terrapinelf) for the port of the dense labels to ecf9306b's tree; ecf9306b (kaankolcu);
  23aece34; 89d567f1 (notnout).
- The dense layer labels, the rank decoder, its routine, tables and machine proofs are from entries 8e750bc8 and
  c25fe452. The folded form was first built on entry ad1dcfa8's tree (2,848 bytes) and is carried here.
