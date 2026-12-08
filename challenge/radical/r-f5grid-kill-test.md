# Counter grid: security of the construction on the 2,871-byte entry

Produced by Fable; kept as produced, not compiled in Lean.

This note tests the design in `d3-f5grid.md`. The argument has not been independently checked line by line.
The script is in [r-f5grid/](r-f5grid/) (`check.py`; run with
`python3 -I`). `F` in its paths is `submission/ShrincsGolfCandidate/F5_2871`.

**The lemma is not provable for the design as stated.** The layer-digest part closes with no
loss. The leader's proof has zero first-order room where a lower tree's chain, leaf and Merkle values are charged,
so several secret candidate values per site cannot be paid for; a no-loss proof may exist by rebuilding the leader's
blind-game layer on sites with rows and drawing on two pockets of unused room (the pair-term room once the true
number of key-generation calls is used, and the signer's own uncharged calls), but one point (keeping the two
children of a Merkle frame paired on the varied leaf's path) is open even on paper. A single lemma would decide
the pairing question. If it holds, the estimated size of the security proof alone is 22 to 28 files, 8,000 to 14,000 lines.
The target would be 2,865 or 2,864 bytes, with zero verifier blocks spare at 2,864.

---

## 1. Security lemma and existing bounds

F = CH/submission/ShrincsGolfCandidate/F5_2871.

VERDICT: NOT PROVABLE AS DESIGNED on the study's own lemma; a no-loss proof (bound stays Q/2^127) is a CONJECTURE by one proof shape only, not closed on paper. The digest part closes with no loss (PROVED on paper). The chain, leaf and Merkle part has zero first-order room, so the study's "private scan costs b = 0, one planted answer per site" does not survive as stated. The shape that might work rebuilds F's blind-game layer and uses two pockets of room F leaves unused.

The analysis does not cover d1-f5.md; the bodies of Extraction, SecFinishBase/Bgs/Transfer, Completeness and Budgets beyond the lines cited; the SecPlanting.Circuit definition; the machine files. Statements about those components remain unverified.

THE LEMMA (F's vocabulary). A selected-grid form of SecBlindGame.public_transfer (SecBlindGame.lean:632) with request_bill (:406), over a site type with rows:
- Sites: D := Address + (cone site x row); the cone is chain 0 of the designated leaf, its compression and its path to the root.
- Decoder: decode returns one candidate frame per row; reference (:212) answers the first row whose inputs match.
- Bill: request stays at most 8*2^128 + 45 base units per decoded adversary query in first-order terms, plus at most P*13 units of pair terms; a signing request is billed at most 46 single probes per discarded row.
- Digest side: the grid forms of SecCarryHit.wots_digest_collisionC (:97) and SecFinishInv.wotsCollision_impossible_on_grind_prefix (:1178), over (row, counter) in lexicographic order.

(a) MAP
- Final sum. CITED Security.lean:219-243, Rates.lean:590: key + advance + binding <= (Q - K)(rHi + pairRisk), coverage <= Q*rLo, combined by combine_f5.
- Coefficient. CITED Rates.lean:445-447, 466: rHi = (8*2^128+45)*baseUnit, rLo = (2*2^128-45)*baseUnit, pairRisk = 3*unitRisk. CHECKED: rHi + rLo = 2^-127 exactly.
- Per adversary query on a decoded public frame. CITED SecBlindGame.lean:247-262, 406; CHECKED arithmetic. First-order room is zero: chain-form output = one guess probe on a hidden input (4*2^128+16) plus the output test (4*2^128+16), 13 units spare; Merkle-form output = pair probe (13) plus output test (8*2^128+32), which is +45 exactly, zero spare. Label weights equal the true point masses to the unit (BlindCore.lean:391-438, Rates.lean:443-444).
- Pair-term room. CITED Rates.lean:570-587, Spec.lean:1319: precise_budget_f5 uses only 2 <= K, while KEYGEN_CALLS = 353,791. CHECKED: with the true K, second-order terms can rise from 15 to about 5,660,656 base units per query. This is the only numeric room, and it is for pair terms only.
- Digest queries. CITED SecFinishTail.lean:814, SecFinishWots.lean:500, SecCarrySites.lean:297: kind 9 has no frame; the rate is wotsRate = rHi per adversary kind-9 query; the event is one fixed merkleWords pair (SecCarryHit.lean:97-134, Rates.lean:518, 454).
- Signer queries are never charged. CITED SecFinishMid.lean:1156-1181: only a direct adversary query is appended to trace; a signing request lowers remaining by its cost. CITED SecFinishWots.lean:565: wotsPotential_sign adds nothing. So every signer call counts in Q and carries an unspent rHi + pairRisk. This is the second pocket.
- Planting is one answer per address. CITED: Table Address and reference (SecBlindGame.lean:212, 729); uniqueness of the matching wire per site, decodeFrame_unique (:1014); Coherent.separated (:219); planting needs distinct static labels, fresh_of_distinct_labels (SecFinalTransfer.lean:34); the exposure lists layerOpens, earlySites, openLayer (SecCarrySites.lean:94, 248, 269) take one tree per address.

## 2. Changes to the proof and tests of the bound

(b) WHAT CHANGES
- Query-counting terms: unchanged. PROVED: the rates are functions of the query alone.
- Digest collision: no factor W or P. PROVED on paper. Fix the tables and the oracle off q, force every occurrence of q to fail, and the first remaining winner u is fixed before the answer is drawn; same proof as SecCarryHit.lean:105-134, which never uses injectivity of the wire. htTargetF_kind9 (SecCarryHit.lean:91) becomes FALSE as stated: when the sibling leaf is the designated leaf, the layer-l target depends on layer-(l+1) digest answers. The weakened form holds: a kind-9 update at q's own address moves neither that address's target nor its candidate roots. Prefix reads cannot be collisions, by the argument of :1178.
- Adversary query against a secret value: a lower tree now has up to P secret labels per cone site. A chain-step frame has one hidden input, so a union over rows costs P x chainMass per query. CHECKED: P*m/rHi is 16,384 / 5,120 / 2,048 for the three grids at W = 1,024, against zero room. The proof must therefore make non-winner rows known to the interpreter; disclosure is free (CITED BlindCore.lean:634-642).
- Winner versus discarded rows. PROVED: in the real oracle the winning row never shares a cone label with a discarded row (an equal label at any cone site forces an equal root, and the discarded row failed all W counters). In a row-indexed table the tentative winner may be a merged dummy, probability at most 46*P*m, about 2^-108 per address (CHECKED). This cannot be a free signer-side event and cannot be conditioned away: conditioning breaks the exact product law BlindCore.charged (:797) needs, and there is no first-order slack to absorb even 2^-100. It can be billed as 46 single probes per discarded row against that row's own signer calls (at least 47 cone calls plus W digests).
- Planting law: equal labels across rows make equal wires, so Fresh (SecBlindGame.lean:683) fails; a skip-if-cached form of readPlan_couples (:705) is needed. CONJECTURE, routine.
- Pairing at the designated leaf's path merges: OPEN, the hard point. F keeps both children of every Merkle frame hidden or seen together, which is why a guess there costs 13 units and not 8*2^128+32 (SecBlindGame.lean:184-203). With rows, a path frame has one row-dependent child and one shared sibling. A known non-winner child with a hidden sibling, or the reverse, forces a single Merkle-weight probe plus the output test: 2 x merkleMass, about 1.8 x 2^-127 in total. That is the unboundable term if the pairing is lost. Paper route: keep non-winner path labels record-hidden until their sibling is exposed by a signature (P pair probes, at most 212,992 units, paid from the pair room in (a)), and disclose them at that exposure. Some cases remain open.
- Unsigned addresses: an adversary chain-step query in a never-signed tree forces the interpreter to settle that address (read the parent's target and the candidate roots). That exposes the selected root and a sibling leaf of an unsigned position, which Within / earlySites do not allow in the baseline. CONJECTURE harmless; OPEN in the invariants (SecFinishInv, SecCarryEarly.lean:22, 36).
- Extraction: compares the forgery with the selected chain and path. A claimed root other than the selected one is a new digest wire (already charged rHi) or a prefix wire (impossible). CONJECTURE that it survives; body not read.

(c) ATTACKS
- Pre-querying digest frames: RULED OUT. Residual oracle shared through the cache; a discarded root is 256 hidden bits; no bad event needed.
- Pre-querying lower-tree frames: OPEN. The first-order multiplicity above; closes only by the settlement shape.
- "Every earlier (j, c) failed": RULED OUT. The winner is a function of roots and digest answers; non-root winner labels are independent of the selection except through the merge event, which is billed.
- Second signature, other counter: RULED OUT. Below the winner it failed; above is a fresh kind-9 query at rHi; at or above W is rejected.
- Second signature, other candidate root: RULED OUT given the transfer. Its W wires are in the failed prefix; a different label changes auth[l][0] and meets Merkle binding.
- Presenting a discarded candidate's values: RULED OUT given the transfer. Never released; same argument.
- Several signatures through one lower tree: RULED OUT. Winner depends on key, oracle and address only; discarded chain-0 values are never opened; other chains of the designated leaf are row-independent.
- Carried label versus hidden index: RULED OUT as an attack. The label sits in the layer's own tree, settled top-down before the child is varied; it moves with the row only when the sibling is the designated leaf, which breaks htTargetF_kind9 (a proof change only).
- Completeness: OPEN. Arithmetic passes; needs a new lemma that at most one row merges per address (two merges about 2^-186 by the estimate here, against 2^-158 needed). All-distinct alone gives only about 2^-92. Completeness.lean:610-630 conditions on the whole non-grind table, which is not enough.
- Signing moment: CHECKED, see (e); fits only at W >= 1,024.
- Worst-case signer time: OPEN. At most 32,505,856 digests and 1,285,967 row blocks at W = 1,024; cycle bound not derived.

## 3. Arithmetic and remaining proof obligations

(e) ARITHMETIC. Script: check.py (python3 -I). The moment and miss exponents re-run the study's model. The independent byte counts use 22,968 bits less 0.374871 slack (the study's figure for the tail). One line of the script's output ("old top-field check: base bits 22526 bytes 2816") uses an incorrect base and does not enter these results.

Per W: bits saved; moment without / with gate; fits 65,536; mean rows per grid. Miss exponents are 308.78 / 167.56 / 137.54 at every W (need 158 / 148 / 137).
- W=256: 43.322; 69,799.71 / 69,971.08; NO; rows 307 / 177 / 86
- W=512: 40.322; 65,775.19 / 65,936.67; NO; rows 154 / 89 / 44
- W=1024: 37.322; 63,884.79 / 64,041.63; yes; rows 77 / 45 / 22
- W=2048: 34.322; 62,968.22 / 63,122.81; yes; rows 39 / 22 / 11
Row caps keeping the old trial totals: W=1024: 16384 / 5120 / 2048; W=2048: 8192 / 2560 / 1024.

Higher baseline: scaling the base from 62,105.13 to 62,349 proportionally gives 64,135.64 at W=1024 (about 64,293 with the gate) and 63,215.48 at W=2048. Both still fit. ESTIMATE by scaling.

Bytes (W=1024 and W=2048 give the same sizes): grid alone 2,867; + 9 label bits 2,866; + 16-bit gate 2,865; + both 2,864. At W=256 or 512 each is one byte less (2,866 / 2,865 / 2,864 / 2,863) but the moment does not fit. So 2,864 needs all three savings and 2,865 needs the grid and the gate. The study's 2,865 without the gate uses its 10.61-bit mixed labels, which this calculation did not check.

Verifier: floor(4121*S/5024) = 2,349 at 2,864 (zero spare against VERIFY_COMPS = 2349, Spec.lean:1322), 2,350 at 2,865, 2,352 at 2,868, 2,353 at 2,869.

Security room: first-order 0 of 8*2^128+45; one extra chain label is 4*2^128+16 units; pair room 5,660,656 units per query; P*13 at P=16384 is 212,992. Winner-merge probability per address at most 2^-107.8 / 2^-109.5 / 2^-110.8 for grids 1 / 2 / 3.

FILES OF F WHOSE STATEMENTS CHANGE
- Scheme and honest bounds: Requests, Spec, Wire, Digits, CarryFacts, Completeness, Budgets.
- Blind game: SecBlindGame (Frame, decode, reference, Coherent, request, bill, planting), SecFinalTransfer (planting law, circuit), SecPlantedTransfer.
- Carry: SecCarryHit, SecCarrySites, SecCarryEarly, SecCarryWidth.
- Extraction and ledger: Extraction, Rates (pairRisk with the true K), Security (ledger with signer-call billing, entries).
- Final chain: SecFinishBase/Mid/Tail/Inv/Transfer/Wots/Bgs, SecFinish.
- Unchanged: BlindCore (generic in D), Occ*, SecAdvance*, SecCoverage (grid only).

FIRST COMPILE GATE. The row form of request_bill plus request_agrees (SecBlindGame.lean:308, 406), generic in D, for one Merkle frame on the designated leaf's path with P candidate frames: bill <= 8*2^128 + 45 + 13*P, and flag-clear runs agree with reference. If pairing fails, this one-file lemma fails. The grid form of wots_digest_collisionC will pass and does not discriminate.

PROOF WORK (ESTIMATE). Security proof: 22 to 28 files, 130 to 190 new or restated lemmas, 8,000 to 14,000 lines. The study's 4,000 to 10,500 for its packages 5 and 6 looks low: it prices one lemma and not the decoder, planting, pairing and ledger changes. Completeness adds one new lazy-oracle lemma; budget and machine proofs are additional.

CONSEQUENCES
1. The one-file lemma tests whether the required pairing holds.
2. If the gate passes, the target is 2,865 or 2,864 (5 bytes beyond the 2,869 claim); 2,864 leaves zero verifier blocks spare.
3. Single-byte steps (gate carry 2,869, labels 2,868) keep F's proof statements. The grid requires a different security argument.
