# Counter grid: security of the construction on the accepted 2,881-byte entry

Produced by Fable; kept as produced, not compiled in Lean.

This note tests idea 1 in `a2-architecture.md`. The argument has not been independently checked line by line.
The scripts are in [r-grid/](r-grid/) (`grid.py`, `grid2.py`; run with `python3 -I`).
`B` in its paths is `submission/ShrincsGolfCandidate/Bgs4`.

The lemma closes with no loss, by one proof shape only (discarded frames inside
the planted search prefix, the pad family disclosed at signing, equal pad pairs handled by rank). The size on the
carry1 build is **2,869** (W between 144 and 158, layer 2 at 1,014 real leaves), and 2,868 needs an eighth agreed
bit that key generation is not known to afford. The security proof alone requires an estimated 18 to 24 files and 70 to 110 lemmas,
with the site family of `Security/Circuit.lean` as the largest item; one obligation is open (`nL_dvd256` in
`CapReduce2899.lean` requires lower-layer leaf counts divisible by 256).

---

Counter-grid kill test: PROVABLE WITH NO LOSS on G, by one proof shape only. The argument is on paper against G's definitions. Two cheaper routes fail by about 2e5 x and 1.2e4 x the room. Separately, on carry1 the grid fits the signing moment only with layer 2 at 1,014 real leaves, and 2,868 with seven agreed bits is out of reach.

Not read: BlindProjH*, EarlyFresh/EarlyChernoff/EarlyTailBridge beyond declarations, PathRejection, the body of CapReduce2899, the backward lemmas of Circuit.lean, the carry1 overlay sources. Paths under B = CH/submission/ShrincsGolfCandidate/Bgs4.

THE LEMMA (G's vocabulary)
Hop: trimmed_le_detached (Ext2899/BlindSim2899B4.lean:168) plus its per-query cost queryBadO_prob_le (Ext2899/BlindProjO2SiteCost.lean:951). Per upper leaf w at layers 1, 2, 3:
1. Planted prefix. fullOverlay plants wotsRaw w <r*W + c> at frame (w, c, lt, rt) when c < W, (lt, rt) is the r-th DISTINCT child pair of the pad family of the tree under w, and inSearchPrefix (decodeHWots0 w.l) cap raw (r*W + c). The signer's (j, c) search under the overlay returns the first j of rank r*, where firstSome raw = some (r**W + c*, cw0).
2. Disclosure. When sw w becomes some, every pad-family label of that tree (all j < J_CAP, all pad-path heights) is in Disclosed2899.
3. Event and bound. queryBadO keeps two WOTS clauses: (sw w = none and exists j < J_CAP, (lt, rt) = pair_j v w), bounded by J_CAP * mA * mA; and "the answer target-decodes to cw0", bounded by mW, unchanged. Total stays <= c2899.
Reduction (PROVED on paper): (i) the winner index is a function of wotsRaw alone, exactly as in G, so "everything before the winner failed" is a fact about raw answers and says nothing about undisclosed circuit values; (ii) every discarded frame lies in the planted prefix before the winner, so its answer target-decodes to none (firstSome_some_spec, BlindGame2899/Patch.lean:240) and can never be the cw0 hit; G already treats failed prefix counters this way (allowedAns, BlindSim2899B1.lean:411-414); (iii) disclosing the pad family at signing makes those frames Case-1 answers, so no single-width guess with a union over j appears; only squared terms carry J_CAP.
Design conditions: verifier rejects counter >= W on the three upper layers; search order (j, c) ascending, pads from (seed, tree address, j) only; the pad leaf is not an addressable signing position; the carried digit depends on w only (it does: topDigitV v w is a top-tree node, carry1/main/NOTES-security.md:133, and the top tree has no pad).

(a) MAP
- Final sum: ideal_secure_2899_of_O (IdealSecure2899Final.lean:690-754): beta2899 Q + 2*epsPR + 2^-138, through real_le_trimmed, CapReduce.trimmed_ideal_le_plain (the 2^-138), trimmed_le_detached, detached_le_family_explicit. CITED.
- Per query: r97Cost = Pr[detBadH] + c2899 * E[#recorded non-message Case-2 queries], count <= Q (:613-635). c2899 = (2^58+69)/(69*2^179) = 2^-127.1085 (Ext12/MaxForm2899Closure.lean:257). CITED, CHECKED.
- The signer's own queries are never charged: answered from secrets (SignSecrets.lean:73); the trim uses one call per request (Trim.lean:110). So an honest-side event has no per-call allowance. CITED.
- Adversary query at a layer frame, queryBadO (BlindProjO2SiteCost.lean:515-530), per query, address in the frame: unsigned-pair guess mA*mA (:984-1002, not_disclosed_honestMsgChild, Disclosed.lean:329); answer decodes to the one target wotsTarget, mW = 474/2^136 (:1003-1012); mW + mA*mA <= c2899 (:221).
- Planted answers: fullOverlay (Overlay.lean:287-293) at the honest pair inside inSearchPrefix; wotsRaw sampled independently of v (:224-237); M_WOTS = 2^23 (Frame.lean:32). CITED.
- finalBad (BlindSim2899B1.lean:478-484). Layer search failure prob_wotsLeaf_fail <= 2^-30 (IdealSecure2899Final.lean:339) feeding Fwots (:83) and epsPR = 2^-160.
- Room: the O5 per-query sum with cap slack is 0.999059420 * 2^-127, room 0.000940580 * 2^-127 = 2^-137.054; reproduces the study's figure. CHECKED against Ext16/CoverGTOcc2899.lean:428-440, 643-654.

(b) CHANGES
- Query-counting terms: unchanged. PROVED.
- Unsigned-pair guess: mA^2 becomes J_CAP * mA^2, about 2^-238; the slack in mW + mA^2 <= c2899 is 2^-136.15. CHECKED.
- Output hit: unchanged, one target per address. PROVED on paper.
- Planting: index becomes (rank, c); honestMsgPair becomes a canonical pair depending on wotsRaw through the winner; G's backward machinery should apply to that canonical slice. CONJECTURE.
- Circuit model: Site is a static inductive (Security/Circuit.lean:187-201) and frame q is syntactic; a pad-path hash at height >= 1 does not carry j, so which family member a query matches depends on v. The main structural cost.
- Disclosure: the signature shows only canonical values; discarded pads stay independent of the view, and the proof may hand all of them over at signing. PROVED on paper.
Routes that do NOT fit (CHECKED, W = 144): (1) keep discarded pads undisclosed and call a query meeting one "bad": 403 pads on average x 2^-128.1 = 2^-119.45 per query, 198,690 x the room. (2) treat two equal pad pairs in one tree as a bad event: 2^-123.54 per signer call, 11 x the whole 2^-127, and signer calls carry no allowance. Duplicates must be handled exactly, by rank.

(c) ATTACKS
- Pre-querying at an unsigned address: RULED OUT (both children undisclosed, J_CAP * mA^2).
- Using "everything before the winner failed": RULED OUT (winner independent of v).
- Second signature through another pad index: RULED OUT (a discarded pair's W frames all failed with the authentic digit; counters >= W rejected; a discarded path value never equals the canonical one at the same site, since equality at any height propagates to equal pairs, contradicting failed-then-succeeded).
- Second signature through another counter on the canonical pair: RULED OUT as new (below the winner failed; above is fresh, mW per query, as in G).
- Decoded word equal to cw0 under a wrong digit: RULED OUT if carry1's order is kept (node equation before wotsBind, carry1/SPEC.md:46).
- Several signatures through one lower tree: RULED OUT (deterministic in seed, address, oracle; independent of message and leaf).
- Forging at the pad leaf's position: RULED OUT only if the position ranking excludes it; otherwise a new 1/M_c leaf-hash term (the pad value is disclosed by a signature at the neighbouring leaf).
- Path rejection and cap reduction: OPEN. With J_CAP * W <= 2^23 a layer search fails below 2^-208 (CHECKED), but nL_dvd256 (CapReduce2899.lean:109) requires each lower layer's leaf count to be 256*k, k >= 1672, which 511-leaf trees break. The study does not mention it.
- Carried digit against pad index: RULED OUT.
- Worst-case signer time: OPEN (3 * 2^23 trials plus pad paths; the study's < 49e9 cycles is an allowance).

(e) ARITHMETIC for carry1 (CHECKED; scripts grid.py and grid2.py, python3 -I)
carry1 SMALL 1189 bits, raw 21802, payload 22991 (+1 pad bit), 2874 bytes. Verifier limit: 2874->2357, 2873->2356, 2870->2354, 2869->2353, 2868->2352 (carry1 verifier 2352).
W= 64: SMALL 1147, payload 22949 -> 2869; 7 agreed 22942 -> 2868
W= 96: 1148, 22950 -> 2869; 22943 -> 2868
W=128: 1150, 22952 -> 2869; 22945 -> 2869
W=144: 1150, 22952 -> 2869; 22945 -> 2869
W=256: 1153, 22955 -> 2870; 22948 -> 2869
Largest uniform W with SMALL <= 1150 bits: 158; <= 1149 bits: 125 (product W1*W2*W3 <= 1,976,412).
G room: log2(65536/65315.48)*B/16 = 1138.2 blocks. Grid cost in moment-equivalent blocks (study form / exact batch form): W=64 29663/29649; W=96 19678/19664; W=128 14723/14709; W=144 13076/13062; W=256 7335/7321.
Positions: (511,511,1023,418) 111,658,995,294; (511,511,1014,418) 110,676,658,092; floor 110,580,000,000; (511,511,1013,418) is below the floor.
Signing budget: 13,062 at W=144 against 1,138 room + 3,533 from three pad leaves (radical/b3-machine.md:94) + 8,469 from nine more layer-2 leaves (ESTIMATE, 941 each). Blocks left with (511,511,1014,418): W=144: 78; W=158: 1,244; W=128: -1,568; W=125: -1,924; W=96: -6,524. No further leaf can go.
2,869: any W from 144 to 158, no agreement needed, zero pad bits; W=158 is the better choice.
2,868 with seven agreed bits needs W <= 125 and does not fit the signing moment. The only combination found that reaches 22,944 bits is W=158 with EIGHT agreed bits; the verifier is then exactly at 2,352. OPEN: whether key generation pays for the eighth bit.
The grid on carry1 gives 2,869, or 2,868 with an eighth agreed bit; it does not reach 2,864 by itself.

FILES OF G WHOSE STATEMENTS CHANGE
Params, Codebook (position ranking without the pad), Scheme, SchemeCodec; Security/Circuit (site family, honestMsgPair, honestWotsSearch, signer evaluation, backward lemma), Security/WaveD/WotsPatch2899 (Disclosed2899), BlindGame2899/{Localize, Disclosed, Overlay, OverlayLaw, SignSecrets}; BlindSim2899B1/B2/B3/C, BlindProjO2{SiteCost, SignCap, Couple}; CapReduce2899 (nL, kCap, memQB'), IdealSecure2899Final (prob_wotsLeaf_fail, htSearchCap_eq_htRadix, wLeafOf), Ext12/MaxForm2899Closure (leaf counts); budgets and machine.

FIRST COMPILE GATE
One layer, one leaf: the grid form of peel_layer4 / fullOverlay_law (BlindGame2899/OverlayLaw.lean:498, 1015) with planting keyed by pair rank, together with the grid form of honestWotsSearch_fullOverlay (SignSecrets.lean:203). If equal pad pairs cannot be handled exactly, it fails here.

PROOF WORK (ESTIMATE)
Security proof alone: 18 to 24 files, 70 to 110 new or restated lemmas; the site family in Circuit.lean is the largest item. The study's 35 to 55 lemmas in 10 to 15 files looks low: it does not count the semantic frame-to-site step or the cap-reduction divisibility. The remaining question for the compilation target and CapReduce2899.lean:109-200 is whether nL = 256*k is essential.
