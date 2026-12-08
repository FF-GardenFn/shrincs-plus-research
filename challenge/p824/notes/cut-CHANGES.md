Working notes from the build of the chain-sum reduction to 418; kept for their technical detail.

# CUT: 419 → 418 in layers 0, 1 and 3

The isolated change gives **2,314 verifier compressions** and still uses the live 2,825-byte wire. Layer 2, keygen, the searches and the top quotient codec are unchanged. All compared item 3 constants agree with both studies. [cut_values.json](cut_values.json) gives exact old and CUT-only values (including rationals); cum_a.tsv lists every new table entry. The paper's final 2,822-byte row also changes the wire and the searches.

## Params.lean: every changed line

Line numbers below are from the original parameter update. The build-2 repair also imports the list-product lemmas and adds two theorems at the end of the file; it changes no parameter values.

| Line | Declaration or documentation | Old | New |
|---:|---|---|---|
| 15 | Header, `V` | [419, 419, 471, 419] | [418, 418, 471, 418] |
| 17 | Header, `T_l` | [42176, 42176, 35297, 42176] | [42681, 42681, 35297, 42681] |
| 18 | Header, `R_l` | [672396, 672396, 733984, 2689581] | [680443, 680443, 733984, 2721772] |
| 254 | `htV`, default | 419 | 418 |
| 271 | `htCarryT`, default | 42176 | 42681 |
| 275 | `htMaxCtr 0` | 672396 | 680443 |
| 276 | `htMaxCtr 1` | 672396 | 680443 |
| 278 | `htMaxCtr`, default (layer 3) | 2689581 | 2721772 |
| 281 | `N_HTX_0` | 4286127012070756289282200381174720 | 4235435847296044771504420980982282 |
| 296 | `htAuth0HiRadix`, default | 212 | 209 |
| 411 | `VERIFY_COMPS` | 2317 | 2314 |

`htAuth0RemLim` is computed, not another literal. `htPrBits = [23,23,30,92]`, `htPrT = [80000,200,18,2]`, `K_HIT_144 = 123361`, `M_PR = 209076912225`, `KEYGEN_COMPS = 392639` stay. `verify_comps_le_limit` now compares 11,625,536 with 11,641,825 (CUT alone), or 11,629,462 with the compact wire size. The latter slack is 3,926, less than one 5,024-unit block.

## Rank, carry and machine metadata

Values below apply to each of layers 0, 1 and 3 unless specified. Layer 2's rank count stays 5121481004616311638767084951349019.

| Quantity | Old | New |
|---|---:|---:|
| Low 64 bits of N | 16468885916721624000 | 13790869506528576010 |
| High 64 bits of N | 232351410901795 | 229603437353067 |
| `N_ACC = K*N` (target-hit numerator over 2¹⁴⁴) | 528740914336060566602141521222094633920 | 522487601558287379057556876634955289802 |
| `K*T` (quotient gate) | 5202873536 | 5265170841 |
| `K*T*N` (raw 144-bit gate) | 22300176803037690457011920799063063280209920 | 22300293322109263625555585051656526724039162 |
| `htAuth0RemLim = ceil(M/T)` | 4286205600975639195630637333984420 | 4235491376180233797589507279541878 |
| `BARRETT_M0 = floor(2^175/N)` | `0x9b0fc9626c0915aa` | `0x9ceae12d3ca197e9` |
| Geometric signing factor, numerator over 10⁷ | 11427303 | 11446857 |

`T = floor(M/N)`, `M = 136·2^120`. The high radix is the ceiling of the remainder limit divided by 2¹⁰⁴. The target-hit probability is `K*N/2^144`, whereas the full carry gate accepts `K*T*N` raw values. For the new shapes the reduced target probability is **261243800779143689528778438317477644901 / 11150372599265311570767859136324180752990208**. With this probability p, the cap is the ceiling of `2·htPrBits·(6931471808/10^10)/(p·(2+p))`, the sufficient inequality actually used in Lean. The audit checks this ceiling and the Barrett error bound, including for unchanged layer 2.

**WotsCode.lean.** The header and `dpHalfEval_0` change from `dpHalfEval 43 41 11 11 419 = old N_HTX_0` to the corresponding equality at 418 and the new count. Its proof remains `decide +kernel` on the sliding-window DP. `dpCnt_total_eq` specializes this equality; `card_validWotsX`, `mitmPref_total`, `unrankWots_validX`, `rankWots_unrankWots` and `unrankWotsEquiv` already quantify over the layer. The bounds `wots_x144_cap` and `htCarryT_mul_nHtx_le_merkle` and the equal-size carry fibers still hold. No change to `dpHalfEval_2`.

**Machine/Rodata.lean.** Only the definition `BARRETT_M0` changes. `barrettM_eq_div` still computes the quotient exactly. `RodataAt.htMeta` checks all 4 × 16 aligned words against the definitions, including the seven rank-related words; `RodataAt.smallHead` checks all ten head digits against the codec. Both read the shared image bytes through `rodataWord`. The symbolic statements and their finite kernel checks require no edits. `LeafMathSpecs.barrett144_bounds` and `divmod144_spec` consequently use the new reciprocal.

## Where the table lives and exactly what changed in the images

`Machine/Images.lean` constructs `⟨verifyCode, rodataBytes⟩` and `⟨signCode, rodataBytes⟩`. Neither contains a serialized cumulative table. Each runs `build_dp0_only` twice, then `build_cum_a` once. At runtime both write consecutive 128-bit little-endian entries in scratch RAM starting at **0x40000**. For left sum s, write the prefix at index 2s; the next increment counts left halves with no 41 paired with right halves with at most one 41. The following increment counts left halves with one 41 paired with right halves with no 41. Entry 0 is zero; the last entry is N. Repeated prefixes represent empty intervals.

| Shape A table property | Old | New |
|---|---:|---:|
| Split sums, inclusive | 0..419 | 0..418 |
| Builder iterations | 420 | 419 |
| Last / sentinel index | 840 | 838 |
| Entry count | 841 | 839 |
| Byte size | 13456 | 13424 |
| Exclusive end address | 0x43490 | 0x43470 |
| Builder steps / cycles (excluding caller JAL) | 12616 / 20176 | 12586 / 20128 |

The DP0 row stride (8192 bytes), its zero padding (64 words), and the rounded shape-A row width (420) do **not** change. Shape B still builds DP0 for V=471, rounded width 472, and scans the split linearly.

image_patch.txt gives every old/new **changed byte** per image, plus each resulting little-endian word and VM address. Code byte offsets below are relative to the start of each image's instruction stream (PC base 0x1000); the shared data list has its own offsets (VM base 0xfffbf0).

| Operand | verify code offset | sign code offset | Old instruction word | New instruction word |
|---|---:|---:|---:|---:|
| Shape A DP setup, V | 0x00f8 | 0x0064 | 0x1a300693 | 0x1a200693 |
| Builder, right zero-exception row start | 0x075c | 0x0e18 | 0xf1878793 | 0xf1078793 |
| Builder, right one-exception predecessor start | 0x0764 | 0x0e20 | 0xdd080813 | 0xdc880813 |
| Builder, V+1 iterations | 0x0768 | 0x0e24 | 0x1a400893 | 0x1a300893 |
| Unrank binary-search upper index | 0x085c | 0x0f18 | 0x34800313 | 0x34600313 |

The two pointer changes each subtract 8 (one DP0 cell). In the 1,040-byte RODATA, words 5..11 at `128*l + 8*j` change only for l=0,1,3: V, T, cap, K·T, N low, N high, reciprocal. In `SMALL_HEAD` at +0x3c0, slots 0/1/3 get the new caps, slots 5/6/8 the new auth0 high radix. Slot 4 stays **70** for the isolated change. This changes 102 data bytes shared by sign and verify and six code bytes in each (five words). The image sizes stay 1,768 / 7,360 / 10,440 bytes (keygen / verify / sign); keygen is byte-identical.

**Source declarations.** In `Machine/ImagesData.lean`, the metadata changes are confined to `rodataBytes_0`, `rodataBytes_1`, `rodataBytes_3`, `rodataBytes_4`; the instructions to `verifyCode_0`, `verifyCode_1`, `verifyCode_2`. In `Machine/ImagesSign.lean`, only `signCode_0` and `signCode_3` change. The numbers in the preceding table are also the only changes in the proof-side mirrors: `Machine/LayoutSign.lean: CODE_sg_start`; `Machine/LayoutVerify.lean: CODE_vf_start, CODE_build_cum_a, CODE_unrank_wots_mitm`. The two shared blocks are defined once in LayoutVerify; LayoutSign imports them. The six `codeAt_{SG,VF}_...` proofs for these starts and shared routines still check the entire image slices. No offsets, jumps, list lengths, packaging or code outside those operands changed.

## Machine proof declarations

These are all textual definition/theorem changes beyond Params, WotsCode, Rodata and the image/layout literals above. “A” means the 22-digit shape. For the changes below, the old→new prefix, loop and address bounds are those in the table above.

| File in Machine/ | Definition or theorem | Old → new in its statement or proof |
|---|---|---|
| SgWotsDpMath | `cumARange`, `CumATableAt`, `CumATableAt.of_memEqOutside` | End 0x43490 → 0x43470; quantified entry bound ≤840 → ≤838. |
| SgWotsDpMath | `cumAVal`, `cumAVal_even`, `cumAVal_odd`, `cumAVal_838`, `cumAVal_lt_pow128` | Evaluate counts at 418 instead of 419; total prefix at 419 instead of 420; sentinel at 838 instead of 840. The pre-existing theorem name already said 838. |
| SgWotsDpProof | Module comment only | A shape 11/43/419 → 11/43/418. The row builder and its proof are parameterized by V. |
| SgWotsCumAProof | `bcuma_half0`, `bcuma_half1a`, `bcuma_half1b`, `bcuma_step` | DP assumption, right index and prefix products use V=418; s + remaining = 419 instead of 420. The per-iteration statements still compose to 30 steps and 48 cycles. |
| SgWotsCumAProof | `bcuma_loop`, `buildCumA_spec` | Loop 420 → 419; ending index 840 → 838; frame ends 32 bytes earlier. Full spec establishes the new in-memory table; the existing ≤21000 cycle ceiling remains valid. |
| SgWotsSplitBsearch | `mitmSplit_from_cumA`, `uwm_bsearch_loop`, `uwm_bsearch_phase` | Bracket lo < 840 → lo < 838; initial hi 840 → 838. The decoded right sum is now 418 − lo/2; both prefix classes use 418. |
| SgWotsUnrankSplit | `uwm_split_spec` | A DP assumption and the A branch’s concrete `htV` equality 419 → 418. |
| SgWotsUnrankProof | `uwm_body_spec`, `unrankWotsMitM_spec` | A DP premise and propagated table at 419 → 418. |
| VfCommonHelpers | `cumAVal`, `CumAInMem`, `CumAInMem.of_memEqOutside` | Prefix sum 419 → 418; retained cells ≤840 → ≤838; byte range length 0x3490 → 0x3470. |
| VfWotsDpProof | `dp0RowsCost_A_st`, `dp0RowsCost_A_cyc` | Row-cost argument 419 → 418. Rounded row lengths leave the evaluated bounds 22231 and 22264 unchanged, both ≤22300. |
| VfCumAProof | `cumAVal_lt_2p128`, `cumAVal_even`, `cumAVal_odd`, `cumAVal_next_even` | The even/odd formulas and 128-bit bound use V=418; last index 838 and total-prefix argument 419. |
| VfCumAProof | `bcuma_iter_spec`, `bcuma_loop_spec`, `buildCumA_spec` | DP, right-pointer hypotheses and induction count at 418/419 instead of 419/420. Frame end 0x43470. Full `Steps` statement 12616/20176 → 12586/20128. |
| VfUnrankWotsBs | `cumA_split_eq`, `uwm_bsearch_spec` | Use the 418 split and <838 bracket instead of 419 and <840. Ten bisection levels still suffice. |
| VfUnrankWotsProof | `cumAVal_even`, `cumAVal_838_eq`, `uwm_split_spec`, `unrankWotsMitm_spec` | Total at 838, not 840; start bisection at 838; right-sum arithmetic and DP premise use 418; preserved table ends at 0x43470. |

`SgWotsUnrankL/R` and `VfUnrankWotsLeft/Right` already take the sum/DP as parameters. `VfUnrankWotsSb` is the unchanged shape-B scan. No text in those files needs changing. The builders' `shrincs_block` declarations still refer to the layout slices; their initial symbolic register values thus track the patched instructions.

## Counts and dependent proofs

| Quantity for layers 0,1,2,3 | Old | CUT alone |
|---|---|---|
| Verifier chain compressions | 419,419,471,419 | 418,418,471,418 |
| Signing prefix chain steps, L·(W−1)−V | 505,505,621,505 | 506,506,621,506 |
| Entire verified HT layer, in blocks | 435,435,486,435 | 434,434,486,434 |
| Machine chains + WOTS leaf: blocks | 425,425,477,425 | 424,424,477,424 |
| Machine chains + WOTS leaf: oracle calls | 420,420,472,420 | 419,419,472,419 |
| Machine chains + WOTS leaf: step ceiling | 9449,9449,10378,9449 | 9430,9430,10378,9430 |
| Machine chains + WOTS leaf: cycle ceiling | 65539,65539,73332,65539 | 65388,65388,73332,65388 |

`Scheme.compBlocks_htChainM`, `SchemeCounts.compBlocks_htVerifyChainsM` and `sum_wotsNat_eq_htV` are parametric. On success `compBlocks_verifyHtLayerM_le` counts one WOTS query, V chain steps, six leaf blocks, then 9/9/8/9 joins. `compBlocks_verifyIdeal_le` adds one message block and 525 BGS blocks: **64 + 525 + 1725 = 2314**, down from 2317. Its numerical proof simplifies the definitions and does not need new proof text. The old “2,322” comments in SchemeCounts are already stale. `VfHtVerifyHelpers.wotsValid_sum_range` and `VfHtVerifyChains.hv_chains_leaf_spec` likewise specialize without edits; the latter's bounds are `190+59L+19V` steps and `972+59L+151V` cycles.

**Protected machine stages.** Here are all explicit old table/cap operands left in those files, with the intended replacements. The full DP0 predicates at 418 and 419 happen to reduce to the same padded row width; their machine argument register does not. Thus not every old type annotation is itself a failed proof.

| File / declaration | Integration change or consequence |
|---|---|
| `VfStartStages.vf_dpAndCumA_spec` | Lines 443, 474, 514: A shape 11/43/419 → 11/43/418. The actual call's x13 now holds 418. Lines 545, 548: use frame endpoint 0x43470 for the new cumulative builder; the union at line 451 may shrink likewise, or be kept conservative with a weakening proof. Existing setup ceilings 61800/69350 still cover the shorter run. |
| `SignProof.sg_setup_mid` | Lines 270, 383, 419: same A shape/actual x13 change for signer setup. `SgTrialCommon.SgLoopEnv.dpA` (124) should advertise 418. |
| `SgHtSignGrind.hs_grind_hit_spec` | Premise at 668 and saved table at 722: 419 → 418. The counter loop itself uses the new caps through HT_META. |
| `SgHtSignLayer.hs_one_layer_spec`, `HtSignProof.HsEnv.dpA`, `htSign_spec` | A premise / propagated table at SgHtSignLayer 128, 298 and HtSignProof 158, 676: 419 → 418. The cap-dependent numeric inequalities inside `hs_one_layer_spec` still hold; see below. |
| `VfHtVerifyLayer.hv_hwots_post_spec`, `hv_layer_spec`; `VfHtVerifyProof.htVerify_spec` | A hypotheses and preserved tables at VfHtVerifyLayer 371,608,704,742 and VfHtVerifyProof 426,467: 419 → 418. The existing layer ceilings (17,400 steps / 76,100 cycles for 0, 1, 3; 34,600 / 108,400 for 2) and the full HT ceiling (87,000 / 336,800) remain sufficient. `VerifyProof` consumes these facts parametrically; its header's 2317 should read 2314. |
| `VfDivmodLimbsProof.smallHead_prod_val` | Updated in build 4 alongside the codec. The `shrink_10/15/167_*/final` inequalities keep their limb counts. `VfUnpackSigSmall` and `VfUnpackSigLoops` use these identities. |
| `SgPackSigHorner.smallRadList_getD_val` | Maximum small-head digit **radix** 2689581 → 2721772. Still <2²²; the Horner limb bounds have room. |

In `hs_grind_loop_spec` the full-cap upper bounds are `2+52R` steps and `2+198R` cycles. For 0/1 they change 34964594/133134410 → 35383038/134727716; for 3, 139858214/532537040 → 141532146/538910858. Layer 2 stays 38167170/145328834. Including setup and body, `hs_one_layer_spec.hlyBnd`'s new step/cycle LHS pairs are (57459560,284963738) twice, (52243692,239564856), (141628668,539296880). The old declared layer ceilings (66000000,316000000) twice, (61000000,272000000), (171000000,652000000) still work for CUT. The 48,285 extra counters per four-layer pass are already priced in t1b's combined signing envelope.

**Codec.** The isolated head is **[680443,680443,733984,2721772,70,209,209,253,209,64]**; its product changes 9638902369386182098523387278110228480 → 9571042170133714939966804148738539520. Multiply by `146^5 * 136^166` for `smallRadList_prod_lt` and `BudgetWitnesses.SMALL_PROD_CERT` (exact decimal in cut_values.json). With the later wire change, replace only head index 4 by 111; the new product still fits 1,336 bits. BGS codebook radix 212 is unrelated and stays 212.

**Protected budgets.** The following values are sufficient for the original no-search recurrence; they must not be confused with the full three-search row.

- `BudgetsQueries.htTreeCost 3`: 516 → 517. In `compBlocks_htLeafSkipM_3` the literal digit sum at line 786 is 419 → 418: `11 + 22*42 − 418 = 517`. The full lower trees compute all chains, so `htSibCost + htTreeCost` at layers 0/1/2 stays 934718/934718/568318. `zTr3_N` is 517 and the existing (IP,FA,SN,SD) = (0,3,1002032768,10⁹) still certifies it.
- `BudgetWitnesses.zRr{0,1}_N/IP/FA/SN/SD`: (672396,2,894,1831526881,10⁹) → (680443,2,929,1875436691,10⁹); `zRr3_*`: (2689581,11,503,1405624203,10⁹) → (2721772,11,644,1546392184,10⁹). Recheck `zRr{0,1,3}_pow_ok` and `zTr3_pow_ok`. These feed `BudgetsSign.zR_le` and `zSibTree_le`. Layer 2's tuples are unchanged.
- `SR{0,1,3}_NUM`: 11427303 → 11446857 (denominator 10⁷). In `hSf_layer_{0,1,3}` and `ht_range_exp_layer_{0,1,3}`, replace the reduced hit fraction 8261576786500946353158461269095228655 / 348449143727040986586495598010130648530944 by the new fraction above, and the tail multipliers by the new caps. `BudgetsInfra.N_ACC` changes by evaluation, `ht_range_fail`'s case-by-case natural inequality remains true; `BudgetsSign.htSf_step` with the **old** SR numerator would fail.
- `BudgetsSign.hb4_0_le`, `hb4_2_le`: using the existing rounding grids, numerators of `a0R` over 10⁶, `b0R` over 4·10⁹, and integers `a2R,b2R` change (2282912911,78236,93832,866) → **(2294652298,79999,98553,908)**. Replace the copied literals in `levelCheckNat` and `levelOK_real` as well. `BudgetWitnesses.A0_UB_1E12/B0_UB_1E12`: (2282912910435592,19558873) → (2294652297014696,19999742); the exact fractions for both `hbR0_*_le` LHSs are in cut_values.json. The standalone `sign_mgf_total_le` certificate's ratio becomes 2528130675895243941143901672269350244303 / 39055612546930753712877767625000000; it is distinct from the 20-row bound.
- `BudgetsSign.Ujt` at 0..19, then its terminal value: **[20234,20313,20394,20475,20556,20638,20721,20805,20889,20974,21059,21146,21232,21320,21409,21498,21588,21678,21770,21841,1]**. Use with `levelCheckNat_all` and `zL3_U0_le`. Old U₀=20130; CUT-only U₀=20234 and moment 80917306218736002394909 / 1250000000000000000. After adding the searches the study's U₀ is **20357** with moment rounded up **65189.516609**; the separate integrated affordability check in cut_math.py reproduces that result.
- `BudgetWitnesses.VERIFY_COMPS_CERT`: 2317 → 2314 for `verify_le_budget` and the definitional `change` in `Budgets.submission_verificationCompressionLimit` (176). `S_BYTES_CERT` is still 2825 for CUT; 2822 is the compact wire size. The fixed-number witness declarations can still typecheck while certifying old values; update them along with their consumers.
- `SecCircuit.M_WOTS = 2²²` and `SecPatch.M_WOTS = 3342171` both still exceed every cap. Their `htSearchCap_M_WOTS` lemmas and `SecPatch.htMaxCtr_le_M_WOTS` therefore need no proof change. The old comments quoting 3,342,171 as the maximum are stale; the new maximum is 2,721,772. No CUT-specific change is required to `PairDP*`, `Occ*`, `Machine/Refines`, keygen, or the probability transfer lemmas: the retry exponents, thresholds, M_PR and K did not move.

## Build 2: Codec dependency

The first Codec failures in `errors-2.txt` exposed the old quotient bounds and head product. Two lemmas in `Params.lean` establish the corresponding facts for CUT. For the bound, `div_htCarryT_lt_auth0HiRadix` checks `136 * 2^16 ≤ hi * T` at the four layers, scales it by `2^104`, and applies `Nat.div_lt_iff_lt_mul`. Build 4 applies the source changes below.

## Build 3: kernel recursion in `Params.smallRadHead_prod`

The only Lean diagnostic in `errors-3.txt` is at the declaration on line 437. Reassociating the literal factors under symbolic `top` can expose a multiplication of `top` by the product of the five trailing radices. `prod_ten_factors` now proves the list-product identity on ten variables. A list equality checks just the lookup indices 0 through 3; congruence and the symbolic lemma give the original theorem without evaluating either product.

## Dependent source changes for compilation

Build 4 (`errors-4.txt`). The following edits are in the Lean sources under the 2,825-byte entry's `submission/ShrincsGolfCandidate/M167_2832/`:

- `Codec.lean`, `auth0Strip_rem_lt` (reported lines 131, 132, 134): use `div_htCarryT_lt_auth0HiRadix` on the node's natural value. Layers 0, 1 and 3 have carry 42681 and high radix 209; the same lemma covers the unchanged layer 2.
- `Codec.lean`, `smallRadList_prod_eq` (reported line 183): correct the exact product's counter caps and auth0 high radices. Use `smallRadHead_prod AUTH_TOP_HI_RADIX` and combine the three replicated blocks with `List.prod_append`, `List.prod_replicate` and `pow_add` on variable lengths.
- `Machine/VfDivmodLimbsProof.lean`, `smallHead_prod_val`: correct the duplicate head equality with the same parameter lemma. The unpacker's `hprod_all` uses both equalities and needs no edit.

The two source paths are included in the build file list for builds that copy from the manifest. Five named targets import Codec; the limb proof is a downstream consistency fix. Exact integer checks passed for the largest Merkle input on all four layers, both theorem products, the 1,336-bit capacity and the unpacker's limb bounds. Lean compilation requires the build host.

## Reproduction and validation

From the workspace root:

```sh
python3 -B work/cut_math.py
python3 -B work/cut_math.py --json --table /tmp/cut-cum-a.tsv
python3 -B work/table_patch.py --copy-to /tmp/cut-machine > /tmp/cut-byte-map.txt
python3 -B work/check_images.py --source /tmp/cut-machine
```

`table_patch.py` prints the complete RAM table **for each image** as well as the physical patch. `--summary` omits the per-entry RAM rows. `--source DIR` accepts the original or already-patched Machine directory; `--apply` applies the same patch in place. It locates instruction blocks in concatenated live lists, checks the old/new words in its patch, and replaces only their literal digits. The preview copies and the applied files were byte-identical. A separate segment-by-segment diff against the original matched every old/new offset in image_patch.txt. On a copy with the wire format’s top radix already set to 111, the patch preserved it; a conflicting metadata word in the patch stopped the patch before it wrote any file. For the original images, `check_images.py --baseline --source DIR` checks the 419 profile.

The arithmetic counts bounded digit strings by inclusion/exclusion, checks the half-table sum against the full-word coefficient, and compares every field of each of the four layer records of both study rows. It also checks the power witnesses, tails' parameters, SMALL products, compression cross-slacks, and the cut-dependent retry prices (all ten double and twenty triple allocations). Nothing in the studies is used to generate the table or patch.

One auxiliary value differs **between** the studies, outside item 3: for the row with repeated lower trees, the coefficient `a2R` is 145,043 / 145,733 (2,823 / 2,822 bytes) in t1a and 145,101 / 145,791 in t1b. The first bounds `z^(4·32767)` directly with outward rounding; the second uses the coarser 1/1024-bit power grid. Recomputing both gives the published values and the same 20 retry rows and final moments. Neither is an error in the CUT constants.

Separately, the RV64 checker executed both DP builders and the cumulative builder in each image, checking the computed RAM against the independent integers and the complete CodeAt slices against the code lists. The old table SHA-256 was `5e3bc6dcfdb9ed0ca61675116ee2275f80c3e44d59ec8043b154c7f09b4b90e2`; the new one is `bd203b6940b5d365a65fd62eca40e1363066d5ae702e93495f0eba3da170737f`. Per patched image: 1,594 first/last rank probes across all reachable split intervals and 124 full unrank → independent rank round trips, including the unchanged layer 2. No Lean toolchain or imported build project is present here; these are executable arithmetic/image checks, **not** a Lean build. The updated proof sources still require a configured Lean build with the dependencies present.

