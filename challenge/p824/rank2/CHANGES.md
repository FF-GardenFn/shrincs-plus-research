Working notes from the build of the 2,822-byte rank tables and machine proofs; kept for their technical detail.

# Rank tables for the 2,822-byte row

`RodataAt` and `rodataWord` in `Machine/Rodata.lean` now read `M167_2822.Machine.SVImages.svRodata`, the 1,040 bytes bound to both images at `0xfffbf0`. The existing name `rodataBytes_length` now gives the length of that bound list, so callers can still use it for `signImage.data.length` and `verifyImage.data.length`.

The field accessors cover all 16 HT words in each layer (including the carry gate, rank limbs, and Barrett reciprocal), all eight HMSG words, the BGS metadata and suffix counts, and all ten SMALL head words. The head is `[680443, 680443, 733984, 2721772, 111, 209, 209, 253, 209, 64]`. `RodataAt.smallHead_top` specializes the lookup at byte offset `0x3e0` to 111. The memory preservation lemmas keep their signatures.

`SgWotsCumAProof.buildCumA_spec_exact` exposes the exact `Steps image s 12586 20128 t` result, with the original register and memory postconditions. The signing setup's `buildCumA_spec` still supplies its 21,000-cycle bound. The verifier already exports the exact cost. Both builders write 839 entries in `[0x40000, 0x43470)`; entry 838 is `4235435847296044771504420980982282`. The DP, split, and unranking identities from the first pass are unchanged.

The rank proofs take `CodeAt image base CODE_…` as a premise. The images retain those shared list names, so no per-image copy or address substitution is needed. The concrete facts in `AutoLayout` are:

| Shared block | Signing fact and PC | Verification fact and PC |
|---|---|---|
| `CODE_build_dp0_only` | `codeAt_SG_build_dp0_only` · `0x1d14` | `codeAt_VF_build_dp0_only` · `0x1658` |
| `CODE_build_cum_a` | `codeAt_SG_build_cum_a` · `0x1df0` | `codeAt_VF_build_cum_a` · `0x1734` |
| `CODE_unrank_wots_mitm` | `codeAt_SG_unrank_wots_mitm` · `0x1ea8` | `codeAt_VF_unrank_wots_mitm` · `0x17ec` |

The last two lists are aliases of the supplied VF lists; the image module proves the SG lists equal them. The `CODE_divmod_128_64` and `CODE_divmod_limbs32` helper names also remain valid. All five complete lists match the corresponding first-pass words.

**Provisional verify files (all edits):**

- `VfCommonHelpers.lean`: import `Scheme` directly in place of the unused `SchemeCounts`. Use the qualified row data for the initial write and frame proof. Change `verify_init_mem`'s input from Wide `Sig` to `CompactSig`, keep its readback at `S_BYTES`, and use `S_BYTES ≤ WIDE_BYTES` for the address bounds. `SigInMem`, `DigestInMem`, and the DP and cumulative predicates are unchanged.
- `VfDivmodLimbsProof.lean`: prove the closed ten-factor `smallHead_prod_val` directly; the first pass's `smallRadHead_prod` is absent from DEF. `AUTH_TOP_HI_RADIX` now reduces to 111. Use `WIDE_BYTES` for the hypotheses and bounds in `readBuffer_sub_raw`, `small_limb4_of_readBuffer`, and `small_limb3_of_readBuffer`: these read the expanded 2,825-byte buffer, including its last three bytes. All limb counts and the division routine are unchanged.

**Validation.** The supplied Lean arrays match the 2,822-row binaries byte for byte; data SHA-256 is `5c93740dc3abfc8e4ef87c81bb38f24eeabb4238056ae96e8e28ecc0f3d10d0b`. Replaying the DP and cumulative builders in each image matched every table entry, the exact write range, and both costs. Per image, 1,594 boundary ranks selected the expected split and 124 full unrank/rank round trips covered all four layers, including shape B.

Isolated Lean 4.33.1 kernel checks passed for the linked code and its rank slices, the HT/HMSG/SMALL word values, both reciprocals, the head product, and all eight limb-shrink bounds. The Wide read proofs and compact initialization proof were also checked against the upstream memory lemma signatures, using the row's actual sizes, image data and input-buffer fold. A full project build is pending: this checkout lacks the organizer's compiled dependencies (`Params.lean:1:0: unknown module prefix 'ShrincsGolf'`). The following build targets cover all 13 files in `OWN.txt` (including imports):

```bash
lake build ShrincsGolfCandidate.M167_2832.Machine.{SgWotsDpProof,SgWotsCumAProof,SgWotsUnrankProof,VfWotsDpProof,VfUnrankWotsProof,VfDivmodLimbsProof}
```
