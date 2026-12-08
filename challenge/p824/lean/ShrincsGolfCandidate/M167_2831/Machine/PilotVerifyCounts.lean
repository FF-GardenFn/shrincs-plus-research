-- New file of the 2,831-byte entry (Apache 2.0); see the submission note.
import ShrincsGolfCandidate.M167_2832.Scheme

/-!
# Pilot verifier compression bound (`PilotVerifyCounts.lean`)

Part of the 2,831-byte pilot. `compBlocks h (verifyIdeal pk msg sig) ≤ VERIFY_COMPS` (2,322) for every
oracle, public key, message and compact signature, for the pilot `Scheme.verifyIdeal` (compact decode, the
message residue carried to layer 3, eight joins, late restoration, at most one last join).

The BGS and chain counting lemmas are the accepted `SchemeCounts` ones, copied under `pv_` names in this
namespace so that the verifier proofs do not depend on the keygen/sign half of `SchemeCounts` (ported separately). They are statements about unchanged definitions.
-/

namespace ShrincsGolfCandidate.M167_2831.Machine.PilotVerifyCounts

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open scoped BigOperators

private theorem pv_unrankL_sum3 (rk : Fin BGS_NL) :
    (unrankL rk.val).getD 0 0 + (unrankL rk.val).getD 1 0 + (unrankL rk.val).getD 2 0 = BGS_EL := by
  have h := BgsCode.rLDigit_sum rk
  rw [Fin.sum_univ_three] at h
  exact h

private theorem pv_unrankM_sum4 (rk : Fin BGS_NM) :
    (unrankM rk.val).getD 0 0 + (unrankM rk.val).getD 1 0 +
      (unrankM rk.val).getD 2 0 + (unrankM rk.val).getD 3 0 = BGS_EM := by
  have h := BgsCode.rMDigit_sum rk
  rw [Fin.sum_univ_four] at h
  exact h

private theorem pv_unrank0_sum4 (rk : Fin BGS_N0) :
    (unrank0 rk.val).getD 0 0 + (unrank0 rk.val).getD 1 0 +
      (unrank0 rk.val).getD 2 0 + (unrank0 rk.val).getD 3 0 = BGS_E0 := by
  have h := BgsCode.r0Digit_sum rk
  rw [Fin.sum_univ_four] at h
  exact h

theorem pv_compBlocks_bgsVerifyOwnerClimbM (h : Hash) (pos ri owner L : Nat) (eds : List Node) (ds : List Nat) :
    ∀ rem k idx cur,
      compBlocks h (bgsVerifyOwnerClimbM pos ri owner L eds ds rem k idx cur) =
        ∑ j ∈ Finset.range rem, (bgsRoundCap ri (L - 1 - (k + j)) + ds.getD (L - 1 - (k + j)) 0 + 1) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [bgsVerifyOwnerClimbM]
  | succ rem ih =>
    intro k idx cur
    rw [bgsVerifyOwnerClimbM, compBlocks_bind, compBlocks_bgsGuardChainM,
      compBlocks_bind, compBlocks_bgsGuardChainM,
      compBlocks_bind, compBlocks_hQuery, blocks_wireBgsNode, ih, Finset.sum_range_succ']
    have hsumEq : (∑ x ∈ Finset.range rem, (bgsRoundCap ri (L - 1 - (k + 1 + x)) + ds.getD (L - 1 - (k + 1 + x)) 0 + 1)) =
        ∑ x ∈ Finset.range rem, (bgsRoundCap ri (L - 1 - (k + (x + 1))) + ds.getD (L - 1 - (k + (x + 1))) 0 + 1) := by
      apply Finset.sum_congr rfl; intro x _
      rw [show k + 1 + x = k + (x + 1) by omega]
    rw [hsumEq]; simp only [Nat.add_zero]; omega

theorem pv_compBlocks_bgsVerifyRoundM_11 (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p 11 childRoot) = 46 := by
  unfold bgsVerifyRoundM
  have hsum := pv_unrankL_sum3 gd.rk11
  have hds : gd.roundDigits 11 = BgsCode.unrankL gd.rk11.val := rfl
  simp only [↓reduceIte, compBlocks_bind, compBlocks_bgsGuardChainM, pv_compBlocks_bgsVerifyOwnerClimbM,
    bgsRoundL, hds]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.reduceSub,
    bgsRoundCap, show (11 : Nat) ≠ 0 by decide, ↓reduceIte, capL, BGS_EL] at hsum ⊢
  omega

theorem pv_compBlocks_bgsVerifyRoundM_mid (h : Hash) (gd : GoodDigest) (p : ParsedSig)
    {ri : Nat} (h1 : 1 ≤ ri) (h10 : ri ≤ 10) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p ri childRoot) = 45 := by
  unfold bgsVerifyRoundM
  have hr11 : ri ≠ 11 := by omega
  have hr0 : ri ≠ 0 := by omega
  have hsub : ri - 1 < 10 := by omega
  have hsum := pv_unrankM_sum4 (gd.rkM ⟨ri - 1, hsub⟩)
  have hds : gd.roundDigits ri = BgsCode.unrankM (gd.rkM ⟨ri - 1, hsub⟩).val := by
    unfold GoodDigest.roundDigits; simp [hr0, hr11, hsub]
  simp only [hr11, ↓reduceIte, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsLeafGL,
    compBlocks_pure, pv_compBlocks_bgsVerifyOwnerClimbM, bgsRoundL, hds]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.reduceSub,
    bgsRoundCap, hr0, hr11, ↓reduceIte, capM, BGS_EM] at hsum ⊢
  omega

theorem pv_compBlocks_bgsVerifyRoundM_0 (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p 0 childRoot) = 42 := by
  unfold bgsVerifyRoundM
  have hsum := pv_unrank0_sum4 gd.rk0
  have hds : gd.roundDigits 0 = BgsCode.unrank0 gd.rk0.val := rfl
  simp only [show (0 : Nat) ≠ 11 by decide, ↓reduceIte, compBlocks_bind, compBlocks_hQuery,
    blocks_wireBgsLeafGL, compBlocks_pure, pv_compBlocks_bgsVerifyOwnerClimbM, bgsRoundL, hds]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.reduceSub,
    bgsRoundCap, ↓reduceIte, cap0, BGS_E0] at hsum ⊢
  omega

theorem pv_compBlocks_bgsVerifyMerkleM (h : Hash) (pos : Nat) :
    ∀ auth k idx cur, compBlocks h (bgsVerifyMerkleM pos k idx auth cur) = auth.length := by
  intro auth
  induction auth with
  | nil => intro _ _ _; rfl
  | cons sib rest ih =>
    intro k idx cur
    rw [bgsVerifyMerkleM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerkle, ih, List.length_cons]
    omega

theorem pv_compBlocks_bgsVerifyFtsM (h : Hash) (gd : GoodDigest) (p : ParsedSig) :
    compBlocks h (bgsVerifyFtsM gd p) = 541 := by
  unfold bgsVerifyFtsM
  have hrounds : compBlocks h (bgsVerifyRoundsM gd p BGS_ROUNDS 0) = 538 := by
    change compBlocks h (bgsVerifyRoundsM gd p 12 0) = 538
    have hmid : ∀ rem cur, rem ≤ 10 →
        compBlocks h (bgsVerifyRoundsM gd p (rem + 1) cur) = 42 + 45 * rem := by
      intro rem
      induction rem with
      | zero =>
        intro cur _
        rw [bgsVerifyRoundsM, compBlocks_bind, pv_compBlocks_bgsVerifyRoundM_0, bgsVerifyRoundsM, compBlocks_pure]
      | succ rem ih =>
        intro cur hle
        rw [bgsVerifyRoundsM, compBlocks_bind, pv_compBlocks_bgsVerifyRoundM_mid _ _ _ (by omega) (by omega),
          ih _ (by omega)]
        omega
    rw [show (12 : Nat) = 11 + 1 from rfl, bgsVerifyRoundsM, compBlocks_bind,
      pv_compBlocks_bgsVerifyRoundM_11, hmid 10 _ le_rfl]
  rw [compBlocks_bind, hrounds, compBlocks_bind, pv_compBlocks_bgsVerifyMerkleM, compBlocks_pure]
  simp [sliceMerkle, BGS_U_LOG]

theorem pv_compBlocks_htVerifyChainsM (h : Hash) (ly tree lf s1i chainOff : Nat)
    (wdigs : WotsDigits) (p : ParsedSig) :
    ∀ rem c off acc,
      compBlocks h (htVerifyChainsM ly tree lf s1i chainOff wdigs p rem c off acc) =
        ∑ j ∈ Finset.range rem, wotsNat wdigs (c + j) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [htVerifyChainsM]
  | succ rem ih =>
    intro c off acc
    rw [htVerifyChainsM, compBlocks_bind, compBlocks_htChainM, ih, Finset.sum_range_succ']
    have hsumEq : (∑ x ∈ Finset.range rem, wotsNat wdigs (c + 1 + x)) =
        ∑ x ∈ Finset.range rem, wotsNat wdigs (c + (x + 1)) := by
      apply Finset.sum_congr rfl; intro x _; congr 1; omega
    rw [hsumEq, Nat.add_zero]; omega

private theorem pv_sum_wotsNat_eq_htV {ly : Nat} {v : WotsDigits} (hv : wotsValidX ly v) :
    (∑ j ∈ Finset.range (htL ly), wotsNat v (0 + j)) = htV ly := by
  have hL22 := htL_le_22 ly
  obtain ⟨⟨_, hzero, hsum⟩, _⟩ := hv
  rw [← hsum]; unfold wotsSum
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin 22 => i.val < htL ly) (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun j hj => ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hL22⟩)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩)
      (fun _ _ _ _ h => Fin.mk.inj_iff.mp h)
      (fun i hi => ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
      (fun j hj => by
        have hlt : j < 22 := lt_of_lt_of_le (Finset.mem_range.mp hj) hL22
        simp [wotsNat, hlt])
  · intro i _ hi; exact hzero i (by simp at hi; omega)

theorem pv_compBlocks_htVerifyClimbM (h : Hash) (ly tree : Nat) (authList : List Node) :
    ∀ rem k idx cur lastRaw,
      compBlocks h (htVerifyClimbM ly tree authList rem k idx cur lastRaw) = rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; rfl
  | succ rem ih =>
    intro k idx cur lastRaw
    rw [htVerifyClimbM, compBlocks_bind, compBlocks_hQuery, blocks_wireH, ih]; omega

/-- Per-layer bound. On layer 3 the climb stops after eight joins; the late restoration adds one join
    on success and none on a range failure (so the old `htHeight 3 = 9` still bounds it). -/
theorem pv_compBlocks_verifyHtLayerM_le (h : Hash) (gd : GoodDigest) (p : ParsedSig) (topCarry : Nat)
    (ly : Nat) (hly : ly < 4) (curLeft curRight : Node) :
    compBlocks h (verifyHtLayerM gd p topCarry ly hly curLeft curRight) ≤
      1 + htV ly + WOTS_LEAF_BLOCKS + (if ly < 3 then htHeight ly - 1 else htHeight 3) := by
  unfold verifyHtLayerM
  rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHWots, evalWithAnswerFn_hQuery]
  cases hdec : decodeHWotsCarry ly (h (wireHWots ly (htTree ly gd.posNat) (gd.htLeafAt ly) (p.rHt ⟨ly, hly⟩) curLeft curRight)) with
  | none => dsimp only; rw [compBlocks_pure]; omega
  | some pr =>
    rcases pr with ⟨wdigs, tDec⟩
    have hval : wotsValidX ly wdigs := ((decodeHWotsCarry_some_iff ly _ wdigs tDec).mp hdec).1
    dsimp only
    cases ha0 : auth0Reconstruct ly (p.auth0Rem ⟨ly, hly⟩) tDec with
    | none => dsimp only; rw [compBlocks_pure]; omega
    | some auth0 =>
      dsimp only
      rw [compBlocks_bind, pv_compBlocks_htVerifyChainsM, pv_sum_wotsNat_eq_htV hval,
        compBlocks_bind, compBlocks_hQuery, blocks_wireWotsLeaf]
      by_cases hlt3 : ly < 3
      · rw [if_pos hlt3, if_pos hlt3, compBlocks_bind, pv_compBlocks_htVerifyClimbM]
        rcases evalWithAnswerFn h (htVerifyClimbM ly _ _ _ _ _ _ _) with ⟨curH, _⟩
        dsimp only; rw [compBlocks_pure]; omega
      · rw [if_neg hlt3, if_neg hlt3, compBlocks_bind, pv_compBlocks_htVerifyClimbM]
        rcases evalWithAnswerFn h (htVerifyClimbM 3 _ _ _ _ _ _ _) with ⟨x, _⟩
        dsimp only
        cases authTopRestore p.authTopRem topCarry x with
        | none => dsimp only; rw [compBlocks_pure]; simp only [htHeight]; omega
        | some y =>
          dsimp only
          split_ifs <;>
            (dsimp only
             rw [compBlocks_bind, compBlocks_hQuery, blocks_wireH, compBlocks_pure]
             simp only [htHeight]; omega)

/-- Universal pilot verifier bound: at most `VERIFY_COMPS = 2,322` compressions for every input. -/
theorem pv_compBlocks_verifyIdeal_le (h : Hash) (pk : PublicKey) (msg : Message) (sig : CompactSig) :
    compBlocks h (verifyIdeal pk msg sig) ≤ VERIFY_COMPS := by
  unfold verifyIdeal
  cases hsig : decodeCompactSig sig with
  | none => dsimp only; rw [compBlocks_pure]; decide
  | some p =>
    dsimp only
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHMsg, evalWithAnswerFn_hQuery]
    cases hmsg : decodeHMsgCarry (h (wireHMsg p.r msg)) with
    | none => dsimp only; rw [compBlocks_pure]; decide
    | some pr =>
      rcases pr with ⟨gd, carryMsg⟩
      dsimp only
      rw [compBlocks_bind, pv_compBlocks_bgsVerifyFtsM]
      rcases evalWithAnswerFn h (bgsVerifyFtsM gd p) with ⟨bgsL, bgsR⟩
      dsimp only
      rw [compBlocks_bind]
      have h0 := pv_compBlocks_verifyHtLayerM_le h gd p carryMsg 0 (by decide) bgsL bgsR
      cases evalWithAnswerFn h (verifyHtLayerM gd p carryMsg 0 (by decide) bgsL bgsR) with
      | none => dsimp only; rw [compBlocks_pure]; simp only [htV, htHeight, WOTS_LEAF_BLOCKS, VERIFY_COMPS, Nat.reduceLT, ↓reduceIte] at h0 ⊢; omega
      | some r0 =>
        rcases r0 with ⟨⟨l0, r0n⟩, _⟩
        dsimp only; rw [compBlocks_bind]
        have h1 := pv_compBlocks_verifyHtLayerM_le h gd p carryMsg 1 (by decide) l0 r0n
        cases evalWithAnswerFn h (verifyHtLayerM gd p carryMsg 1 (by decide) l0 r0n) with
        | none => dsimp only; rw [compBlocks_pure]; simp only [htV, htHeight, WOTS_LEAF_BLOCKS, VERIFY_COMPS, Nat.reduceLT, ↓reduceIte] at h0 h1 ⊢; omega
        | some r1 =>
          rcases r1 with ⟨⟨l1, r1n⟩, _⟩
          dsimp only; rw [compBlocks_bind]
          have h2 := pv_compBlocks_verifyHtLayerM_le h gd p carryMsg 2 (by decide) l1 r1n
          cases evalWithAnswerFn h (verifyHtLayerM gd p carryMsg 2 (by decide) l1 r1n) with
          | none => dsimp only; rw [compBlocks_pure]; simp only [htV, htHeight, WOTS_LEAF_BLOCKS, VERIFY_COMPS, Nat.reduceLT, ↓reduceIte] at h0 h1 h2 ⊢; omega
          | some r2 =>
            rcases r2 with ⟨⟨l2, r2n⟩, _⟩
            dsimp only; rw [compBlocks_bind]
            have h3 := pv_compBlocks_verifyHtLayerM_le h gd p carryMsg 3 (by decide) l2 r2n
            cases evalWithAnswerFn h (verifyHtLayerM gd p carryMsg 3 (by decide) l2 r2n) with
            | none => dsimp only; rw [compBlocks_pure]; simp only [htV, htHeight, WOTS_LEAF_BLOCKS, VERIFY_COMPS, Nat.reduceLT, ↓reduceIte] at h0 h1 h2 h3 ⊢; omega
            | some r3 =>
              rcases r3 with ⟨_, finalRaw⟩
              dsimp only; rw [compBlocks_pure]
              simp only [htV, htHeight, WOTS_LEAF_BLOCKS, VERIFY_COMPS, Nat.reduceLT, ↓reduceIte] at h0 h1 h2 h3 ⊢
              omega

end ShrincsGolfCandidate.M167_2831.Machine.PilotVerifyCounts
