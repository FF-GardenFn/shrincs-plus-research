import ShrincsGolfCandidate.Bgs4.Ext2899.HB2_2899
import ShrincsGolfCandidate.Bgs4.Ext2899.CapReduce2899
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjHClose2899
import ShrincsGolfCandidate.Bgs4.Ext2899.DetFMBridge2899
import ShrincsGolfCandidate.Bgs4.Ext2899.BgsCoveredBridge2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b.PRTail2899
import ShrincsGolfCandidate.Bgs4.Budgets

/-!
# `IdealSecure2899Final`: Complete `IdealSecure` & `Certificate` assembly modulo `BlindProjOCount signPlain`

Tail7 overlay (2026-12-05): this copy keeps sections 1 to 5 (through `ideal_secure_2899_of_O`) and drops
section 6 (the `Certificate` assembly) with its three machine imports (`Machine.BuildTree`, `Machine.VerifyProof`,
`Machine.SignProof`). Those proofs are being rewritten for the Tail7 images; the assembly moves to the Tail7
final package. Nothing else differs from the parent.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.FinalAssembly

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899 (sampleVec decodeHWots0)
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjH
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899 (BgsBody)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
attribute [local irreducible] M_FTS M_WOTS

/-! ### 1. Survivor identification between `accOK ω` and `Ext12.survivors (Fwots ω.wotsRaw)` -/

private theorem prLeaves_div_lt (l : Fin 4) {x : ℕ} (hx : x < Ext12.prLeaves l) :
    x / 2 ^ htHeight l.val < 2 ^ htTreeBits l.val := by
  fin_cases l <;>
    (simp only [Ext12.prLeaves, htHeight, htTreeBits] at hx ⊢; omega)

private theorem prW_eq_htBitOffset (l : Fin 4) : Ext12.prW l = 2 ^ htBitOffset l.val := by
  fin_cases l <;> decide

private theorem htSearchCap_eq_htRadix (l : Fin 4) : htSearchCap M_WOTS l.val = htRadix l.val := by
  unfold htSearchCap M_WOTS
  fin_cases l <;> decide

/-- Map a layer-`l` prefix `x < prLeaves l` to its `WotsLeaf`. -/
def wLeafOf (l : Fin 4) {x : ℕ} (hx : x < Ext12.prLeaves l) : WotsLeaf :=
  ⟨⟨l.val, l.isLt⟩, ⟨x / 2 ^ htHeight l.val, prLeaves_div_lt l hx⟩,
    ⟨x % 2 ^ htHeight l.val, Nat.mod_lt _ (by positivity)⟩⟩

theorem wLeafOf_inj (l : Fin 4) {x y : ℕ} (hx : x < Ext12.prLeaves l) (hy : y < Ext12.prLeaves l)
    (heq : wLeafOf l hx = wLeafOf l hy) : x = y := by
  have h1 : x / 2 ^ htHeight l.val = y / 2 ^ htHeight l.val :=
    congrArg (fun w : WotsLeaf => w.tree.val) heq
  have h2 : x % 2 ^ htHeight l.val = y % 2 ^ htHeight l.val :=
    congrArg (fun w : WotsLeaf => w.leaf.val) heq
  rw [← Nat.div_add_mod x (2 ^ htHeight l.val), ← Nat.div_add_mod y (2 ^ htHeight l.val), h1, h2]

theorem wLeafOf_pos (l : Fin 4) (pos : Fin HT_INST) :
    wLeafOf l (show pos.val / Ext12.prW l < Ext12.prLeaves l by
      have hmul := Ext12.prLeaves_mul l
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hmul]; exact pos.isLt)) =
      wotsLeafOfPos ⟨l.val, l.isLt⟩ ⟨pos.val, lt_trans pos.isLt (by unfold HT_INST H_TOTAL; norm_num)⟩ := by
  unfold wLeafOf wotsLeafOfPos
  congr 1
  · apply Fin.ext; dsimp only
    rw [prW_eq_htBitOffset]
    unfold htTree; rw [Nat.div_div_eq_div_mul, ← pow_add]
  · apply Fin.ext; dsimp only
    rw [prW_eq_htBitOffset]; rfl

/-- Layer-`l` prefix failure indicator read directly from `wotsRaw`. -/
noncomputable def Fwots (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (l : Fin 4) (x : ℕ) : Bool :=
  if h : x < Ext12.prLeaves l then
    (firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
      (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) (wotsRaw (wLeafOf l h)))).isNone
  else false

theorem accOK_iff_survivors (ω : Sec) (gd : GoodDigest) :
    accOK ω gd = true ↔ posIdx gd ∈ Ext12.survivors (Fwots ω.wotsRaw) := by
  classical
  unfold accOK Ext12.survivors
  rw [decide_eq_true_eq, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have hpos : (⟨(posIdx gd).val, lt_trans (posIdx gd).isLt (by unfold HT_INST H_TOTAL; norm_num)⟩ : Fin (2 ^ H_TOTAL)) =
      ⟨gd.pos.toNat, gd.pos.isLt⟩ := by apply Fin.ext; rfl
  constructor
  · intro h l
    have hlt : (posIdx gd).val / Ext12.prW l < Ext12.prLeaves l := by
      have hmul := Ext12.prLeaves_mul l
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hmul]; exact (posIdx gd).isLt)
    unfold Fwots; rw [dif_pos hlt, wLeafOf_pos l (posIdx gd), hpos]
    have hsome := h ⟨l.val, l.isLt⟩
    unfold plantedWots at hsome
    cases ht : firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
        (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val)
          (ω.wotsRaw (wotsLeafOfPos ⟨l.val, l.isLt⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩)))
    · rw [ht] at hsome; simp at hsome
    · rfl
  · intro h l
    have hl4 : l.val < 4 := l.isLt
    have hF := h ⟨l.val, hl4⟩
    have hlt : (posIdx gd).val / Ext12.prW ⟨l.val, hl4⟩ < Ext12.prLeaves ⟨l.val, hl4⟩ := by
      have hmul := Ext12.prLeaves_mul ⟨l.val, hl4⟩
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hmul]; exact (posIdx gd).isLt)
    unfold Fwots at hF; rw [dif_pos hlt, wLeafOf_pos ⟨l.val, hl4⟩ (posIdx gd), hpos] at hF
    unfold plantedWots
    cases ht : firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
        (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val)
          (ω.wotsRaw (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩)))
    · rw [ht] at hF; simp at hF
    · rfl

theorem card_accOK_eq (ω : Sec) :
    (Finset.univ.filter fun gd : GoodDigest => accOK ω gd = true).card =
      (Ext12.survivors (Fwots ω.wotsRaw)).card * Ext16b.bodyCard := by
  have hf : (Finset.univ.filter fun gd : GoodDigest => accOK ω gd = true) =
      Finset.univ.filter fun gd : GoodDigest => posIdx gd ∈ Ext12.survivors (Fwots ω.wotsRaw) :=
    Finset.filter_congr fun gd _ => accOK_iff_survivors ω gd
  rw [hf, ← Fintype.card_subtype,
    Fintype.card_congr (Ext16b.gdEquiv.subtypeEquiv
      (p := fun gd => posIdx gd ∈ Ext12.survivors (Fwots ω.wotsRaw))
      (q := fun x : Fin HT_INST × BgsBody => x.1 ∈ Ext12.survivors (Fwots ω.wotsRaw)) fun _ => Iff.rfl),
    Fintype.card_subtype, ← Ext16b.card_bgsBody]
  have hp : (Finset.univ.filter fun x : Fin HT_INST × BgsBody => x.1 ∈ Ext12.survivors (Fwots ω.wotsRaw)) =
      Ext12.survivors (Fwots ω.wotsRaw) ×ˢ (Finset.univ : Finset BgsBody) := by
    ext x; simp
  rw [hp, Finset.card_product, Finset.card_univ]

/-! ### 2. `distF ω` has the same `evalSPMF` as `prDigest (survivors …)` + `MaxFormHyp`/`Cov2Hyp` transfer -/

theorem evalSPMF_eq_of_probOutput_eq {α : Type} {p q : ProbComp α}
    (h : ∀ x : α, Pr[= x | p] = Pr[= x | q]) : 𝒮[p] = 𝒮[q] := by
  apply PMF.ext
  intro o
  cases o with
  | none =>
    show Pr[⊥ | p] = Pr[⊥ | q]
    simp
  | some x =>
    exact h x

theorem evalSPMF_distF_eq_prDigest (ω : Sec) (hS : (Ext12.survivors (Fwots ω.wotsRaw)).Nonempty) :
    𝒮[distF ω] = 𝒮[Ext16b.prDigest (Ext12.survivors (Fwots ω.wotsRaw))] := by
  apply evalSPMF_eq_of_probOutput_eq
  intro gd
  obtain ⟨p0, hp0⟩ := hS
  let b0 : BgsBody := (⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩)
  have hne : ∃ gd0 : GoodDigest, accOK ω gd0 = true :=
    ⟨toGD p0 b0, (accOK_iff_survivors ω (toGD p0 b0)).mpr (by rwa [Ext16b.posIdx_toGD])⟩
  rw [probOutput_distF ω gd hne, card_accOK_eq ω]
  by_cases hok : accOK ω gd = true
  · have hmem : posIdx gd ∈ Ext12.survivors (Fwots ω.wotsRaw) := (accOK_iff_survivors ω gd).mp hok
    rw [if_pos hok, Ext16b.probOutput_prDigest_mem hmem, Nat.cast_mul, ENNReal.mul_inv]
    · left; exact_mod_cast (Finset.card_pos.mpr ⟨_, hmem⟩).ne'
    · left; exact ENNReal.natCast_ne_top _
  · have hnm : posIdx gd ∉ Ext12.survivors (Fwots ω.wotsRaw) := fun hm => hok ((accOK_iff_survivors ω gd).mpr hm)
    rw [if_neg hok, Ext16b.probOutput_prDigest_not_mem ⟨p0, hp0⟩ hnm]

theorem evalSPMF_sampleList_congr {D : Type} {d1 d2 : ProbComp D} (hd : 𝒮[d1] = 𝒮[d2]) :
    ∀ n : ℕ, 𝒮[R97.sampleList d1 n] = 𝒮[R97.sampleList d2 n]
  | 0 => rfl
  | n + 1 => by
    show 𝒮[d1 >>= fun x => R97.sampleList d1 n >>= fun xs => pure (x :: xs)] =
         𝒮[d2 >>= fun x => R97.sampleList d2 n >>= fun xs => pure (x :: xs)]
    rw [R97ProbBase.evalSPMF_bind_left hd]
    apply evalSPMF_bind_congr'; intro x
    exact R97ProbBase.evalSPMF_bind_left (evalSPMF_sampleList_congr hd n) _

theorem cov_congr_dist {G D : Type} {P1 P2 : R97.Prm G D} (hd : 𝒮[P1.dist] = 𝒮[P2.dist])
    (covered : List D → D → Prop) (t : List D) :
    R97.cov P1 covered t = R97.cov P2 covered t := by
  unfold R97.cov
  exact R97.ev_congr_S hd _

theorem Ycov_congr_dist {G D : Type} {P1 P2 : R97.Prm G D}
    (hacc : P1.acc = P2.acc) (hd : 𝒮[P1.dist] = 𝒮[P2.dist])
    (covered : List D → D → Prop) (t : List D) :
    R97.Ycov P1 covered t = R97.Ycov P2 covered t := by
  unfold R97.Ycov
  rw [hacc]
  congr 1; funext b
  cases b
  · rfl
  · simp only [ite_true]; exact R97.ev_congr_S hd _

theorem maxFormHyp_congr_dist {G D : Type} {P1 P2 : R97.Prm G D}
    (hacc : P1.acc = P2.acc) (hdist : 𝒮[P1.dist] = 𝒮[P2.dist])
    {covered : List D → D → Prop} {L M : ℕ} {cc B : ℝ≥0∞}
    (h : R97.MaxFormHyp P2 covered L M cc B) : R97.MaxFormHyp P1 covered L M cc B := by
  unfold R97.MaxFormHyp at h ⊢
  rw [R97.ev_congr_S (evalSPMF_sampleList_congr hdist (L + M))]
  have hpt : ∀ t, max cc (R97.Ycov P1 covered t) = max cc (R97.Ycov P2 covered t) := fun t => by
    rw [Ycov_congr_dist hacc hdist covered t]
  simpa only [hpt] using h

theorem cov2Hyp_congr_dist {G D : Type} {P1 P2 : R97.Prm G D}
    (hdist : 𝒮[P1.dist] = 𝒮[P2.dist])
    {covered : List D → D → Prop} {L M : ℕ} {m₂ : ℝ≥0∞}
    (h : R97.Cov2Hyp P2 covered L M m₂) : R97.Cov2Hyp P1 covered L M m₂ := by
  unfold R97.Cov2Hyp at h ⊢
  rw [R97.ev_congr_S (evalSPMF_sampleList_congr hdist (L + M))]
  have hpt : ∀ t, R97.cov P1 covered t ^ 2 = R97.cov P2 covered t ^ 2 := fun t => by
    rw [cov_congr_dist hdist covered t]
  simpa only [hpt] using h

theorem aOf_Pfam_le (ω : Sec) : Ext12.aOf (Pfam ω) ≤ ENNReal.ofReal Ext12.aAcc := by
  rw [Ext16b.aOf_eq, Pfam_acc]
  rw [← probEvent_eq_eq_probOutput, probEvent_map, probEvent_uniformSample]
  have hcard256 : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
  rw [hcard256]
  have hf : (Finset.univ.filter ((fun b => b = true) ∘ accF ω)) =
      Finset.univ.filter fun a : BitVec 256 => accF ω a = true := by ext a; simp
  rw [hf, card_accF_true ω, card_accOK_eq ω]
  have hS : (Ext12.survivors (Fwots ω.wotsRaw)).card ≤ HT_INST := by
    have := Finset.card_le_univ (Ext12.survivors (Fwots ω.wotsRaw))
    rwa [Fintype.card_fin] at this
  have hnum : HMSG_MULT * ((Ext12.survivors (Fwots ω.wotsRaw)).card * Ext16b.bodyCard) ≤
      HMSG_MULT * (HT_INST * Ext16b.bodyCard) := by gcongr
  have h256 : (0 : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast ((2 ^ 256 : ℕ)), ← ENNReal.ofReal_div_of_pos h256]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold Ext12.aAcc
  rw [show ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 by norm_num]
  rw [div_le_div_iff_of_pos_right (by positivity), ← Ext16b.HMSG_aAcc_num]
  exact_mod_cast hnum

/-! ### 3. `PRTailHyp` for `sampleEnv` via i.i.d. `sampleVec` -/

private theorem probEvent_true_probComp {α : Type} (p : ProbComp α) :
    Pr[fun _ : α => True | p] = 1 := by
  rw [R97.probEvent_eq_ev_ind]
  have h1 : (fun _ : α => R97.ind True) = fun _ => (1 : ℝ≥0∞) := by
    funext _; unfold R97.ind; rw [if_pos trivial]
  rw [h1]
  exact R97.ev_const p 1

private theorem probEvent_false_probComp {α : Type} (p : ProbComp α) :
    Pr[fun _ : α => False | p] = 0 := by
  rw [R97.probEvent_eq_ev_ind]
  have h0 : (fun _ : α => R97.ind False) = fun _ => (0 : ℝ≥0∞) := by
    funext _; unfold R97.ind; rw [if_neg not_false]
  rw [h0]
  exact R97.ev_const p 0

private theorem tsum_probOutput_probComp {α : Type} (p : ProbComp α) :
    (∑' x : α, Pr[= x | p]) = 1 := by
  have h := R97.ev_const p 1
  simp only [expectedValue_def, mul_one] at h
  exact h

private theorem probEvent_mono_probComp {α : Type} (p : ProbComp α) {E1 E2 : α → Prop}
    (h : ∀ x, E1 x → E2 x) : Pr[E1 | p] ≤ Pr[E2 | p] := by
  rw [R97.probEvent_eq_ev_ind, R97.probEvent_eq_ev_ind]
  refine expectedValue_mono p fun x => ?_
  by_cases h1 : E1 x
  · unfold R97.ind; rw [if_pos h1, if_pos (h x h1)]
  · unfold R97.ind; rw [if_neg h1]; exact bot_le

theorem probEvent_sampleVec_prefix (P : BitVec 256 → Prop) [DecidablePred P] :
    ∀ (R M : ℕ) (hR : R ≤ M),
      Pr[fun v : Fin M → BitVec 256 => ∀ i : Fin R, P (v ⟨i.val, lt_of_lt_of_le i.isLt hR⟩) | sampleVec M] =
        (Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]) ^ R
  | 0, M, _ => by
    simp only [pow_zero]
    rw [show (fun _ : Fin M → BitVec 256 => ∀ i : Fin 0, P _) = fun _ => True by
      funext _; exact propext ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩]
    exact probEvent_true_probComp _
  | R + 1, 0, hR => by omega
  | R + 1, M + 1, hR => by
    have hR' : R ≤ M := Nat.le_of_succ_le_succ hR
    have hsplit : ∀ (y : BitVec 256) (tail : Fin M → BitVec 256),
        (∀ i : Fin (R + 1), P (Fin.cons (α := fun _ => BitVec 256) y tail ⟨i.val, lt_of_lt_of_le i.isLt hR⟩)) ↔
          (P y ∧ ∀ j : Fin R, P (tail ⟨j.val, lt_of_lt_of_le j.isLt hR'⟩)) := by
      intro y tail
      constructor
      · intro h
        refine ⟨by simpa using h 0, fun j => ?_⟩
        have hj := h j.succ
        have heq : (⟨j.succ.val, lt_of_lt_of_le j.succ.isLt hR⟩ : Fin (M + 1)) =
            (⟨j.val, lt_of_lt_of_le j.isLt hR'⟩ : Fin M).succ := rfl
        rw [heq, Fin.cons_succ] at hj
        exact hj
      · rintro ⟨hy, ht⟩ i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hy
        · have heq : (⟨j.succ.val, lt_of_lt_of_le j.succ.isLt hR⟩ : Fin (M + 1)) =
              (⟨j.val, lt_of_lt_of_le j.isLt hR'⟩ : Fin M).succ := rfl
          rw [heq, Fin.cons_succ]
          exact ht j
    show Pr[_ | ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        sampleVec M >>= fun tail => pure (Fin.cons (α := fun _ => BitVec 256) y tail)] = _
    rw [probEvent_bind_eq_tsum]
    have hinner : ∀ y : BitVec 256,
        Pr[fun v : Fin (M + 1) → BitVec 256 => ∀ i : Fin (R + 1), P (v ⟨i.val, lt_of_lt_of_le i.isLt hR⟩) |
          sampleVec M >>= fun tail => pure (Fin.cons (α := fun _ => BitVec 256) y tail)] =
        (if P y then (Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]) ^ R else 0) := by
      intro y
      rw [bind_pure_comp, probEvent_map]
      have heq : ((fun v : Fin (M + 1) → BitVec 256 =>
            ∀ i : Fin (R + 1), P (v ⟨i.val, lt_of_lt_of_le i.isLt hR⟩)) ∘ Fin.cons (α := fun _ => BitVec 256) y) =
          (fun tail => P y ∧ ∀ j : Fin R, P (tail ⟨j.val, lt_of_lt_of_le j.isLt hR'⟩)) :=
        funext fun tail => propext (hsplit y tail)
      rw [heq]
      by_cases hy : P y
      · rw [if_pos hy]
        simp only [hy, true_and]
        exact probEvent_sampleVec_prefix P R M hR'
      · rw [if_neg hy]
        rw [show (fun tail : Fin M → BitVec 256 => P y ∧ ∀ j : Fin R, P (tail ⟨j.val, lt_of_lt_of_le j.isLt hR'⟩)) =
            fun _ => False from funext fun _ => propext (by simp [hy])]
        exact probEvent_false_probComp _
    simp_rw [hinner]
    rw [pow_succ']
    calc ∑' y : BitVec 256, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
            (if P y then Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ^ R else 0)
        = ∑' y : BitVec 256,
            (if P y then Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] else 0) *
              Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ^ R := by
            refine tsum_congr fun y => by split_ifs <;> ring
      _ = (∑' y : BitVec 256, if P y then Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] else 0) *
            Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ^ R := ENNReal.tsum_mul_right
      _ = Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
            Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ^ R := by
            rw [probEvent_eq_tsum_indicator]
            congr 1
            refine tsum_congr fun y => by
              simp only [Set.indicator, Set.mem_ofPred_eq]

theorem prob_wotsLeaf_fail (l : Fin 4) :
    Pr[fun v : Fin M_WOTS → BitVec 256 =>
        (firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) v)).isNone = true |
        sampleVec M_WOTS] ≤ ENNReal.ofReal (((2 : ℝ) ^ htPrBits l.val)⁻¹) := by
  classical
  have hRM : htRadix l.val ≤ M_WOTS := by
    rw [← htSearchCap_eq_htRadix l]; exact htSearchCap_le M_WOTS l.val
  have hle : Pr[fun v : Fin M_WOTS → BitVec 256 =>
        (firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) v)).isNone = true |
        sampleVec M_WOTS] ≤
      Pr[fun v : Fin M_WOTS → BitVec 256 =>
        ∀ i : Fin (htRadix l.val), decodeHWots0 l.val (v ⟨i.val, lt_of_lt_of_le i.isLt hRM⟩) = none |
        sampleVec M_WOTS] := by
    refine probEvent_mono_probComp (sampleVec M_WOTS) fun v hv i => ?_
    have hnone : firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
        (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) v) = none :=
      Option.isNone_iff_eq_none.mp hv
    have hspec := (firstSome_none_spec (decodeHWots0 l.val) (htSearchCap M_WOTS l.val) _ hnone).1
    have hi : i.val < htSearchCap M_WOTS l.val := by rw [htSearchCap_eq_htRadix l]; exact i.isLt
    exact hspec i.val hi
  refine hle.trans ?_
  rw [probEvent_sampleVec_prefix (fun a => decodeHWots0 l.val a = none) (htRadix l.val) M_WOTS hRM]
  have hcard256 : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
  rw [probEvent_uniformSample, hcard256,
    show (Finset.univ.filter fun a : BitVec 256 => decodeHWots0 l.val a = none).card =
      Ext16b.rejCount l.val from Ext16b.card_decodeHWots0_none l.val]
  have h256 : (0 : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast ((2 ^ 256 : ℕ)), ← ENNReal.ofReal_div_of_pos h256,
    ← ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg _) h256.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 by norm_num]
  exact Ext16b.rej_ratio_pow_le l.val l.isLt

theorem probEvent_sampleFn_forall {ι α : Type} [DecidableEq ι]
    (dflt : α) (dist : ProbComp α) (P : ι → α → Prop) [∀ i, DecidablePred (P i)] :
    ∀ (xs : List ι), xs.Nodup →
      ∀ (T : Finset ι), (∀ w ∈ T, w ∈ xs) →
        Pr[fun f : ι → α => ∀ w ∈ T, P w (f w) | sampleFn xs dflt dist] =
          ∏ w ∈ T, Pr[P w | dist]
  | [], _, T, hT => by
    have hTe : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by simpa using hT w hw
    subst hTe
    simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
    exact probEvent_true_probComp _
  | x :: xs, hnd, T, hT => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not, hnd_xs⟩ := hnd
    have hstep : sampleFn (x :: xs) dflt dist =
        (dist >>= fun v => sampleFn xs dflt dist >>= fun f => pure (Function.update f x v)) := rfl
    rw [hstep, probEvent_bind_eq_tsum]
    by_cases hxT : x ∈ T
    · set T' := T.erase x
      have hT' : ∀ w ∈ T', w ∈ xs := by
        intro w hw
        have hne : w ≠ x := (Finset.mem_erase.mp hw).1
        rcases List.mem_cons.mp (hT w (Finset.mem_erase.mp hw).2) with rfl | hm
        · exact absurd rfl hne
        · exact hm
      have hinner : ∀ v : α,
          Pr[fun f : ι → α => ∀ w ∈ T, P w (f w) |
            sampleFn xs dflt dist >>= fun f => pure (Function.update f x v)] =
          if P x v then ∏ w ∈ T', Pr[P w | dist] else 0 := by
        intro v
        rw [bind_pure_comp, probEvent_map]
        have hiff : ∀ f : ι → α,
            (∀ w ∈ T, P w (Function.update f x v w)) ↔ (P x v ∧ ∀ w ∈ T', P w (f w)) := by
          intro f
          constructor
          · intro h
            refine ⟨by simpa using h x hxT, fun w hw => ?_⟩
            have hne : w ≠ x := (Finset.mem_erase.mp hw).1
            simpa [Function.update_of_ne hne] using h w (Finset.mem_erase.mp hw).2
          · rintro ⟨hx, ht⟩ w hw
            by_cases hwx : w = x
            · subst hwx; simpa using hx
            · simpa [Function.update_of_ne hwx] using ht w (Finset.mem_erase.mpr ⟨hwx, hw⟩)
        rw [show ((fun f : ι → α => ∀ w ∈ T, P w (f w)) ∘ fun f => Function.update f x v) =
            (fun f => P x v ∧ ∀ w ∈ T', P w (f w)) from funext fun f => propext (hiff f)]
        by_cases hv : P x v
        · rw [if_pos hv]
          simp only [hv, true_and]
          exact probEvent_sampleFn_forall dflt dist P xs hnd_xs T' hT'
        · rw [if_neg hv]
          have hfeq : (fun f : ι → α => P x v ∧ ∀ w ∈ T', P w (f w)) = fun _ => False :=
            funext fun _ => propext (by simp [hv])
          rw [hfeq]
          exact probEvent_false_probComp _
      simp_rw [hinner]
      rw [← Finset.mul_prod_erase T (fun w => Pr[P w | dist]) hxT]
      calc ∑' v : α, Pr[= v | dist] * (if P x v then ∏ w ∈ T', Pr[P w | dist] else 0)
          = ∑' v : α, (if P x v then Pr[= v | dist] else 0) * ∏ w ∈ T', Pr[P w | dist] :=
              tsum_congr fun v => by split_ifs <;> ring
        _ = (∑' v : α, if P x v then Pr[= v | dist] else 0) * ∏ w ∈ T', Pr[P w | dist] :=
              ENNReal.tsum_mul_right
        _ = Pr[P x | dist] * ∏ w ∈ T', Pr[P w | dist] := by
              rw [probEvent_eq_tsum_indicator]
              congr 1
              refine tsum_congr fun v => by
                simp only [Set.indicator, Set.mem_ofPred_eq]
    · have hT' : ∀ w ∈ T, w ∈ xs := by
        intro w hw
        have hne : w ≠ x := fun h => hxT (h ▸ hw)
        rcases List.mem_cons.mp (hT w hw) with rfl | hm
        · exact absurd rfl hne
        · exact hm
      have hinner : ∀ v : α,
          Pr[fun f : ι → α => ∀ w ∈ T, P w (f w) |
            sampleFn xs dflt dist >>= fun f => pure (Function.update f x v)] =
          ∏ w ∈ T, Pr[P w | dist] := by
        intro v
        rw [bind_pure_comp, probEvent_map]
        have hiff : ∀ f : ι → α,
            (∀ w ∈ T, P w (Function.update f x v w)) ↔ (∀ w ∈ T, P w (f w)) := by
          intro f
          refine forall₂_congr fun w hw => ?_
          have hne : w ≠ x := fun h => hxT (h ▸ hw)
          simp [Function.update_of_ne hne]
        rw [show ((fun f : ι → α => ∀ w ∈ T, P w (f w)) ∘ fun f => Function.update f x v) =
            (fun f => ∀ w ∈ T, P w (f w)) from funext fun f => propext (hiff f)]
        exact probEvent_sampleFn_forall dflt dist P xs hnd_xs T hT'
      simp_rw [hinner]
      rw [ENNReal.tsum_mul_right, tsum_probOutput_probComp dist, one_mul]

theorem prTailHyp_sampleEnv (Q : ℕ) (adv : Adversary bgs4Sizes) :
    Ext12.PRTailHyp (sampleEnv (allDomain signPlain Q adv) adv) (fun E : ProjH.Env => Fwots E.e.wotsRaw) := by
  classical
  set D := allDomain signPlain Q adv with hD
  intro l k
  have hlaw : Pr[fun E : ProjH.Env => k ≤ Ext12.failCount (Fwots E.e.wotsRaw) l | sampleEnv D adv] =
      Pr[fun wotsRaw => k ≤ Ext12.failCount (Fwots wotsRaw) l |
        sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)] := by
    have hcomp : Pr[fun E : ProjH.Env => k ≤ Ext12.failCount (Fwots E.e.wotsRaw) l | sampleEnv D adv] =
        Pr[fun wotsRaw => k ≤ Ext12.failCount (Fwots wotsRaw) l |
          (fun E : ProjH.Env => E.e.wotsRaw) <$> sampleEnv D adv] :=
      (probEvent_map (mx := sampleEnv D adv) (f := fun E : ProjH.Env => E.e.wotsRaw)
        (q := fun wotsRaw => k ≤ Ext12.failCount (Fwots wotsRaw) l)).symm
    rw [hcomp, R97.probEvent_eq_ev_ind, R97.probEvent_eq_ev_ind]
    exact R97.ev_congr_S (sampleEnv_wotsRaw_law D adv) _
  rw [hlaw]
  set μ := sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)
  have hcov : ∀ wotsRaw, k ≤ Ext12.failCount (Fwots wotsRaw) l →
      ∃ S ∈ (Finset.range (Ext12.prLeaves l)).powersetCard k, ∀ x ∈ S, Fwots wotsRaw l x = true := by
    intro wotsRaw hk
    unfold Ext12.failCount at hk
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hk
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩,
      fun x hx => (Finset.mem_filter.mp (hSsub hx)).2⟩
  have hunion : Pr[fun wotsRaw => k ≤ Ext12.failCount (Fwots wotsRaw) l | μ] ≤
      ∑ S ∈ (Finset.range (Ext12.prLeaves l)).powersetCard k,
        Pr[fun wotsRaw => ∀ x ∈ S, Fwots wotsRaw l x = true | μ] := by
    rw [R97.probEvent_eq_ev_ind]
    simp only [R97.probEvent_eq_ev_ind]
    rw [← expectedValue_finsetSum]
    refine expectedValue_mono μ fun wotsRaw => ?_
    by_cases hk : k ≤ Ext12.failCount (Fwots wotsRaw) l
    · obtain ⟨S, hSm, hS⟩ := hcov wotsRaw hk
      calc R97.ind (k ≤ Ext12.failCount (Fwots wotsRaw) l) ≤ 1 := by
              unfold R97.ind; split_ifs <;> simp
        _ = R97.ind (∀ x ∈ S, Fwots wotsRaw l x = true) := by
              unfold R97.ind; rw [if_pos hS]
        _ ≤ ∑ S' ∈ (Finset.range (Ext12.prLeaves l)).powersetCard k,
              R97.ind (∀ x ∈ S', Fwots wotsRaw l x = true) :=
            Finset.single_le_sum (f := fun S' => R97.ind (∀ x ∈ S', Fwots wotsRaw l x = true))
              (fun _ _ => bot_le) hSm
    · unfold R97.ind; rw [if_neg hk]; exact bot_le
  refine hunion.trans ?_
  have hSterm : ∀ S ∈ (Finset.range (Ext12.prLeaves l)).powersetCard k,
      Pr[fun wotsRaw => ∀ x ∈ S, Fwots wotsRaw l x = true | μ] ≤
        (ENNReal.ofReal (((2 : ℝ) ^ htPrBits l.val)⁻¹)) ^ k := by
    intro S hSm
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSm
    let T : Finset WotsLeaf := S.attach.image fun x =>
      wLeafOf l (Finset.mem_range.mp (hSsub x.2))
    have hTcard : T.card = k := by
      rw [Finset.card_image_of_injective]
      · simpa using hScard
      · intro a b hab
        exact Subtype.ext (wLeafOf_inj l _ _ hab)
    let Pfail : WotsLeaf → (Fin M_WOTS → BitVec 256) → Prop := fun _ v =>
      (firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
        (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) v)).isNone = true
    have hev : (fun wotsRaw => ∀ x ∈ S, Fwots wotsRaw l x = true) =
        (fun wotsRaw => ∀ w ∈ T, Pfail w (wotsRaw w)) := by
      funext wotsRaw; apply propext
      constructor
      · intro h w hw
        obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hw
        have hxlt : x < Ext12.prLeaves l := Finset.mem_range.mp (hSsub hx)
        have hfx := h x hx
        unfold Fwots at hfx
        rwa [dif_pos hxlt] at hfx
      · intro h x hx
        have hxlt : x < Ext12.prLeaves l := Finset.mem_range.mp (hSsub hx)
        have hwT : wLeafOf l hxlt ∈ T := Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
        unfold Fwots; rw [dif_pos hxlt]
        exact h _ hwT
    rw [hev]
    have hnd : (listWots D).Nodup := listWots_nodup D
    have hmem : ∀ w ∈ T, w ∈ listWots D := fun w _ => mem_listWots_allDomain signPlain Q adv w
    rw [probEvent_sampleFn_forall (fun _ => 0) (sampleVec M_WOTS) Pfail (listWots D) hnd T hmem]
    calc ∏ w ∈ T, Pr[Pfail w | sampleVec M_WOTS]
        ≤ ∏ _w ∈ T, ENNReal.ofReal (((2 : ℝ) ^ htPrBits l.val)⁻¹) := Finset.prod_le_prod' fun _ _ => prob_wotsLeaf_fail l
      _ = (ENNReal.ofReal (((2 : ℝ) ^ htPrBits l.val)⁻¹)) ^ T.card := by rw [Finset.prod_const]
      _ = (ENNReal.ofReal (((2 : ℝ) ^ htPrBits l.val)⁻¹)) ^ k := by rw [hTcard]
  refine (Finset.sum_le_sum hSterm).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity)]

/-! ### 4. Bad-key bound (`r97Cost ≤ 2`) and Good-key bound (`r97Cost ≤ β`) -/

theorem runO_snd_le {G Msg D : Type} [DecidableEq G] [DecidableEq Msg] (P : R97.Prm G D) :
    ∀ (adv : R97.Adv G Msg D) (rem srem : ℕ) (s : R97.St G Msg D)
      (p : R97.St G Msg D × ℕ), p ∈ support (R97.Refined.runO P adv rem srem s) → p.2 ≤ rem := by
  intro adv
  induction adv with
  | done =>
    intro rem srem s p hp
    simp only [R97.Refined.runO, support_pure, Set.mem_singleton_iff] at hp
    rw [hp]; exact Nat.zero_le _
  | hq r m k ih =>
    intro rem srem s p hp
    cases rem with
    | zero =>
      simp only [R97.Refined.runO, support_pure, Set.mem_singleton_iff] at hp
      rw [hp]
    | succ rem =>
      simp only [R97.Refined.runO, mem_support_bind_iff] at hp
      obtain ⟨q, _, hq⟩ := hp
      exact Nat.le_succ_of_le (ih q.1 rem srem q.2 p hq)
  | sign m k ih =>
    intro rem srem s p hp
    cases rem with
    | zero =>
      simp only [R97.Refined.runO, support_pure, Set.mem_singleton_iff] at hp
      rw [hp]
    | succ rem =>
      cases srem with
      | zero =>
        simp only [R97.Refined.runO, support_pure, Set.mem_singleton_iff] at hp
        rw [hp]; exact Nat.zero_le _
      | succ srem =>
        simp only [R97.Refined.runO, mem_support_bind_iff] at hp
        obtain ⟨q, _, hq⟩ := hp
        exact Nat.le_succ_of_le (ih q.1 rem srem q.2 p hq)
  | other k ih =>
    intro rem srem s p hp
    cases rem with
    | zero =>
      simp only [R97.Refined.runO, support_pure, Set.mem_singleton_iff] at hp
      rw [hp]
    | succ rem =>
      simp only [R97.Refined.runO, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨s', _, q, hq, rfl⟩ := hp
      exact Nat.succ_le_succ (ih rem srem s' q hq)

theorem c2899_eq_ofReal : c2899 = ENNReal.ofReal Ext12.c2899 := by
  change (((2 ^ 57 + 33 : ℕ) : ℝ≥0∞) / ((33 * 2 ^ 179 : ℕ) : ℝ≥0∞)) = ENNReal.ofReal Ext12.c2899
  unfold Ext12.c2899
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1 <;> norm_num

theorem c2899_mul_le_one {Q : ℕ} (hQ : Q ≤ 2 ^ 127) : c2899 * (Q : ℝ≥0∞) ≤ 1 := by
  rw [c2899_eq_ofReal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by unfold Ext12.c2899; positivity),
    ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hQr : (Q : ℝ) ≤ (2 : ℝ) ^ 127 := by exact_mod_cast hQ
  have h1 : Ext12.c2899 * (Q : ℝ) ≤ Ext12.c2899 * (2 : ℝ) ^ 127 :=
    mul_le_mul_of_nonneg_left hQr (by unfold Ext12.c2899; positivity)
  refine h1.trans ?_
  unfold Ext12.c2899
  norm_num

theorem r97Cost_le_two {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
    (P : R97.Prm G D) (covered : List D → D → Prop)
    (adv : R97.Adv G Msg D) {Q L : ℕ} (hQ : Q ≤ 2 ^ 127) :
    R97.Refined.r97Cost P covered c2899 adv Q L ≤ 2 := by
  unfold R97.Refined.r97Cost
  have h1 : Pr[R97.Refined.detBadH covered | R97.detGame P adv Q L] ≤ 1 := probEvent_le_one
  have h2 : expectedValue (R97.Refined.detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞)) ≤ (Q : ℝ≥0∞) := by
    have hsupp : ∀ p ∈ support (R97.Refined.detGameO P adv Q L), (p.2 : ℝ≥0∞) ≤ (Q : ℝ≥0∞) := by
      intro p hp
      unfold R97.Refined.detGameO at hp
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact_mod_cast runO_snd_le P adv Q L (R97.initSt [] []) q hq
    calc expectedValue (R97.Refined.detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞))
        ≤ expectedValue (R97.Refined.detGameO P adv Q L) (fun _ => (Q : ℝ≥0∞)) :=
          expectedValue_mono_of_support hsupp
      _ = (Q : ℝ≥0∞) := R97.ev_const _ _
  have h3 : c2899 * expectedValue (R97.Refined.detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞)) ≤ 1 :=
    (mul_le_mul' le_rfl h2).trans (c2899_mul_le_one hQ)
  calc Pr[R97.Refined.detBadH covered | R97.detGame P adv Q L] +
        c2899 * expectedValue (R97.Refined.detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞))
      ≤ 1 + 1 := add_le_add h1 h3
    _ = 2 := by norm_num

noncomputable def beta2899 (Q : ℕ) : ℝ≥0∞ :=
  (Q : ℝ≥0∞) * ENNReal.ofReal Ext12.B_cap_pr + ENNReal.ofReal (Real.exp (-255)) +
    (Ext12.θ2899 * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 93)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 93)⁻¹) ^ 2) +
      Ext12.θ2899⁻¹ * ENNReal.ofReal Ext12.M2_cap_pr)

theorem r97Cost_Pfam_le_beta (E : ProjH.Env) (adv : Adversary bgs4Sizes) {Q : ℕ} (hQ : Q ≤ 2 ^ 127)
    (hgood : Ext12.M_PR ≤ (Ext12.survivors (Fwots E.e.wotsRaw)).card) :
    R97.Refined.r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899 ≤ beta2899 Q := by
  have hS : (Ext12.survivors (Fwots E.e.wotsRaw)).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by unfold Ext12.M_PR; norm_num) hgood)
  set P' : R97.Prm G97 GoodDigest := { Pfam E.e with dist := Ext16b.prDigest (Ext12.survivors (Fwots E.e.wotsRaw)) }
  have hU : Ext12.UnifDigest P'.dist Ext12.M_PR :=
    (Ext16b.unifDigest_prDigest (Ext12.survivors (Fwots E.e.wotsRaw))).mono hgood
  have hacc : Ext12.aOf P' ≤ ENNReal.ofReal Ext12.aAcc := by
    have hacc_eq : P'.acc = (Pfam E.e).acc := rfl
    rw [Ext16b.aOf_eq, hacc_eq, ← Ext16b.aOf_eq]; exact aOf_Pfam_le E.e
  have hcovEq : covGT = Occ2899.bgsDigestCovered := BgsCoveredBridge2899.circuit_eq_occ
  have hMF' : R97.MaxFormHyp P' Occ2899.bgsDigestCovered (2 ^ 40) (2 ^ 34 + 2 ^ 22)
      (ENNReal.ofReal Ext12.c2899) (ENNReal.ofReal Ext12.B_cap_pr) :=
    Ext12.maxFormHyp_2899_hB2 P' hU hacc hB2_2899
  have hC2' : R97.Cov2Hyp P' Occ2899.bgsDigestCovered (2 ^ 40) (2 ^ 34 + 2 ^ 22)
      (ENNReal.ofReal Ext12.M2_cap_pr) :=
    Ext12.cov2Hyp_2899_hB2 P' hU hB2_2899
  have hdist : 𝒮[(Pfam E.e).dist] = 𝒮[P'.dist] := evalSPMF_distF_eq_prDigest E.e hS
  have hMF : R97.MaxFormHyp (Pfam E.e) covGT L2899 (2 ^ 34 + 2 ^ 22) c2899
      (ENNReal.ofReal Ext12.B_cap_pr) := by
    rw [hcovEq, c2899_eq_ofReal, L2899_eq]
    exact maxFormHyp_congr_dist (P1 := Pfam E.e) (P2 := P') rfl hdist hMF'
  have hC2 : R97.Cov2Hyp (Pfam E.e) covGT L2899 (2 ^ 34 + 2 ^ 22)
      (ENNReal.ofReal Ext12.M2_cap_pr) := by
    rw [hcovEq, L2899_eq]
    exact cov2Hyp_congr_dist (P1 := Pfam E.e) (P2 := P') hdist hC2'
  have hline : ∀ r i, (Pfam E.e).line r i = r + (i : ZMod (2 ^ 94)) := fun _ _ => rfl
  have hr0 : ∀ r, Pr[= r | (Pfam E.e).r0Dist] = ((2 : ℝ≥0∞) ^ 94)⁻¹ := by
    intro r
    rw [Pfam_r0Dist, P2899_r0Dist, probOutput_uniformSample]
    simp [G97]; norm_num
  obtain ⟨hFM, hqt, hQq⟩ := R97.detFMHyp_2899 (Pfam E.e) hline hr0 (Aof E adv Q) Q L2899 hQ
  have hcost := R97.Refined.r97Cost_le (Pfam E.e) covGT covGT_mono (Aof E adv Q) Q L2899
    hMF hFM hqt hQq hC2 Ext12.θ2899 Ext12.θ2899_ne_zero Ext12.θ2899_ne_top
  refine hcost.trans ?_
  have hqle : (2 - (Pfam E.e).accProb) / 2 ^ 94 ≤ ((2 : ℝ≥0∞) ^ 93)⁻¹ := by
    have hsub : 2 - (Pfam E.e).accProb ≤ (2 : ℝ≥0∞) := tsub_le_self
    calc (2 - (Pfam E.e).accProb) / 2 ^ 94
        ≤ 2 / 2 ^ 94 := ENNReal.div_le_div_right hsub _
      _ = ((2 : ℝ≥0∞) ^ 93)⁻¹ := by
          rw [show (2 : ℝ≥0∞) ^ 94 = 2 * 2 ^ 93 by rw [← pow_succ'],
            ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            mul_comm ((2 : ℝ≥0∞)⁻¹), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  unfold beta2899
  gcongr

/-! ### 5. Final `IdealSecure` and `Certificate` modulo `BlindProjOCount signPlain` -/

theorem ideal_secure_2899_of_O (hO : BlindProjOCount signPlain) :
    IdealSecure (sizes := bgs4Sizes) idealProgram := by
  intro adv Q hQ1
  by_cases hQ : Q ≤ 2 ^ 127
  · set D := allDomain signPlain Q adv
    have h1 := real_le_trimmed adv Q
    have h2 := CapReduce.trimmed_ideal_le_plain adv Q
    have h3 := trimmed_le_detached signIface_plain adv Q
    have h4 := detached_le_family_explicit signComplete_plain hO adv Q hQ1 hQ
    have htail : Pr[fun E : ProjH.Env => ¬ (Ext12.M_PR ≤ (Ext12.survivors (Fwots E.e.wotsRaw)).card) |
        sampleEnv D adv] ≤ ENNReal.ofReal Ext12.epsPR := by
      have heq : (fun E : ProjH.Env => ¬ (Ext12.M_PR ≤ (Ext12.survivors (Fwots E.e.wotsRaw)).card)) =
          (fun E : ProjH.Env => (Ext12.survivors (Fwots E.e.wotsRaw)).card < Ext12.M_PR) := by
        funext E; exact propext not_le
      rw [heq]
      exact Ext12.pr_tail (sampleEnv D adv) (fun E : ProjH.Env => Fwots E.e.wotsRaw) (prTailHyp_sampleEnv Q adv)
    have havg : expectedValue (sampleEnv D adv)
          (fun E : ProjH.Env => R97.Refined.r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899) ≤
        beta2899 Q + (2 : ℝ≥0∞) * ENNReal.ofReal Ext12.epsPR := by
      have hpt : ∀ E : ProjH.Env,
          R97.Refined.r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899 ≤
            beta2899 Q + (2 : ℝ≥0∞) * R97.ind (¬ (Ext12.M_PR ≤ (Ext12.survivors (Fwots E.e.wotsRaw)).card)) := by
        intro E
        by_cases hg : Ext12.M_PR ≤ (Ext12.survivors (Fwots E.e.wotsRaw)).card
        · exact (r97Cost_Pfam_le_beta E adv hQ hg).trans le_self_add
        · unfold R97.ind
          rw [if_pos hg, mul_one]
          exact (r97Cost_le_two (Pfam E.e) covGT (Aof E adv Q) hQ).trans le_add_self
      calc expectedValue (sampleEnv D adv)
            (fun E : ProjH.Env => R97.Refined.r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899)
          ≤ expectedValue (sampleEnv D adv)
              (fun E : ProjH.Env => beta2899 Q + (2 : ℝ≥0∞) * R97.ind (¬ (Ext12.M_PR ≤ (Ext12.survivors (Fwots E.e.wotsRaw)).card))) :=
            expectedValue_mono (sampleEnv D adv) hpt
        _ = beta2899 Q + (2 : ℝ≥0∞) * Pr[fun E : ProjH.Env => ¬ (Ext12.M_PR ≤ (Ext12.survivors (Fwots E.e.wotsRaw)).card) |
              sampleEnv D adv] := by
            rw [expectedValue_add, R97.ev_const, expectedValue_const_mul', R97.probEvent_eq_ev_ind]
        _ ≤ beta2899 Q + (2 : ℝ≥0∞) * ENNReal.ofReal Ext12.epsPR := by gcongr
    have hQq : (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 93)⁻¹ ≤ 2 ^ 34 := by
      calc (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 93)⁻¹
          ≤ (2 : ℝ≥0∞) ^ 127 * ((2 : ℝ≥0∞) ^ 93)⁻¹ := by
            gcongr; exact_mod_cast hQ
        _ = 2 ^ 34 := by
            rw [show (2 : ℝ≥0∞) ^ 127 = 2 ^ 34 * 2 ^ 93 by rw [← pow_add],
              mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
    have hε : (2 : ℝ≥0∞) * ENNReal.ofReal Ext12.epsPR + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) ≤
        ENNReal.ofReal (2 * Ext12.epsPR + (1 / 2 : ℝ) ^ 145) := by
      rw [ENNReal.ofReal_add (by unfold Ext12.epsPR; positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have hO5 := Ext12.O5_2899_cap Q hQ1 le_rfl hQq hε
    have hchain : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
        beta2899 Q + ((2 : ℝ≥0∞) * ENNReal.ofReal Ext12.epsPR + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145)) := by
      calc Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv]
          ≤ Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] := h1
        _ ≤ Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] +
              ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := h2
        _ ≤ Pr[= true | sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
              (simulateQ shared (detachedGame signPlain ω Q adv)).run' ∅] +
              ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := add_le_add h3 le_rfl
        _ ≤ expectedValue (sampleEnv D adv)
              (fun E : ProjH.Env => R97.Refined.r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899) +
              ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := add_le_add h4 le_rfl
        _ ≤ (beta2899 Q + (2 : ℝ≥0∞) * ENNReal.ofReal Ext12.epsPR) + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) :=
            add_le_add havg le_rfl
        _ = beta2899 Q + ((2 : ℝ≥0∞) * ENNReal.ofReal Ext12.epsPR + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145)) := add_assoc _ _ _
    exact hchain.trans (by simpa [SECURITY_BITS, beta2899] using hO5)
  · have hge : (2 ^ 127 : ℕ) ≤ Q := Nat.le_of_not_le hQ
    have hge' : (2 : ℝ≥0∞) ^ 127 ≤ (Q : ℝ≥0∞) := by exact_mod_cast hge
    have h1 : (1 : ℝ≥0∞) ≤ (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := by
      rw [show SECURITY_BITS = 127 from rfl, ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)),
        one_mul]
      exact hge'
    exact probEvent_le_one.trans h1

end ShrincsGolfCandidate.Bgs4.Ext2899.FinalAssembly
