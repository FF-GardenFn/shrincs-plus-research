-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecDetachedC
import ShrincsGolfCandidate.M167_2832.SiteMass

/-!
# `M167_2832` Lazy-Secret Non-`H_msg` Per-Query Cost Bound (`SecProjO2Site.lean`)

Zero dependency on `Bgs4.Scheme`. Provides:
1. `sampleFnOnto` laws (`sampleFnOnto_append`, `sampleFnOnto_perm`, `sampleFnOnto_split_filter`,
   `sampleFnOnto_eval_one`, `sampleFnOnto_eval_two`).
2. `M167_2832` point-mass constants (`mS`, `m1`, `mC`, `mA`, `mW`) and `siteRedBound`, all bounded
   against `cMax = (2^59 + HI_A) / (HI_A · 2^179)`.
3. `sampleRem` and `queryBadOSafe` (guarded by `¬ BadHalfCasc sd` on the non-`tag4` branch),
   with the static one-query cost bound **`queryBadOSafe_prob_le ≤ cMax`**.
-/

namespace ShrincsGolfCandidate.M167_2832.SecProjO2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes tableDraw extend idealProgram)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.MaxFormClosure (cNumM167 cDenM167 cMaxR cMax)
open ShrincsGolfCandidate.M167_2832.SiteMass
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM
set_option linter.constructorNameAsVariable false

attribute [local irreducible] M_WOTS sampleVec firstSome

/-! ### 1. `sampleFnOnto`: sampling independent draws onto a base function -/

def sampleFnOnto {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β) (m : ProbComp β) :
    ProbComp (α → β) :=
  match L with
  | [] => pure f0
  | a :: rest => do
      let v ← m
      let f ← sampleFnOnto rest f0 m
      return Function.update f a v

@[simp] theorem sampleFnOnto_nil {α β : Type} [DecidableEq α] (f0 : α → β) (m : ProbComp β) :
    sampleFnOnto [] f0 m = pure f0 := rfl

@[simp] theorem probFailure_sampleFnOnto {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β)
    (m : ProbComp β) (_hm : Pr[⊥ | m] = 0) :
    Pr[⊥ | sampleFnOnto L f0 m] = 0 := by
  simp

theorem sampleFnOnto_const_eq_sampleFn {α β : Type} [DecidableEq α] (L : List α) (dflt : β)
    (m : ProbComp β) :
    sampleFnOnto L (fun _ => dflt) m = sampleFn L dflt m := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp only [sampleFnOnto, sampleFn, ih]

theorem sampleFnOnto_apply_not_mem {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β)
    (m : ProbComp β) {a : α} (ha : a ∉ L) {f : α → β} (hf : f ∈ support (sampleFnOnto L f0 m)) :
    f a = f0 a := by
  induction L generalizing f with
  | nil =>
    simp only [sampleFnOnto, support_pure, Set.mem_singleton_iff] at hf
    rw [hf]
  | cons x rest ih =>
    have hne : a ≠ x := fun h => ha (h ▸ List.mem_cons_self)
    have hnot : a ∉ rest := fun h => ha (List.mem_cons_of_mem x h)
    simp only [sampleFnOnto, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hf
    rcases hf with ⟨v, _, f', hf', rfl⟩
    rw [Function.update_of_ne hne]
    exact ih hnot hf'

theorem sampleFnOnto_append {α β : Type} [DecidableEq α] (L1 L2 : List α) (f0 : α → β)
    (m : ProbComp β) :
    𝒮[sampleFnOnto (L1 ++ L2) f0 m] =
      𝒮[sampleFnOnto L2 f0 m >>= fun f1 => sampleFnOnto L1 f1 m] := by
  induction L1 with
  | nil => simp [sampleFnOnto]
  | cons a rest ih =>
    simp only [List.cons_append, sampleFnOnto]
    trans 𝒮[m >>= fun v => sampleFnOnto L2 f0 m >>= fun f1 => sampleFnOnto rest f1 m >>= fun f =>
        pure (Function.update f a v)]
    · apply evalSPMF_bind_congr' _; intro v
      simpa only [bind_assoc, pure_bind] using
        evalSPMF_bind_left ih (fun f => pure (Function.update f a v))
    · rw [evalSPMF_bind_bind_swap]

theorem sampleFnOnto_perm {α β : Type} [DecidableEq α] {L1 L2 : List α} (hp : L1.Perm L2)
    (hnd : L1.Nodup) (f0 : α → β) (m : ProbComp β) :
    𝒮[sampleFnOnto L1 f0 m] = 𝒮[sampleFnOnto L2 f0 m] := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    rw [List.nodup_cons] at hnd
    simp only [sampleFnOnto]
    apply evalSPMF_bind_congr' _; intro v
    exact evalSPMF_bind_left (ih hnd.2) (fun f => pure (Function.update f x v))
  | swap x y rest =>
    rw [List.nodup_cons, List.nodup_cons] at hnd
    have hxy : y ≠ x := fun h => hnd.1 (h ▸ List.mem_cons_self)
    simp only [sampleFnOnto, bind_assoc, pure_bind]
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr' _; intro vx
    apply evalSPMF_bind_congr' _; intro vy
    apply evalSPMF_bind_congr' _; intro f
    rw [Function.update_comm hxy]
  | trans hp1 _ ih1 ih2 =>
    exact (ih1 hnd).trans (ih2 (hp1.nodup_iff.mp hnd))

theorem list_filter_split_perm {α : Type} (L : List α) (P Q : α → Bool)
    (hPQ : ∀ x, P x = true → Q x = true) :
    (L.filter (fun x => !P x)).Perm
      (L.filter (fun x => !Q x) ++ L.filter (fun x => Q x && !P x)) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    cases hP : P a <;> cases hQ : Q a
    · simp only [List.filter_cons, hP, hQ, Bool.not_false, Bool.false_and, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
      exact ih.cons a
    · simp only [List.filter_cons, hP, hQ, Bool.not_false, Bool.not_true, Bool.true_and,
        ↓reduceIte, Bool.false_eq_true]
      exact (ih.cons a).trans List.perm_middle.symm
    · exact absurd (hPQ a hP) (by simp [hQ])
    · simp only [List.filter_cons, hP, hQ, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
      exact ih

theorem sampleFnOnto_split_filter {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (P Q : α → Bool) (hPQ : ∀ x, P x = true → Q x = true) (f0 : α → β) (m : ProbComp β) :
    𝒮[sampleFnOnto (L.filter (fun x => !P x)) f0 m] =
      𝒮[sampleFnOnto (L.filter (fun x => Q x && !P x)) f0 m >>= fun f1 =>
        sampleFnOnto (L.filter (fun x => !Q x)) f1 m] := by
  rw [sampleFnOnto_perm (list_filter_split_perm L P Q hPQ) (hnd.filter _), sampleFnOnto_append]

theorem sampleFnOnto_eval_one {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f0 : α → β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) {a : α} (ha : a ∈ L) :
    𝒮[sampleFnOnto L f0 m >>= fun f => pure (f a)] = 𝒮[m] := by
  have hp : L.Perm (a :: L.erase a) := List.perm_cons_erase ha
  rw [evalSPMF_bind_left (sampleFnOnto_perm hp hnd f0 m) (fun f => pure (f a))]
  simp only [sampleFnOnto, bind_assoc, pure_bind, Function.update_self]
  trans 𝒮[m >>= fun v => pure v]
  · apply evalSPMF_bind_congr' _; intro v
    exact evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ hm) _
  · simp

theorem sampleFnOnto_eval_two {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f0 : α → β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) {a b : α} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) :
    𝒮[sampleFnOnto L f0 m >>= fun f => pure (f a, f b)] =
      𝒮[m >>= fun va => m >>= fun vb => pure (va, vb)] := by
  have hb' : b ∈ L.erase a := (List.mem_erase_of_ne hab.symm).mpr hb
  have hp : L.Perm (a :: b :: (L.erase a).erase b) :=
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
  rw [evalSPMF_bind_left (sampleFnOnto_perm hp hnd f0 m) (fun f => pure (f a, f b))]
  simp only [sampleFnOnto, bind_assoc, pure_bind, Function.update_self, Function.update_of_ne hab.symm]
  apply evalSPMF_bind_congr' _; intro va
  apply evalSPMF_bind_congr' _; intro vb
  exact evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ hm) _

/-! ### 2. `M167_2832` point-mass constants and arithmetic bounds against `cMax` -/

theorem cMax_eq_fr : cMax = fr cNumM167 cDenM167 := by
  unfold cMax cMaxR fr
  rw [ENNReal.ofReal_div_of_pos (by unfold cDenM167; positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

noncomputable def mS : ℝ≥0∞ := fr 1 (2 ^ 128)
noncomputable def m1 : ℝ≥0∞ := fr 1 (HI_1 * 2 ^ 121) + fr 1 (2 ^ 185)
noncomputable def mC : ℝ≥0∞ := fr 1 (HI_A * 2 ^ 121) + fr 1 (2 ^ 185)
noncomputable def mA : ℝ≥0∞ := fr 1 (HI_A * 2 ^ 120) + fr 1 (2 ^ 184)
noncomputable def mW : ℝ≥0∞ := fr K_HIT_144 (2 ^ 144)

theorem m1_le_mC : m1 ≤ mC := by
  unfold m1 mC
  simp only [HI_A, HI_1]
  exact add_le_add (fr_le_fr (by positivity) (by positivity) (by norm_num)) le_rfl

theorem mC_le_mA : mC ≤ mA := by
  unfold mC mA
  simp only [HI_A]
  exact add_le_add (fr_le_fr (by positivity) (by positivity) (by norm_num))
    (fr_le_fr (by positivity) (by positivity) (by norm_num))

theorem mS_le_mA : mS ≤ mA := by
  unfold mS mA
  simp only [HI_A]
  refine le_trans ?_ le_self_add
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

private theorem mA_le_inv2_127 : mA ≤ fr 1 (2 ^ 127) := by
  unfold mA
  simp only [HI_A]
  rw [fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

private theorem mA_sq_le : mA * mA ≤ fr 1 (2 ^ 254) := by
  refine (mul_le_mul' mA_le_inv2_127 mA_le_inv2_127).trans ?_
  unfold fr
  simp only [Nat.cast_one, one_div]
  rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← Nat.cast_mul]
  exact le_of_eq (congrArg (fun n : ℕ => ((n : ℝ≥0∞))⁻¹) (by norm_num))

theorem mC_add_mC_le_cMax : mC + mC ≤ cMax := by
  rw [cMax_eq_fr]; unfold mC cNumM167 cDenM167
  simp only [HI_A]
  rw [add_add_add_comm]
  rw [fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity),
    fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

theorem mS_add_m1_le_cMax : mS + m1 ≤ cMax := by
  rw [cMax_eq_fr]; unfold mS m1 cNumM167 cDenM167
  try simp only [HI_A, HI_1]
  rw [← add_assoc, fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

theorem mA_add_mA_sq_le_cMax : mA + mA * mA ≤ cMax := by
  refine le_trans (add_le_add le_rfl mA_sq_le) ?_
  rw [cMax_eq_fr]; unfold mA cNumM167 cDenM167
  try simp only [HI_A, HI_1]
  rw [add_assoc, fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

theorem mA_le_cMax : mA ≤ cMax := le_trans le_self_add mA_add_mA_sq_le_cMax
theorem mS_le_cMax : mS ≤ cMax := mS_le_mA.trans mA_le_cMax

theorem mW_add_mA_sq_le_cMax : mW + mA * mA ≤ cMax := by
  refine le_trans (add_le_add le_rfl mA_sq_le) ?_
  rw [cMax_eq_fr]; unfold mW K_HIT_144 cNumM167 cDenM167
  try simp only [HI_A, HI_1]
  rw [fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

theorem mW_le_cMax : mW ≤ cMax := le_trans le_self_add mW_add_mA_sq_le_cMax

/-! ### 3. Uniform point-mass lemmas for seeds, keys, and `M167_2832` sites -/

theorem probEvent_uniform_bitVec128_eq (g : BitVec 128) :
    Pr[fun x : BitVec 128 => x = g | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] ≤ mS := by
  unfold mS
  refine (probEvent_uniform_toNat_le 128 (fun n => n = g.toNat) (fun x => x = g)
    (fun x hx => hx ▸ rfl)).trans ?_
  have hc : ((Finset.range (2 ^ 128)).filter (fun n => n = g.toNat)).card ≤ 1 := card_filter_eq_le _ _
  exact fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right _ hc)

theorem probEvent_uniform_seedNode_eq (g : Node) :
    Pr[fun x : BitVec 128 => seedNode x = g | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] ≤ mS := by
  refine (probEvent_mono fun x _ hx => ?_).trans (probEvent_uniform_bitVec128_eq (g.setWidth 128))
  have h := congrArg (BitVec.setWidth 128) hx
  simpa [seedNode] using h

/-- Per-site upper bound on the point mass of `siteRed s`. -/
noncomputable def siteRedBound : Site → ℝ≥0∞
  | .bgsLeaf11 _ _ _ step => if step.val = 0 then m1 else mC
  | .bgsLeafGL .. => mC
  | .bgsEdge .. => mC
  | .bgsNode _ layer _ depth _ => if layer.val = 0 ∧ depth.val = 0 then mA else mC
  | .bgsMerkle .. => mA
  | .htF _ _ _ _ step => if step.val = 0 then m1 else mC
  | .htLeaf .. => mA
  | .htH .. => mA

theorem siteRedBound_le_mA (s : Site) : siteRedBound s ≤ mA := by
  cases s with
  | bgsLeaf11 _ _ _ step => simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC.trans mC_le_mA; exact mC_le_mA]
  | bgsLeafGL => exact mC_le_mA
  | bgsEdge => exact mC_le_mA
  | bgsNode _ layer _ depth _ => simp only [siteRedBound]; split_ifs <;> [exact le_rfl; exact mC_le_mA]
  | bgsMerkle => exact le_rfl
  | htF _ _ _ _ step => simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC.trans mC_le_mA; exact mC_le_mA]
  | htLeaf => exact le_rfl
  | htH => exact le_rfl

theorem probEvent_siteRed_le (s : Site) (g : Node) :
    Pr[fun x : BitVec 256 => siteRed s x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      siteRedBound s := by
  cases s with
  | bgsLeaf11 _ _ _ step =>
    simp only [siteRed, siteRedBound]; split_ifs
    · exact probEvent_uniform_step1NodeOf_le g
    · exact probEvent_uniform_chainNodeOf_le g
  | bgsLeafGL => exact probEvent_uniform_chainNodeOf_le g
  | bgsEdge => exact probEvent_uniform_chainNodeOf_le g
  | bgsNode _ layer _ depth _ =>
    simp only [siteRed, siteRedBound]; split_ifs
    · exact probEvent_uniform_merkleNodeOf_le g
    · exact probEvent_uniform_chainNodeOf_le g
  | bgsMerkle => exact probEvent_uniform_merkleNodeOf_le g
  | htF _ _ _ _ step =>
    simp only [siteRed, siteRedBound]; split_ifs
    · exact probEvent_uniform_step1NodeOf_le g
    · exact probEvent_uniform_chainNodeOf_le g
  | htLeaf => exact probEvent_uniform_merkleNodeOf_le g
  | htH => exact probEvent_uniform_merkleNodeOf_le g

theorem probEvent_matchesSite_le (s : Site) (v : CircuitVals) :
    Pr[fun y : BitVec 256 => matchesSite v s y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      siteRedBound s := by
  unfold matchesSite
  split_ifs with htop
  · subst htop
    exact (probEvent_uniform_pkRootOf_le _).trans mS_le_mA
  · exact probEvent_siteRed_le s (siteRed s (v.av s))

/-- Fix the entire stopped dictionary before sampling the fresh answer. No
marginal uniformity of a winning raw word or of either half is required. -/
theorem probEvent_recordMatch_le (top : TopRecord) (s : Site) (v : CircuitVals) :
    Pr[fun y : BitVec 256 => recordMatch top v s y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      siteRedBound s := by
  cases out : top.outcome with
  | exhausted =>
    have no : Pr[fun y : BitVec 256 => recordMatch top v s y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = 0 := by
      rw [probEvent_eq_zero_iff]
      intro y _ hit
      simpa only [recordMatch, out] using hit
    rw [no]; exact bot_le
  | found a =>
    simp only [recordMatch, out, matchesOpeningSite]
    by_cases root : s = topRootSite
    · subst s; simp only [if_true]
      exact (probEvent_uniform_pkRootOf_le _).trans mS_le_mA
    · simp only [root, if_false]
      exact probEvent_siteRed_le s (siteRed s (a.authRaw v s))

/-! ### 4. Structural parent lemmas for `M167_2832` -/

theorem signedConsistent_leaf_lt_htN {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw) :
    ∀ w : WotsLeaf, (sw w).isSome → w.leaf.val < htN w.l.val := by
  intro w hw
  obtain ⟨gd, _, heq⟩ := hcons.toDigest w hw
  have hlv : w.leaf.val = (wotsLeafOfPos w.l (htPosToFin gd.htPos)).leaf.val := by
    conv_lhs => rw [heq]
  rw [hlv]
  rcases gd.htPos with ⟨l0, l1, l2, l3⟩
  have h0 : l0.val < 992 := l0.isLt; have h1 : l1.val < 992 := l1.isLt
  have h2 : l2.val < 512 := l2.isLt; have h3 : l3.val < 416 := l3.isLt
  rcases w with ⟨⟨l, hl⟩, _, _⟩
  have hlCases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hlCases with rfl | rfl | rfl | rfl <;>
    (simp only [wotsLeafOfPos, htPosToFin, htPosToNat, htLeaf, htBitOffset, htHeight, htN]; omega)

theorem merklePairSite_two_distinct_parents (s : Site) (hs : MerklePairSite s) :
    ∃ u0 u1 : Label,
      (parents s)[0]? = some u0 ∧ (parents s)[1]? = some u1 ∧ u0 ≠ u1 := by
  cases s with
  | bgsNode pos layer owner depth idx =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro h
    simp only [Sum.inr.injEq, Site.bgsEdge.injEq] at h
    have := congrArg Fin.val (eq_of_heq h.2.2.2.2.1)
    dsimp only at this; omega
  | bgsMerkle pos h idx =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro heq
    simp only [Sum.inr.injEq] at heq
    rcases h with ⟨hv, hlt⟩
    cases hv with
    | zero =>
      simp only [bgsMerkleSite, bgsOwnerRootSite, Site.bgsNode.injEq] at heq
      have := congrArg Fin.val (eq_of_heq heq.2.2.1)
      dsimp only at this; omega
    | succ k =>
      simp only [bgsMerkleSite, Site.bgsMerkle.injEq] at heq
      have := congrArg Fin.val (eq_of_heq heq.2.2)
      dsimp only at this; omega
  | htLeaf l tree leaf =>
    have h0 : 0 < htL l.val := htL_pos l.val
    have h1 : 1 < htL l.val := one_lt_htL l.val
    by_cases hpres : leaf.val < htN l.val
    · refine ⟨htChainLabel l tree leaf ⟨0, h0⟩ (htW l.val - 1) le_rfl,
              htChainLabel l tree leaf ⟨1, h1⟩ (htW l.val - 1) le_rfl, ?_, ?_, ?_⟩
      · simp [parents, hpres, h0]
      · simp [parents, hpres, h1]
      · intro heq
        have hw : 1 < htW l.val := by rcases l with ⟨_ | _ | _ | _ | n, hl⟩ <;> simp [htW, D_LAYERS] at hl ⊢
        have htop : ∀ c : Fin (htL l.val),
            htChainLabel l tree leaf c (htW l.val - 1) le_rfl =
              .inr (.htF l tree leaf c ⟨htW l.val - 2, by omega⟩) := by
          intro c
          have hfn : ∀ st (hst : st ≤ htW l.val - 1) (k : Nat) (hk : k < htW l.val - 1), st = k + 1 →
              htChainLabel l tree leaf c st hst = .inr (.htF l tree leaf c ⟨k, hk⟩) := by
            rintro st hst k hk rfl; rfl
          exact hfn _ _ _ _ (by omega)
        rw [htop, htop] at heq
        simp only [Sum.inr.injEq, Site.htF.injEq] at heq
        have := congrArg Fin.val (eq_of_heq heq.2.2.2.1)
        dsimp only at this; omega
    · refine ⟨.inl (.ht l tree leaf ⟨0, h0⟩), .inl (.ht l tree leaf ⟨1, h1⟩), ?_, ?_, ?_⟩
      · simp [parents, hpres]
      · simp [parents, hpres]
      · intro heq
        simp only [Sum.inl.injEq, Seed.ht.injEq] at heq
        have := congrArg Fin.val (eq_of_heq heq.2.2.2)
        dsimp only at this; omega
  | htH l tree h idx =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro heq
    simp only [Sum.inr.injEq] at heq
    rcases h with ⟨hv, hlt⟩
    cases hv with
    | zero =>
      simp only [htTreeLabel, Site.htLeaf.injEq] at heq
      have := congrArg Fin.val (eq_of_heq heq.2.2)
      dsimp only at this; omega
    | succ k =>
      simp only [htTreeLabel, Site.htH.injEq] at heq
      have := congrArg Fin.val (eq_of_heq heq.2.2.2)
      dsimp only at this; omega
  | _ => exact absurd hs (by simp [MerklePairSite])

/-! ### 5. `sampleRem`, `queryBadOSafe`, and the static one-query cost bound `≤ cMax` -/

/-- Sample the remaining undisclosed secrets (`sk`, undisclosed `sv`, undisclosed `av`) onto `v0`. -/
noncomputable def sampleRem (D : Finset Query) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (v0 : CircuitVals) :
    ProbComp (SecretKey × CircuitVals) := by
  classical
  exact do
    let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
    let sv ← sampleFnOnto ((listSeed D).filter (fun s => !decide (Disclosed sd sw (.inl s))))
      v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128))
    let av ← sampleFnOnto ((listSite D).filter (fun s => !decide (Disclosed sd sw (.inr s))))
      v0.av ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    return (sk, ⟨sv, av⟩)

@[simp] theorem probFailure_sampleRem (D : Finset Query) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (v0 : CircuitVals) :
    Pr[⊥ | sampleRem D sd sw v0] = 0 := by
  classical
  simp [sampleRem]

/-- Fixed WOTS target `(ctr, cw)` determined solely by `wotsRaw w`. -/
noncomputable def wotsTarget (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf) :
    Option (Nat × WotsDigits) :=
  firstSome (decodeHWots0 w.l.val) (htSearchCap M_WOTS w.l.val)
    (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (wotsRaw w))

theorem plantedWots_eq_wotsTarget (ω : FullSecrets M_FTS M_WOTS) (l : Fin D_LAYERS)
    (pos : Fin (2 ^ H_TOTAL)) :
    plantedWots ω l pos = wotsTarget ω.wotsRaw (wotsLeafOfPos l pos) := rfl

/-- Per-query safe non-`H_msg` bad event (matching `finalBadOSafe`, guarded by `¬ BadHalfCasc sd`). -/
def queryBadOSafe (top : TopRecord) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (q : Query) (y : BitVec 256)
    (sk : SecretKey) (v : CircuitVals) : Prop :=
  match frame q with
  | some (s, xs) => ¬ BadHalfCasc sd ∧ (UndisclosedParentsMatch v sd sw s xs ∨ recordMatch top v s y)
  | none =>
    if queryTag q = TAG_PRF then ¬ BadHalfCasc sd ∧ extractSkSeed q = skSeedOf sk
    else if queryTag q = TAG_PRF_MSG then ¬ BadHalfCasc sd ∧ extractSkPrf q = skPrfOf sk
    else
      match wotsFrame q with
      | some (w, _, lt, rt) =>
          (¬ BadHalfCasc sd ∧ sw w = none ∧ (lt, rt) = honestMsgPair v w) ∨
          (match wotsTarget wotsRaw w with
           | some (_, cw0) => decodeHWotsTarget w.l.val (auth0CarryOf v w) y = some cw0
           | none => False)
      | none => False

theorem probEvent_of_evalSPMF_eq {α : Type} {m₁ m₂ : ProbComp α} (h : 𝒮[m₁] = 𝒮[m₂]) (P : α → Prop) :
    Pr[P | m₁] = Pr[P | m₂] := by
  classical
  rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite]
  refine tsum_congr fun x => ?_
  have ho : Pr[= x | m₁] = Pr[= x | m₂] := by
    rw [← probOutput_evalSPMF, h, probOutput_evalSPMF]
  simp [ho]

theorem probEvent_comp_of_bind_eq {α β : Type} {m : ProbComp α} {m' : ProbComp β}
    {f : α → β} (h : 𝒮[m >>= fun x => pure (f x)] = 𝒮[m']) (Q : β → Prop) :
    Pr[fun x => Q (f x) | m] = Pr[Q | m'] := by
  classical
  have h1 : Pr[fun x => Q (f x) | m] = Pr[Q | m >>= fun x => pure (f x)] := by
    rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
    refine tsum_congr fun x => ?_
    by_cases hx : Q (f x) <;> simp [hx]
  rw [h1]
  exact probEvent_of_evalSPMF_eq h Q

private theorem probEvent_sampleRem_seed {D : Finset Query} (hSeed : ∀ s : Seed, s ∈ domSeed D)
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)} {v0 : CircuitVals}
    {s : Seed} (hnot : ¬ Disclosed sd sw (.inl s)) (g : Node) :
    Pr[fun p : SecretKey × CircuitVals => labelNode p.2 (.inl s) = g | sampleRem D sd sw v0] ≤ mS := by
  classical
  have hmem : s ∈ (listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s'))) := by
    rw [List.mem_filter]; exact ⟨(mem_listSeed D s).mpr (hSeed s), by simp [hnot]⟩
  have hnd : ((listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s')))).Nodup :=
    (listSeed_nodup D).filter _
  have hlaw : 𝒮[sampleRem D sd sw v0 >>= fun p => pure (p.2.sv s)] = 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128))] := by
    unfold sampleRem; simp only [bind_assoc, pure_bind]
    rw [evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    trans 𝒮[sampleFnOnto ((listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s'))))
        v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv => pure (sv s)]
    · apply evalSPMF_bind_congr' _; intro sv
      exact evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp)) _
    · exact sampleFnOnto_eval_one _ hnd v0.sv _ (by simp) hmem
  simp only [labelNode]
  rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => p.2.sv s) hlaw (fun x => seedNode x = g)]
  exact probEvent_uniform_seedNode_eq g

private theorem probEvent_sampleRem_site {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)} {v0 : CircuitVals}
    {s : Site} (hnot : ¬ Disclosed sd sw (.inr s)) (g : Node) :
    Pr[fun p : SecretKey × CircuitVals => labelNode p.2 (.inr s) = g | sampleRem D sd sw v0] ≤
      siteRedBound s := by
  classical
  have hmem : s ∈ (listSite D).filter (fun s' => !decide (Disclosed sd sw (.inr s'))) := by
    rw [List.mem_filter]; exact ⟨(mem_listSite D s).mpr (hSite s), by simp [hnot]⟩
  have hnd : ((listSite D).filter (fun s' => !decide (Disclosed sd sw (.inr s')))).Nodup :=
    (listSite_nodup D).filter _
  have hlaw : 𝒮[sampleRem D sd sw v0 >>= fun p => pure (p.2.av s)] = 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
    unfold sampleRem; simp only [bind_assoc, pure_bind]
    rw [evalSPMF_bind_const_of_probFailure_zero _ (by simp),
      evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp))]
    exact sampleFnOnto_eval_one _ hnd v0.av _ (by simp) hmem
  simp only [labelNode]
  rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => p.2.av s) hlaw (fun x => siteRed s x = g)]
  exact probEvent_siteRed_le s g

private theorem probEvent_prod_le {α β : Type} (m1 : ProbComp α) (m2 : ProbComp β)
    (P : α → Prop) (Q : β → Prop) (b1 b2 : ℝ≥0∞) (h1 : Pr[P | m1] ≤ b1) (h2 : Pr[Q | m2] ≤ b2) :
    Pr[fun p : α × β => P p.1 ∧ Q p.2 | m1 >>= fun x => m2 >>= fun y => pure (x, y)] ≤ b1 * b2 := by
  classical
  rw [probEvent_bind_eq_tsum]
  have hterm : ∀ x, Pr[= x | m1] * Pr[fun p : α × β => P p.1 ∧ Q p.2 | m2 >>= fun y => pure (x, y)] ≤
      (if P x then Pr[= x | m1] else 0) * b2 := by
    intro x
    by_cases hx : P x
    · rw [if_pos hx]
      refine mul_le_mul' le_rfl ?_
      have : Pr[fun p : α × β => P p.1 ∧ Q p.2 | m2 >>= fun y => pure (x, y)] = Pr[Q | m2] := by
        rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
        refine tsum_congr fun y => by by_cases hy : Q y <;> simp [hx, hy]
      rw [this]; exact h2
    · rw [if_neg hx, zero_mul]
      have : Pr[fun p : α × β => P p.1 ∧ Q p.2 | m2 >>= fun y => pure (x, y)] = 0 := by
        rw [probEvent_bind_eq_tsum]
        refine ENNReal.tsum_eq_zero.mpr fun y => by simp [hx]
      rw [this, mul_zero]
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right, ← probEvent_eq_tsum_ite]
  exact mul_le_mul' h1 le_rfl

private theorem probEvent_sampleRem_two_labels {D : Finset Query}
    (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D)
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)} {v0 : CircuitVals}
    {u0 u1 : Label} (hne : u0 ≠ u1)
    (hn0 : ¬ Disclosed sd sw u0) (hn1 : ¬ Disclosed sd sw u1) (g0 g1 : Node) :
    Pr[fun p : SecretKey × CircuitVals => labelNode p.2 u0 = g0 ∧ labelNode p.2 u1 = g1 |
      sampleRem D sd sw v0] ≤ mA * mA := by
  classical
  have hndS := (listSeed_nodup D).filter (fun s' => !decide (Disclosed sd sw (.inl s')))
  have hndA := (listSite_nodup D).filter (fun s' => !decide (Disclosed sd sw (.inr s')))
  have hmemS : ∀ s, ¬ Disclosed sd sw (.inl s) →
      s ∈ (listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s'))) := fun s hs => by
    rw [List.mem_filter]; exact ⟨(mem_listSeed D s).mpr (hSeed s), by simp [hs]⟩
  have hmemA : ∀ s, ¬ Disclosed sd sw (.inr s) →
      s ∈ (listSite D).filter (fun s' => !decide (Disclosed sd sw (.inr s'))) := fun s hs => by
    rw [List.mem_filter]; exact ⟨(mem_listSite D s).mpr (hSite s), by simp [hs]⟩
  have hmix : ∀ (s0 : Seed) (s1 : Site) (hs0 : ¬ Disclosed sd sw (.inl s0))
      (hs1 : ¬ Disclosed sd sw (.inr s1)),
      𝒮[sampleRem D sd sw v0 >>= fun p => pure (p.2.sv s0, p.2.av s1)] =
        𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun x =>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (x, y)] := by
    intro s0 s1 hs0 hs1
    unfold sampleRem; simp only [bind_assoc, pure_bind]
    rw [evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    trans 𝒮[(sampleFnOnto ((listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s'))))
        v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv => pure (sv s0)) >>= fun x =>
        (sampleFnOnto ((listSite D).filter (fun s' => !decide (Disclosed sd sw (.inr s'))))
        v0.av ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av => pure (av s1)) >>= fun y =>
        pure (x, y)]
    · simp only [bind_assoc, pure_bind]
    · rw [evalSPMF_bind_left (sampleFnOnto_eval_one _ hndS v0.sv _ (by simp) (hmemS s0 hs0))]
      apply evalSPMF_bind_congr' _; intro x
      exact evalSPMF_bind_left (sampleFnOnto_eval_one _ hndA v0.av _ (by simp) (hmemA s1 hs1)) _
  cases u0 with
  | inl s0 =>
    cases u1 with
    | inl s1 =>
      have hne' : s0 ≠ s1 := fun h => hne (h ▸ rfl)
      have hlaw : 𝒮[sampleRem D sd sw v0 >>= fun p => pure (p.2.sv s0, p.2.sv s1)] =
          𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun x =>
            ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun y => pure (x, y)] := by
        unfold sampleRem; simp only [bind_assoc, pure_bind]
        rw [evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
        trans 𝒮[sampleFnOnto ((listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s'))))
            v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv => pure (sv s0, sv s1)]
        · apply evalSPMF_bind_congr' _; intro sv
          exact evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp)) _
        · exact sampleFnOnto_eval_two _ hndS v0.sv _ (by simp) (hmemS s0 hn0) (hmemS s1 hn1) hne'
      simp only [labelNode]
      rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => (p.2.sv s0, p.2.sv s1)) hlaw
        (fun q => seedNode q.1 = g0 ∧ seedNode q.2 = g1)]
      exact probEvent_prod_le _ _ _ _ mA mA ((probEvent_uniform_seedNode_eq g0).trans mS_le_mA)
        ((probEvent_uniform_seedNode_eq g1).trans mS_le_mA)
    | inr s1 =>
      simp only [labelNode]
      rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => (p.2.sv s0, p.2.av s1))
        (hmix s0 s1 hn0 hn1) (fun q => seedNode q.1 = g0 ∧ siteRed s1 q.2 = g1)]
      exact probEvent_prod_le _ _ _ _ mA mA ((probEvent_uniform_seedNode_eq g0).trans mS_le_mA)
        ((probEvent_siteRed_le s1 g1).trans (siteRedBound_le_mA s1))
  | inr s0 =>
    cases u1 with
    | inl s1 =>
      have hev : (fun p : SecretKey × CircuitVals => labelNode p.2 (.inr s0) = g0 ∧ labelNode p.2 (.inl s1) = g1) =
          (fun p : SecretKey × CircuitVals => seedNode (p.2.sv s1) = g1 ∧ siteRed s0 (p.2.av s0) = g0) := by
        funext p; exact propext and_comm
      rw [hev, probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => (p.2.sv s1, p.2.av s0))
        (hmix s1 s0 hn1 hn0) (fun q => seedNode q.1 = g1 ∧ siteRed s0 q.2 = g0)]
      exact probEvent_prod_le _ _ _ _ mA mA ((probEvent_uniform_seedNode_eq g1).trans mS_le_mA)
        ((probEvent_siteRed_le s0 g0).trans (siteRedBound_le_mA s0))
    | inr s1 =>
      have hne' : s0 ≠ s1 := fun h => hne (h ▸ rfl)
      have hlaw : 𝒮[sampleRem D sd sw v0 >>= fun p => pure (p.2.av s0, p.2.av s1)] =
          𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (x, y)] := by
        unfold sampleRem; simp only [bind_assoc, pure_bind]
        rw [evalSPMF_bind_const_of_probFailure_zero _ (by simp),
          evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp))]
        exact sampleFnOnto_eval_two _ hndA v0.av _ (by simp) (hmemA s0 hn0) (hmemA s1 hn1) hne'
      simp only [labelNode]
      rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => (p.2.av s0, p.2.av s1)) hlaw
        (fun q => siteRed s0 q.1 = g0 ∧ siteRed s1 q.2 = g1)]
      exact probEvent_prod_le _ _ _ _ mA mA ((probEvent_siteRed_le s0 g0).trans (siteRedBound_le_mA s0))
        ((probEvent_siteRed_le s1 g1).trans (siteRedBound_le_mA s1))

private theorem probEvent_sampleRem_sk {D : Finset Query} {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} {v0 : CircuitVals} (P : SecretKey → Prop) :
    Pr[fun p : SecretKey × CircuitVals => P p.1 | sampleRem D sd sw v0] =
      Pr[P | ($ᵗ SecretKey : ProbComp SecretKey)] := by
  classical
  have hlaw : 𝒮[sampleRem D sd sw v0 >>= fun p => pure p.1] = 𝒮[($ᵗ SecretKey : ProbComp SecretKey)] := by
    unfold sampleRem; simp only [bind_assoc, pure_bind]
    trans 𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => pure sk]
    · apply evalSPMF_bind_congr' _; intro sk
      rw [evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp)),
        evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp))]
    · simp
  exact probEvent_comp_of_bind_eq (f := Prod.fst) hlaw P

private theorem probEvent_joint_fst_le {α : Type} (m : ProbComp α) (hm : Pr[⊥ | m] = 0)
    (P : BitVec 256 → α → Prop) (b : ℝ≥0∞)
    (hb : ∀ a, Pr[fun y => P y a | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ b) :
    Pr[fun p : BitVec 256 × α => P p.1 p.2 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => m >>= fun a => pure (y, a)] ≤ b := by
  classical
  rw [probEvent_of_evalSPMF_eq (evalSPMF_bind_bind_swap _ _ _)]
  rw [probEvent_bind_eq_tsum]
  calc ∑' a, Pr[= a | m] * Pr[fun p : BitVec 256 × α => P p.1 p.2 |
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, a)]
      ≤ ∑' a, Pr[= a | m] * b := by
        apply ENNReal.tsum_le_tsum; intro a
        apply mul_le_mul' le_rfl
        have heq : Pr[fun p : BitVec 256 × α => P p.1 p.2 |
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, a)] =
            Pr[fun y => P y a | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
          rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
          refine tsum_congr fun y => ?_
          rw [probEvent_pure]; split_ifs <;> simp
        rw [heq]; exact hb a
    _ = (∑' a, Pr[= a | m]) * b := ENNReal.tsum_mul_right
    _ = 1 * b := by rw [tsum_probOutput_eq_sub, hm, tsub_zero]
    _ = b := one_mul b

private theorem probEvent_snd_le {α : Type} (m : ProbComp α) (Q : α → Prop) (b : ℝ≥0∞)
    (hb : Pr[Q | m] ≤ b) :
    Pr[fun p : BitVec 256 × α => Q p.2 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => m >>= fun a => pure (y, a)] ≤ b := by
  classical
  rw [probEvent_bind_eq_tsum]
  have hterm : ∀ y, Pr[fun p : BitVec 256 × α => Q p.2 | m >>= fun a => pure (y, a)] = Pr[Q | m] := by
    intro y
    rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
    refine tsum_congr fun a => by by_cases ha : Q a <;> simp [ha]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  have h1 : ∑' y, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = 1 := by
    rw [tsum_probOutput_eq_sub, probFailure_uniformSample, tsub_zero]
  rw [h1, one_mul]
  exact hb

private theorem probEvent_recordMatch_joint_le (top : TopRecord) (D : Finset Query) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (v0 : CircuitVals) (s : Site) :
    Pr[fun p : BitVec 256 × SecretKey × CircuitVals => recordMatch top p.2.2 s p.1 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] ≤ siteRedBound s :=
  probEvent_joint_fst_le (sampleRem D sd sw v0) (probFailure_sampleRem _ _ _ _)
    (fun y sv => recordMatch top sv.2 s y) (siteRedBound s) (fun sv => probEvent_recordMatch_le top s sv.2)

private theorem probEvent_parentHit_le
    (D : Finset Query) (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (hcons : SignedConsistent sd sw) (hnoHC : ¬ BadHalfCasc sd)
    (v0 : CircuitVals) (s : Site) (xs : List Node) :
    Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs |
      sampleRem D sd sw v0] + siteRedBound s ≤ cMax := by
  have hsingle : ∀ (i : Nat) (u : Label) (b : ℝ≥0∞),
      (parents s)[i]? = some u → ¬ Disclosed sd sw u →
      (∀ g : Node, Pr[fun p : SecretKey × CircuitVals => labelNode p.2 u = g | sampleRem D sd sw v0] ≤ b) →
      Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D sd sw v0] ≤ b := by
    intro i u b hi hnot hbd
    cases hx : xs[i]? with
    | none =>
      have : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]; intro p _ hp
        have := hp.2 i u hi hnot; rw [hx] at this; cases this
      rw [this]; exact bot_le
    | some g =>
      refine (probEvent_mono fun p _ hp => ?_).trans (hbd g)
      have := hp.2 i u hi hnot; rw [hx, Option.some.injEq] at this; exact this.symm
  have hpair : MerklePairSite s →
      Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D sd sw v0] +
        siteRedBound s ≤ cMax := by
    intro hp
    have hsw : ∀ w : WotsLeaf, (sw w).isSome → w.leaf.val < htN w.l.val :=
      signedConsistent_leaf_lt_htN hcons
    rcases merklePairSite_all_or_none hsw hnoHC s hp with hall | hnone
    · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]; intro p _ hpm
        obtain ⟨u, hu, hnot⟩ := hpm.1; exact hnot (hall u hu)
      rw [h0, zero_add]
      exact (siteRedBound_le_mA s).trans mA_le_cMax
    · obtain ⟨u0, u1, h0, h1, hne⟩ := merklePairSite_two_distinct_parents s hp
      have hm0 : u0 ∈ parents s := List.mem_of_getElem? h0
      have hm1 : u1 ∈ parents s := List.mem_of_getElem? h1
      have hbd : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs |
          sampleRem D sd sw v0] ≤ mA * mA := by
        cases hx0 : xs[0]? with
        | none =>
          have : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D sd sw v0] = 0 := by
            rw [probEvent_eq_zero_iff]; intro p _ hpm
            have := hpm.2 0 u0 h0 (hnone u0 hm0); rw [hx0] at this; cases this
          rw [this]; exact bot_le
        | some g0 =>
          cases hx1 : xs[1]? with
          | none =>
            have : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D sd sw v0] = 0 := by
              rw [probEvent_eq_zero_iff]; intro p _ hpm
              have := hpm.2 1 u1 h1 (hnone u1 hm1); rw [hx1] at this; cases this
            rw [this]; exact bot_le
          | some g1 =>
            refine (probEvent_mono fun p _ hpm => ?_).trans
              (probEvent_sampleRem_two_labels hSite hSeed hne (hnone u0 hm0) (hnone u1 hm1) g0 g1)
            have e0 := hpm.2 0 u0 h0 (hnone u0 hm0)
            have e1 := hpm.2 1 u1 h1 (hnone u1 hm1)
            rw [hx0, Option.some.injEq] at e0; rw [hx1, Option.some.injEq] at e1
            exact ⟨e0.symm, e1.symm⟩
      calc Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D sd sw v0] +
            siteRedBound s
          ≤ mA * mA + mA := add_le_add hbd (siteRedBound_le_mA s)
        _ = mA + mA * mA := add_comm _ _
        _ ≤ cMax := mA_add_mA_sq_le_cMax
  cases s with
  | bgsMerkle => exact hpair trivial
  | htLeaf => exact hpair trivial
  | htH => exact hpair trivial
  | bgsNode pos layer owner depth idx =>
    by_cases h00 : layer.val = 0 ∧ depth.val = 0
    · exact hpair h00
    · have hsr : siteRedBound (.bgsNode pos layer owner depth idx) = mC := by
        simp only [siteRedBound, h00, ↓reduceIte]
      rw [hsr]
      let cap1 : Fin (bgsRoundCap layer.val depth.val) :=
        ⟨bgsRoundCap layer.val depth.val - 1, by have := bgsRoundCap_pos depth.isLt; omega⟩
      let s0 : Site := .bgsEdge pos layer owner depth
        ⟨2 * idx.val, by have := idx.isLt; rw [pow_succ]; omega⟩ cap1
      let s1 : Site := .bgsEdge pos layer owner depth
        ⟨2 * idx.val + 1, by have := idx.isLt; rw [pow_succ]; omega⟩ cap1
      by_cases hd0 : Disclosed sd sw (.inr s0)
      · by_cases hd1 : Disclosed sd sw (.inr s1)
        · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw
              (.bgsNode pos layer owner depth idx) xs | sampleRem D sd sw v0] = 0 := by
            rw [probEvent_eq_zero_iff]; intro p _ hpm
            obtain ⟨u, hu, hnot⟩ := hpm.1
            simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact hnot hd0
            · exact hnot hd1
          rw [h0, zero_add]; exact mC_le_mA.trans mA_le_cMax
        · have hbd := hsingle 1 (.inr s1) mC rfl hd1 (fun g => probEvent_sampleRem_site hSite hd1 g)
          exact (add_le_add hbd le_rfl).trans mC_add_mC_le_cMax
      · have hbd := hsingle 0 (.inr s0) mC rfl hd0 (fun g => probEvent_sampleRem_site hSite hd0 g)
        exact (add_le_add hbd le_rfl).trans mC_add_mC_le_cMax
  | bgsLeaf11 pos owner leaf step =>
    by_cases hdisc : Disclosed sd sw (bgsLeafLabel11 pos owner leaf step.val (Nat.le_of_lt step.isLt))
    · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw
          (.bgsLeaf11 pos owner leaf step) xs | sampleRem D sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]; intro p _ hpm
        obtain ⟨u, hu, hnot⟩ := hpm.1
        simp only [parents, List.mem_singleton] at hu; subst hu; exact hnot hdisc
      rw [h0, zero_add]; exact (siteRedBound_le_mA _).trans mA_le_cMax
    · rcases step with ⟨sv, hsv⟩
      cases sv with
      | zero =>
        have hbd := hsingle 0 (.inl (.bgs11 pos owner leaf)) mS rfl hdisc
          (fun g => probEvent_sampleRem_seed hSeed hdisc g)
        simpa only [siteRedBound, ↓reduceIte] using (add_le_add hbd le_rfl).trans mS_add_m1_le_cMax
      | succ k =>
        have hbd := hsingle 0 (.inr (.bgsLeaf11 pos owner leaf ⟨k, by omega⟩)) mC rfl hdisc
          (fun g => (probEvent_sampleRem_site hSite hdisc g).trans (by
            simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC; exact le_rfl]))
        simpa only [siteRedBound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using
          (add_le_add hbd le_rfl).trans mC_add_mC_le_cMax
  | bgsLeafGL pos layer owner leaf =>
    let nextOw : Fin (bgsNumOwners (layer.val + 1)) :=
      ⟨(owner.val % 16) * 16 + leaf.val, by
        have h1 : owner.val % 16 < 16 := Nat.mod_lt _ (by decide)
        have h2 : leaf.val < 16 := leaf.isLt
        simp only [bgsNumOwners, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega⟩
    let ps : Site := bgsOwnerRootSite pos ⟨layer.val + 1, by have := layer.isLt; unfold BGS_ROUNDS; omega⟩ nextOw
    by_cases hdisc : Disclosed sd sw (.inr ps)
    · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw
          (.bgsLeafGL pos layer owner leaf) xs | sampleRem D sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]; intro p _ hpm
        obtain ⟨u, hu, hnot⟩ := hpm.1
        simp only [parents, List.mem_singleton] at hu; subst hu; exact hnot hdisc
      rw [h0, zero_add]; exact mC_le_mA.trans mA_le_cMax
    · have hsr : siteRedBound ps = mC := by
        simp only [ps, bgsOwnerRootSite, siteRedBound, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte]
      have hbd := hsingle 0 (.inr ps) mC rfl hdisc
        (fun g => (probEvent_sampleRem_site hSite hdisc g).trans (le_of_eq hsr))
      exact (add_le_add hbd le_rfl).trans mC_add_mC_le_cMax
  | htF l tree leaf ci step =>
    by_cases hdisc : Disclosed sd sw (htChainLabel l tree leaf ci step.val (Nat.le_of_lt step.isLt))
    · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw
          (.htF l tree leaf ci step) xs | sampleRem D sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]; intro p _ hpm
        obtain ⟨u, hu, hnot⟩ := hpm.1
        simp only [parents, List.mem_singleton] at hu; subst hu; exact hnot hdisc
      rw [h0, zero_add]; exact (siteRedBound_le_mA _).trans mA_le_cMax
    · rcases step with ⟨sv, hsv⟩
      cases sv with
      | zero =>
        have hbd := hsingle 0 (.inl (.ht l tree leaf ci)) mS rfl hdisc
          (fun g => probEvent_sampleRem_seed hSeed hdisc g)
        simpa only [siteRedBound, ↓reduceIte] using (add_le_add hbd le_rfl).trans mS_add_m1_le_cMax
      | succ k =>
        have hbd := hsingle 0 (.inr (.htF l tree leaf ci ⟨k, by omega⟩)) mC rfl hdisc
          (fun g => (probEvent_sampleRem_site hSite hdisc g).trans (by
            simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC; exact le_rfl]))
        simpa only [siteRedBound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using
          (add_le_add hbd le_rfl).trans mC_add_mC_le_cMax
  | bgsEdge pos layer owner depth nodeIdx step =>
    by_cases hdisc : Disclosed sd sw (bgsEdgeLabel pos layer owner depth nodeIdx step.val (Nat.le_of_lt step.isLt))
    · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw
          (.bgsEdge pos layer owner depth nodeIdx step) xs | sampleRem D sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]; intro p _ hpm
        obtain ⟨u, hu, hnot⟩ := hpm.1
        simp only [parents, List.mem_singleton] at hu; subst hu; exact hnot hdisc
      rw [h0, zero_add]; exact mC_le_mA.trans mA_le_cMax
    · have hparSite : ∃ ps : Site,
          bgsEdgeLabel pos layer owner depth nodeIdx step.val (Nat.le_of_lt step.isLt) = .inr ps ∧
          siteRedBound ps ≤ mC := by
        rcases step with ⟨sv, hsv⟩
        cases sv with
        | zero =>
          unfold bgsEdgeLabel
          split_ifs with hbot h11
          · exact ⟨_, rfl, by simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC; exact le_rfl]⟩
          · exact ⟨_, rfl, le_rfl⟩
          · exact ⟨_, rfl, by simp only [siteRedBound, Nat.add_eq_zero_iff, one_ne_zero, and_false, and_false, ↓reduceIte]; exact le_rfl⟩
        | succ k => exact ⟨_, rfl, le_rfl⟩
      obtain ⟨ps, hps, hpsLe⟩ := hparSite
      have hdisc' : ¬ Disclosed sd sw (.inr ps) := by rwa [← hps]
      have hbd := hsingle 0 (.inr ps) mC (by simp [parents, hps]) hdisc'
        (fun g => (probEvent_sampleRem_site hSite hdisc' g).trans hpsLe)
      exact (add_le_add hbd le_rfl).trans mC_add_mC_le_cMax

/-- **Master per-query cost bound (`≤ cMax`) for `M167_2832`.** -/
theorem queryBadOSafe_prob_le (top : TopRecord)
    (D : Finset Query) (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) (hcons : SignedConsistent sd sw)
    (v0 : CircuitVals) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (q : Query) :
    Pr[fun p => queryBadOSafe top wotsRaw sd sw q p.1 p.2.1 p.2.2 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] ≤ cMax := by
  unfold queryBadOSafe
  cases hfr : frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    by_cases hhc : BadHalfCasc sd
    · have h0 : Pr[fun p : BitVec 256 × SecretKey × CircuitVals =>
          ¬ BadHalfCasc sd ∧ (UndisclosedParentsMatch p.2.2 sd sw s xs ∨ recordMatch top p.2.2 s p.1) |
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] = 0 := by
        rw [probEvent_eq_zero_iff]; intro _ _ h; exact h.1 hhc
      rw [h0]; exact bot_le
    · refine (probEvent_mono fun p _ h => h.2).trans ((probEvent_or_le _ _ _).trans ?_)
      have h1 := probEvent_snd_le (sampleRem D sd sw v0)
        (fun sv => UndisclosedParentsMatch sv.2 sd sw s xs) _ le_rfl
      have h2 := probEvent_recordMatch_joint_le top D sd sw v0 s
      exact (add_le_add h1 h2).trans (probEvent_parentHit_le D hSite hSeed sd sw hcons hhc v0 s xs)
  | none =>
    split_ifs with hprf hprfMsg
    · refine (probEvent_mono fun p _ h => h.2).trans ?_
      refine (probEvent_snd_le (sampleRem D sd sw v0)
        (fun sv => extractSkSeed q = skSeedOf sv.1) mS ?_).trans mS_le_cMax
      rw [probEvent_sampleRem_sk (fun sk => extractSkSeed q = skSeedOf sk)]
      exact (probEvent_mono fun sk _ h => h.symm).trans (probEvent_uniform_skSeed_le _)
    · refine (probEvent_mono fun p _ h => h.2).trans ?_
      refine (probEvent_snd_le (sampleRem D sd sw v0)
        (fun sv => extractSkPrf q = skPrfOf sv.1) mS ?_).trans mS_le_cMax
      rw [probEvent_sampleRem_sk (fun sk => extractSkPrf q = skPrfOf sk)]
      exact (probEvent_mono fun sk _ h => h.symm).trans (probEvent_uniform_skPrf_le _)
    · cases hwf : wotsFrame q with
      | none => simp
      | some wf =>
        rcases wf with ⟨w, _, lt, rt⟩
        refine (probEvent_or_le _ _ _).trans ?_
        have h1 : Pr[fun p : BitVec 256 × SecretKey × CircuitVals =>
            ¬ BadHalfCasc sd ∧ sw w = none ∧ (lt, rt) = honestMsgPair p.2.2 w |
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] ≤ mA * mA := by
          refine (probEvent_mono fun p _ h => h.2).trans ?_
          refine probEvent_snd_le (sampleRem D sd sw v0)
            (fun sv => sw w = none ∧ (lt, rt) = honestMsgPair sv.2 w) (mA * mA) ?_
          by_cases hnone : sw w = none
          · have hn0 := not_disclosed_honestMsgChild hcons hnone 0
            have hn1 := not_disclosed_honestMsgChild hcons hnone 1
            have hne : (Sum.inr (honestMsgChild w 0) : Label) ≠ Sum.inr (honestMsgChild w 1) :=
              fun h => honestMsgChild_ne w (Sum.inr.inj h)
            refine (probEvent_mono fun sv _ h => ?_).trans
              (probEvent_sampleRem_two_labels hSite hSeed hne hn0 hn1 lt rt)
            have hp := Prod.mk.inj h.2
            exact ⟨hp.1.symm, hp.2.symm⟩
          · have : Pr[fun sv : SecretKey × CircuitVals => sw w = none ∧ (lt, rt) = honestMsgPair sv.2 w |
                sampleRem D sd sw v0] = 0 := by
              rw [probEvent_eq_zero_iff]; intro _ _ h; exact hnone h.1
            rw [this]; exact bot_le
        have h2 : Pr[fun p : BitVec 256 × SecretKey × CircuitVals =>
            (match wotsTarget wotsRaw w with | some (_, cw0) => decodeHWotsTarget w.l.val (auth0CarryOf p.2.2 w) p.1 = some cw0 | none => False) |
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] ≤ mW := by
          cases hwt : wotsTarget wotsRaw w with
          | none => simp
          | some cw =>
            refine probEvent_joint_fst_le (sampleRem D sd sw v0) (probFailure_sampleRem _ _ _ _)
              (fun y sv => decodeHWotsTarget w.l.val (auth0CarryOf sv.2 w) y = some cw.2) mW ?_
            intro sv
            exact probEvent_uniform_decodeHWotsTarget_le w.l.val (auth0CarryOf sv.2 w) cw.2
        calc _ ≤ mA * mA + mW := add_le_add h1 h2
          _ = mW + mA * mA := add_comm _ _
          _ ≤ cMax := mW_add_mA_sq_le_cMax

end ShrincsGolfCandidate.M167_2832.SecProjO2
