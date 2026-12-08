-- New file of the 2,831-byte entry (Apache 2.0); see the submission note.
import ShrincsGolfCandidate.M167_2832.SecFrame
import ShrincsGolfCandidate.M167_2832.BudgetsQueries
import ShrincsGolfCandidate.M167_2832.SiteMass

/-! Exhaustion of the pilot's single top search, in the shared lazy oracle.
The induction is uniform in the whole cache, the ordinary labels, and the
secret. Only the two physical addresses have a freshness invariant. -/

namespace ShrincsGolfCandidate.M167_2832.SecTopFailure

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.SecCircuit
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.Budgets
open ShrincsGolfCandidate.M167_2832.SiteMass
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal

set_option maxHeartbeats 1200000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM

private theorem merkleByte (a : BitVec 256) :
    (merkleNodeOf a).toNat % 256 = a.toNat % 256 := by
  have he := (frac_red_fields HI_A 120 a _ (merkleNodeOf_toNat a)).1
  have h2 : (merkleNodeOf a).toNat % 2 ^ 120 % 256 = a.toNat % 2 ^ 120 % 256 :=
    congrArg (· % 256) he.symm
  rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 120),
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 120)] at h2
  exact h2

private theorem byte_miss (r : Nat) (hr : r < 256) :
    Pr[fun a : BitVec 256 => (merkleNodeOf a).toNat % 256 ≠ r | ($ᵗ BitVec 256)] ≤
      fr 255 256 := by
  have h := probEvent_uniform_toNat_le 256 (fun n => n % 256 ≠ r ∧ True)
    (fun a => (merkleNodeOf a).toNat % 256 ≠ r) (fun a ha => ⟨by simpa only [merkleByte] using ha, trivial⟩)
  have he : ((Finset.range 256).filter (fun n => n ≠ r)) = (Finset.range 256).erase r := by
    ext n; simp [and_comm]
  have hcard : ((Finset.range 256).filter (fun n => n ≠ r)).card = 255 := by
    rw [he, Finset.card_erase_of_mem (Finset.mem_range.mpr hr), Finset.card_range]
  rw [show 2 ^ 256 = 256 * (2 ^ 248 : Nat) by decide,
    card_range_mul_filter 256 (fun n => n ≠ r) (fun _ => True), hcard, card_true] at h
  exact h.trans (fr_le_fr (by decide) (by decide) (by decide))

private theorem alias_mass (seen : List Node) :
    Pr[fun a : BitVec 256 => merkleNodeOf a ∈ seen | ($ᵗ BitVec 256)] ≤
      (seen.length : ℝ≥0∞) * fr 1 (2 ^ 40) := by
  induction seen with
  | nil => simp
  | cons p ps ih =>
    have hatom : Pr[fun a : BitVec 256 => merkleNodeOf a = p | ($ᵗ BitVec 256)] ≤ fr 1 (2 ^ 40) := by
      refine (probEvent_uniform_merkleNodeOf_le p).trans ?_
      rw [fr_add (by decide) (by decide)]
      exact fr_le_fr (by decide) (by decide) (by decide)
    simp only [List.mem_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (probEvent_or_le _ _ _).trans ((add_le_add hatom ih).trans (add_comm _ _).le)

-- This deliberately rounds the alias bound up. It keeps the numerical proof small.
private noncomputable def stepMiss : ℝ≥0∞ := fr 33423361 33554432

private theorem miss_arith :
    (TOP_TRIALS : ℝ≥0∞) * fr 1 (2 ^ 40) + fr 255 256 ≤ stepMiss := by
  rw [show (TOP_TRIALS : ℝ≥0∞) * fr 1 (2 ^ 40) = fr TOP_TRIALS (2 ^ 40) by
    simp [fr, div_eq_mul_inv, mul_assoc]]
  rw [fr_add (by decide) (by decide)]
  exact fr_le_fr (by decide) (by decide) (by decide)

theorem topTail_arith : stepMiss ^ (TOP_TRIALS - 1) ≤ (1 / 2 : ℝ≥0∞) ^ 185 := by
  have hR := pow_one_sub_le_inv_two_pow_quad (A := (33554432 : ℝ)) (B := 131071)
    (N := 32767) (K := 185) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he : stepMiss = ENNReal.ofReal ((33554432 - 131071 : ℝ) / 33554432) := by
    unfold stepMiss fr
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [he, ← ENNReal.ofReal_pow (by norm_num)]
  have hh : ENNReal.ofReal ((1 : ℝ) / 2) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [← hh, ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hR

/-- Future bottom inputs have not occurred, and the upper cache is supported
on at most t previous intermediate reductions (duplicates are permitted). -/
structure Clean (i : TopInputs) (t : Nat) (seen : List Node) (c : QueryCache HashSpec) : Prop where
  count : seen.length ≤ t
  lower : ∀ j, t ≤ j → j < TOP_TRIALS → c (i.first j) = none
  upper : ∀ p, p ∉ seen → c (i.last p) = none

private theorem clean_next (i : TopInputs) {t : Nat} {seen : List Node} {c : QueryCache HashSpec}
    (ok : Clean i t seen c) (ht : t < TOP_TRIALS) (a : BitVec 256) :
    let p := merkleNodeOf a
    let c1 := c.cacheQuery (i.first t) a
    Clean i (t + 1) (p :: seen) c1 ∧
      ∀ b, Clean i (t + 1) (p :: seen) (c1.cacheQuery (i.last p) b) := by
  dsimp only
  have lo : ∀ j, t + 1 ≤ j → j < TOP_TRIALS →
      (c.cacheQuery (i.first t) a) (i.first j) = none := by
    intro j hj hj'
    rw [QueryCache.cacheQuery_of_ne]
    · exact ok.lower j (by omega) hj'
    · intro eq; have := topFirst_injective i hj' ht eq; omega
  have hi : ∀ p, p ∉ merkleNodeOf a :: seen → (c.cacheQuery (i.first t) a) (i.last p) = none := by
    intro p hp
    rw [QueryCache.cacheQuery_of_ne _ _ (topFirst_ne_last i t p).symm]
    exact ok.upper p (fun h => hp (List.mem_cons_of_mem _ h))
  have count : (merkleNodeOf a :: seen).length ≤ t + 1 := Nat.succ_le_succ ok.count
  refine ⟨⟨count, lo, hi⟩, fun b => ⟨count, ?_, ?_⟩⟩
  · intro j hj hj'
    rw [QueryCache.cacheQuery_of_ne _ _ (topFirst_ne_last i j _)]
    exact lo j hj hj'
  · intro p hp
    rw [QueryCache.cacheQuery_of_ne]
    · exact hi _ hp
    · intro eq; exact hp (List.mem_cons.mpr (Or.inl (topLast_injective i eq)))

private noncomputable def loss {α : Type} : PadResult α → ℝ≥0∞
  | .exhausted => 1
  | .found _ => 0

private noncomputable def searchLoss (i : TopInputs) (n t : Nat) (c : QueryCache HashSpec) : ℝ≥0∞ :=
  expectedValue (roRun (searchL3NonzeroM i.d i.left6 i.left7 (i.left.toNat % 256) n t) c)
    (fun z => loss z.1)

private noncomputable def upperLoss (i : TopInputs) (p : Node) (c : QueryCache HashSpec)
    (K : QueryCache HashSpec → ℝ≥0∞) :=
  expectedValue ((HashSpec.randomOracle (i.last p)).run c) (fun b =>
    if (merkleNodeOf b.1).toNat % 256 = i.left.toNat % 256 then 0 else K b.2)

private theorem loss_step (i : TopInputs) (n t : Nat) (c : QueryCache HashSpec)
    (fresh : c (i.first t) = none) :
    searchLoss i (n + 1) t c =
      expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun a =>
        upperLoss i (merkleNodeOf a) (c.cacheQuery (i.first t) a) (searchLoss i n (t + 1))) := by
  unfold searchLoss
  rw [searchL3NonzeroM_succ_eq, roRun_bind, ev_bind, roRun_hQuery]
  change expectedValue ((HashSpec.randomOracle (i.first t)).run c) _ = _
  rw [expectedValue_ro_fresh _ _ fresh]
  refine congrArg (expectedValue _) (funext fun a => ?_)
  dsimp only
  rw [roRun_bind, ev_bind, roRun_hQuery]
  unfold upperLoss
  refine congrArg (expectedValue _) (funext fun b => ?_)
  dsimp only
  by_cases hb : (merkleNodeOf b.1).toNat % 256 = i.left.toNat % 256
  · simp only [hb, if_true, roRun_pure, ev_pure, loss]
  · simp only [hb, if_false]

private theorem upperLoss_le (i : TopInputs) (p : Node) (c : QueryCache HashSpec)
    (K : QueryCache HashSpec → ℝ≥0∞) (z : ℝ≥0∞) (hc : K c ≤ z)
    (hu : ∀ b, K (c.cacheQuery (i.last p) b) ≤ z) :
    upperLoss i p c K ≤ if (c (i.last p)).isSome then z else fr 255 256 * z := by
  unfold upperLoss
  rw [randomOracle.run_eq]
  cases h : c (i.last p) with
  | some b =>
    simp only [ev_pure, Option.isSome_some, if_true]
    split_ifs <;> first | exact zero_le | exact hc
  | none =>
    simp only [ev_bind, ev_pure, Option.isSome_none, Bool.false_eq_true, if_false]
    have hh := ev_ite_le (fun b => (merkleNodeOf b).toNat % 256 ≠ i.left.toNat % 256)
      z 0 (fun b => if (merkleNodeOf b).toNat % 256 = i.left.toNat % 256 then 0
                     else K (c.cacheQuery (i.last p) b)) (fun b => by split_ifs <;> simp_all)
    simp only [mul_zero, add_zero] at hh
    exact hh.trans (mul_le_mul' (byte_miss _ (Nat.mod_lt _ (by decide))) le_rfl)

theorem searchLoss_le (i : TopInputs) (n t : Nat) (bound : t + n ≤ TOP_TRIALS)
    (seen : List Node) (c : QueryCache HashSpec) (ok : Clean i t seen c) :
    searchLoss i n t c ≤ stepMiss ^ n := by
  induction n generalizing t seen c with
  | zero => simp [searchLoss, searchL3NonzeroM, loss]
  | succ n ih =>
    have ht : t < TOP_TRIALS := by omega
    rw [loss_step i n t c (ok.lower t le_rfl ht)]
    let z := stepMiss ^ n
    let g := fun a : BitVec 256 =>
      upperLoss i (merkleNodeOf a) (c.cacheQuery (i.first t) a) (searchLoss i n (t + 1))
    have point (a : BitVec 256) : g a ≤ if merkleNodeOf a ∈ seen then z else fr 255 256 * z := by
      have nxt := clean_next i ok ht a
      have up := upperLoss_le i (merkleNodeOf a) (c.cacheQuery (i.first t) a)
        (searchLoss i n (t + 1)) z (ih _ (by omega) _ _ nxt.1)
        (fun b => ih _ (by omega) _ _ (nxt.2 b))
      by_cases hm : merkleNodeOf a ∈ seen
      · rw [if_pos hm]
        refine up.trans ?_; split_ifs
        · exact le_rfl
        · calc fr 255 256 * z ≤ 1 * z := mul_le_mul' (show fr 255 256 ≤ 1 by
                 simpa [fr] using (fr_le_fr (a := 255) (b := 256) (c := 1) (d := 1)
                   (by decide) (by decide) (by decide))) le_rfl
               _ = z := one_mul _
      · have h0 := ok.upper _ hm
        rw [QueryCache.cacheQuery_of_ne _ _ (topFirst_ne_last i t _).symm, h0] at up
        simpa [hm] using up
    have h := ev_ite_le _ z (fr 255 256 * z) g point
    have hAli := alias_mass seen
    have hn : (seen.length : ℝ≥0∞) ≤ (TOP_TRIALS : ℝ≥0∞) := by
      exact_mod_cast ok.count.trans (Nat.le_of_lt ht)
    refine h.trans (?_ : _ ≤ stepMiss ^ (n + 1))
    calc _ ≤ ((TOP_TRIALS : ℝ≥0∞) * fr 1 (2 ^ 40)) * z + 1 * (fr 255 256 * z) :=
          add_le_add (mul_le_mul' (hAli.trans (mul_le_mul' hn le_rfl)) le_rfl)
            (mul_le_mul' probEvent_le_one le_rfl)
      _ = ((TOP_TRIALS : ℝ≥0∞) * fr 1 (2 ^ 40) + fr 255 256) * z := by rw [one_mul, add_mul]
      _ ≤ stepMiss * z := mul_le_mul' miss_arith le_rfl
      _ = _ := by rw [pow_succ']

private theorem ordinary_clean (seed : BitVec 128) {x : L3Heap × RCache}
    (hx : x ∈ support (roRun (ordinaryL3BuildM seed) ∅)) :
    Clean (.ofHeap x.1) 1 [(x.1.level 7).getD 3 0] x.2 := by
  let h : Hash := fun q => (x.2 q).getD 0
  have hc : Completes x.2 h := fun q a ha => by simp [h, ha]
  have result := (completes_run _ _ hx hc).1
  have trace : (∀ u, Wire.wireH 3 0 3 6
          (((evalWithAnswerFn h (ordinaryL3BuildM seed)).level 6).getD 6 0) u ∈ queryTrace h (ordinaryL3BuildM seed) →
        u = (((evalWithAnswerFn h (ordinaryL3BuildM seed)).level 6).getD 7 0)) ∧
      (∀ u, Wire.wireH 3 0 1 7
          (((evalWithAnswerFn h (ordinaryL3BuildM seed)).level 7).getD 2 0) u ∈ queryTrace h (ordinaryL3BuildM seed) →
        u = (((evalWithAnswerFn h (ordinaryL3BuildM seed)).level 7).getD 3 0)) := ordinaryL3_trace_sites h seed
  rw [result] at trace
  refine ⟨le_rfl, ?_, ?_⟩
  · intro j lo hi
    by_contra hused
    have hv := trace.1 _ (new_cell_queried _ _ _ h _ hx hc rfl hused)
    have he : (TopInputs.ofHeap x.1).first j = (TopInputs.ofHeap x.1).first 0 := by
      change Wire.wireH 3 0 3 6 _ _ = Wire.wireH 3 0 3 6 _ _
      simpa [TopInputs.interval, TopInputs.ofHeap] using congrArg
        (Wire.wireH 3 0 3 6 ((x.1.level 6).getD 6 0)) hv
    have := topFirst_injective _ hi (by decide) he
    omega
  · intro p hp
    by_contra hused
    have hv := trace.2 p (new_cell_queried _ _ _ h _ hx hc rfl hused)
    exact hp (List.mem_singleton.mpr hv)

private theorem stopped_loss (seed : BitVec 128) {x : L3Heap × RCache}
    (hx : x ∈ support (roRun (ordinaryL3BuildM seed) ∅)) :
    expectedValue (roRun (searchL3SpineM x.1) x.2) (fun z => loss z.1) ≤
      (1 / 2 : ℝ≥0∞) ^ 185 := by
  rw [searchL3SpineM_eq]
  split_ifs
  · simp [loss]
  · exact (searchLoss_le (.ofHeap x.1) (TOP_TRIALS - 1) 1 (by decide) _ _ (ordinary_clean seed hx)).trans
      topTail_arith

private theorem exhaustion_as_loss (p : OracleComp HashSpec (PadResult L3Spine)) :
    Pr[fun r => r = PadResult.exhausted | withRandomOracle p] =
      expectedValue (roRun p ∅) (fun x => loss x.1) := by
  classical
  change Pr[fun r => r = PadResult.exhausted | (simulateQ HashSpec.randomOracle p).run' ∅] = _
  rw [StateT.run'_eq, ← expectedValue_ite_one, ev_map]
  unfold roRun
  apply congrArg (expectedValue _); funext x
  cases x with | mk r c => cases r <;> simp [loss]

/-- Structural failure per fixed key, in the organizer's oracle starting empty.
The ordinary zero trial has already been charged; the bound even permits a
certain zero-trial miss. This event is shared by keygen and every rebuild. -/
theorem top_exhaustion_le (seed : BitVec 128) :
    Pr[fun r => r = PadResult.exhausted |
      withRandomOracle (ordinaryL3BuildM seed >>= searchL3SpineM)] ≤ (1 / 2 : ℝ≥0∞) ^ 185 := by
  rw [exhaustion_as_loss, roRun_bind, ev_bind]
  calc _ ≤ expectedValue (roRun (ordinaryL3BuildM seed) ∅) (fun _ => (1 / 2 : ℝ≥0∞) ^ 185) :=
        expectedValue_mono_of_support fun x hx => stopped_loss seed hx
       _ = _ := expectedValue_const (VarDecomp.probFailure_probComp _) _

private def finishKey (hp : L3Heap) : PadResult L3Spine → OracleComp HashSpec (Option PublicKey)
  | .exhausted => pure none
  | .found w => l3RootM (hp.freeze w) true >>= fun raw => pure (some (pkRootOf raw))

private theorem keygen_split (sk : SecretKey) :
    keygenIdeal sk =
      (ordinaryL3BuildM (skSeedOf sk) >>= fun hp => searchL3SpineM hp >>= finishKey hp) := by
  rw [keygenIdeal_eq, buildL3HeapM_eq, bind_assoc]
  refine bind_congr fun hp => ?_
  rw [bind_assoc]
  refine bind_congr fun outcome => ?_
  cases outcome with
  | exhausted => simp only [finishL3, finishKey, keyOutput, pure_bind]
  | found w =>
    simp only [finishL3, finishKey, keyOutput, bind_assoc, pure_bind]

/-- The `none` event of any program of this shape is the exhaustion event of its
search (stated for an abstract build, so that no rewrite can unfold the build). -/
private theorem none_prob_eq (B : OracleComp HashSpec L3Heap) :
    Pr[fun pk => pk = none |
        withRandomOracle (B >>= fun hp => searchL3SpineM hp >>= finishKey hp)] =
      Pr[fun r => r = PadResult.exhausted | withRandomOracle (B >>= searchL3SpineM)] := by
  classical
  rw [exhaustion_as_loss]
  change Pr[fun pk => pk = none | (simulateQ HashSpec.randomOracle
    (B >>= fun hp => searchL3SpineM hp >>= finishKey hp)).run' ∅] = _
  rw [StateT.run'_eq, ← expectedValue_ite_one, ev_map]
  change expectedValue (roRun (B >>= fun hp => searchL3SpineM hp >>= finishKey hp) ∅)
    (fun x => if x.1 = none then 1 else 0) = _
  rw [roRun_bind, roRun_bind, ev_bind, ev_bind]
  refine congrArg (expectedValue _) (funext fun x => ?_)
  rw [roRun_bind, ev_bind]
  refine congrArg (expectedValue _) (funext fun y => ?_)
  rcases y with ⟨outcome, c⟩
  cases outcome with
  | exhausted => simp [finishKey, loss]
  | found w =>
    simp only [finishKey, loss]
    rw [roRun_bind, ev_bind]
    simp only [roRun_pure, ev_pure, reduceCtorEq, if_false, ↓reduceIte]
    exact expectedValue_const (VarDecomp.probFailure_probComp _) 0

/-- For the actual key generator, `none` is precisely the single structural
failure. A winning zero public key, like every other key, is `some pk`. -/
theorem keygen_none_le (sk : SecretKey) :
    Pr[fun pk => pk = none | withRandomOracle (keygenIdeal sk)] ≤ (1 / 2 : ℝ≥0∞) ^ 185 := by
  rw [keygen_split, none_prob_eq]
  exact top_exhaustion_le (skSeedOf sk)

end ShrincsGolfCandidate.M167_2832.SecTopFailure
