import ShrincsGolfCandidate.Bgs4.BudgetsCompleteness
import ShrincsGolfCandidate.Bgs4.GateDecPos
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899Sign
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Trim

/-!
# `CapReduce2899`: Global reduction from `K = 14` capped `signIdeal` to `signPlain` (`≤ 2⁻¹³⁸`)

Using the exact `BudgetsCompleteness` concentration + 15-block pattern-sum machinery at threshold
`kCap l = if l < 3 then nL l / 256 else 7`
(giving `good ≥ 31/32 · POS_LIMIT`, concentration tail `≤ 4 · 2⁻¹⁶¹`, cap tail `≤ (15/16) · 2⁻¹³⁸`, total `≤ 2⁻¹³⁸`),
we prove:
```lean
Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] ≤
  Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] +
    ENNReal.ofReal ((1 / 2 : ℝ) ^ 138)
```

Gate carry (`S = 2,881 B`): the signer accepts a trial answer `u` iff `decodeHMsgT tbl u` is `some _`, where
`tbl` is the top table. On the cap domain the table is `tblFix' sk D glo`, fixed by the structure answers
(`tbl_hOf'`, `topCanon_tblFix'`). The good / hit events count `DecPosT tbl` answers, and `card_decPosT_eq`
(GateDecPos: the position-preserving involution `gateRelabelT tbl`) gives the same counts as `DecPos`.

Carry1 (derived from the accepted 2,881 B leader's `CapReduce2899.lean` and, for the per-block rejection sets, from
the earlier accepted family's `CapReduce2899.lean`; both from the organizer's repository, Apache License 2.0): the
layer-`l` search of a path aims at the digit `canonTgt h skSeed pos l` of the canonical top node. On the cap domain
that digit is fixed by the structure answers (`canonTgt_hOf'`), so each block `(l, x)` has its own decoder
`decB' sk D glo l x` (the dense decoder at `Ext16b.tgtX (hLo' D glo) (skSeedOf sk) l x`), all of the leader's fail
mass (`failMass_decB'`). The concentration bound takes one decoder per block (`ratio_count_ge_dep`); every number
and the statements of `fiber_bound_cap32`, `prob_exists_signIdeal_ne_plain` and `trimmed_ideal_le_plain` are the
leader's.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.CapReduce

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Budgets
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
attribute [local irreducible] Security.FiniteTable.footprint Budgets.footprint Security.FiniteTable.tableDraw Budgets.tableDraw Security.FiniteTable.extend Budgets.extend
attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal M_FTS M_WOTS

/-! ### 1. Elementary `k^k ≤ 3^k * k!` and `kCap` concentration tail (`≤ 2⁻¹⁶¹`) -/

def kCap (l : Nat) : Nat := if l < 3 then nL l / 256 else 7

private theorem pow_le_three_pow_mul_factorial : ∀ k : Nat, (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_le_three_pow_mul_factorial k
    have hstep : ((k + 1 : Nat) : ℝ) ^ (k + 1) ≤ (3 : ℝ) * ((k + 1 : Nat) : ℝ) * (k : ℝ) ^ k := by
      cases k with
      | zero => norm_num
      | succ m =>
        have hm : (0 : ℝ) < (m + 1 : Nat) := by positivity
        have h1 : ((m + 1 + 1 : Nat) : ℝ) / ((m + 1 : Nat) : ℝ) = 1 + 1 / ((m + 1 : Nat) : ℝ) := by
          push_cast; field_simp
        have hexp : (1 + 1 / ((m + 1 : Nat) : ℝ)) ^ (m + 1) ≤ Real.exp 1 := by
          calc (1 + 1 / ((m + 1 : Nat) : ℝ)) ^ (m + 1)
              ≤ (Real.exp (1 / ((m + 1 : Nat) : ℝ))) ^ (m + 1) :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((m + 1 : Nat) : ℝ))]) _
            _ = Real.exp (((m + 1 : Nat) : ℝ) * (1 / ((m + 1 : Nat) : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by congr 1; field_simp
        have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have hrat : (((m + 1 + 1 : Nat) : ℝ) / ((m + 1 : Nat) : ℝ)) ^ (m + 1) ≤ 3 := by
          rw [h1]; exact hexp.trans he3
        rw [div_pow, div_le_iff₀ (pow_pos hm _)] at hrat
        rw [pow_succ']
        have := mul_le_mul_of_nonneg_left hrat (show (0 : ℝ) ≤ ((m + 1 + 1 : Nat) : ℝ) by positivity)
        linarith
    calc ((k + 1 : Nat) : ℝ) ^ (k + 1)
        ≤ 3 * ((k + 1 : Nat) : ℝ) * (k : ℝ) ^ k := hstep
      _ ≤ 3 * ((k + 1 : Nat) : ℝ) * ((3 : ℝ) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (3 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; ring

theorem choose_div256_le (n : Nat) (h256 : n = 256 * (n / 256)) :
    (n.choose (n / 256) : ℝ) ≤ (2 : ℝ) ^ (10 * (n / 256)) := by
  set k := n / 256 with hk
  have h1 : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : n.choose k * k.factorial ≤ n ^ k := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact_mod_cast hnat
  have hst := pow_le_three_pow_mul_factorial k
  have h2 : (n.choose k : ℝ) * ((k : ℝ) ^ k) ≤ (3 : ℝ) ^ k * ((n : ℝ) ^ k) := by
    calc (n.choose k : ℝ) * (k : ℝ) ^ k
        ≤ (n.choose k : ℝ) * ((3 : ℝ) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)
      _ = (3 : ℝ) ^ k * ((n.choose k : ℝ) * (k.factorial : ℝ)) := by ring
      _ ≤ (3 : ℝ) ^ k * (n : ℝ) ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)
  by_cases hk0 : k = 0
  · rw [hk0]; simp
  · have hkpos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) k
    have hn : (n : ℝ) = 256 * (k : ℝ) := by exact_mod_cast h256
    rw [hn, mul_pow] at h2
    have h3 : (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (768 : ℝ) ^ k * (k : ℝ) ^ k := by
      calc (n.choose k : ℝ) * (k : ℝ) ^ k
          ≤ (3 : ℝ) ^ k * ((256 : ℝ) ^ k * (k : ℝ) ^ k) := h2
        _ = ((3 : ℝ) * 256) ^ k * (k : ℝ) ^ k := by rw [mul_pow]; ring
        _ = (768 : ℝ) ^ k * (k : ℝ) ^ k := by norm_num
    have h4 : (n.choose k : ℝ) ≤ (768 : ℝ) ^ k := le_of_mul_le_mul_right h3 hkpos
    calc (n.choose k : ℝ) ≤ (768 : ℝ) ^ k := h4
      _ ≤ (1024 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = ((2 : ℝ) ^ 10) ^ k := by norm_num
      _ = (2 : ℝ) ^ (10 * k) := by rw [← pow_mul]

theorem nL_dvd256 {l : Nat} (hl : l < 3) : nL l = 256 * (nL l / 256) ∧ 1672 ≤ nL l / 256 := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

theorem nL_three_eq : nL 3 = 418 := by decide

theorem choose_418_7_le : Nat.choose 418 7 ≤ 2 ^ 49 := by
  have h1 : Nat.choose 418 7 * Nat.factorial 7 ≤ 418 ^ 7 := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow 418 7
  have h2 : (418 : Nat) ^ 7 ≤ 2 ^ 49 * Nat.factorial 7 := by decide
  exact Nat.le_of_mul_le_mul_right (h1.trans h2) (Nat.factorial_pos 7)

theorem conc_tail32 {l : Nat} (hl : l < D_LAYERS) :
    ((nL l).choose (kCap l) : ENNReal) * failMass (decodeHWots l) ^ (kCap l * htMaxCtr l) ≤
      ENNReal.ofReal ((1 / 2) ^ 161) := by
  rw [failMass_decodeHWots_eq, mul_comm (kCap l), pow_mul, ← ENNReal.ofReal_pow (fmR_nonneg l),
    ← ENNReal.ofReal_pow (pow_nonneg (fmR_nonneg l) _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hR : fmR l ^ htMaxCtr l ≤ (1 / 2) ^ 30 := by
    have := ht_range_fail l hl; unfold PR_BITS at this; exact this
  by_cases hl3 : l < 3
  · obtain ⟨h256, h1672⟩ := nL_dvd256 hl3
    have hkEq : kCap l = nL l / 256 := if_pos hl3
    rw [hkEq]
    set k := nL l / 256 with hk
    have hch := choose_div256_le (nL l) h256
    have hk9 : 9 ≤ k := le_trans (by decide : 9 ≤ 1672) h1672
    calc ((nL l).choose k : ℝ) * (fmR l ^ htMaxCtr l) ^ k
        ≤ (2 : ℝ) ^ (10 * k) * ((1 / 2) ^ 30) ^ k :=
          mul_le_mul hch (pow_le_pow_left₀ (pow_nonneg (fmR_nonneg l) _) hR k)
            (pow_nonneg (pow_nonneg (fmR_nonneg l) _) _) (by positivity)
      _ = ((1 / 2 : ℝ) ^ 20) ^ k := by rw [pow_mul, ← mul_pow]; norm_num
      _ ≤ ((1 / 2 : ℝ) ^ 20) ^ 9 := pow_le_pow_of_le_one (by positivity) (by norm_num) hk9
      _ = (1 / 2 : ℝ) ^ 180 := by rw [← pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ 161 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by decide)
  · have hlEq : l = 3 := by unfold D_LAYERS at hl; omega
    subst hlEq
    have hkEq : kCap 3 = 7 := by unfold kCap; decide
    rw [hkEq, nL_three_eq]
    have hch : ((Nat.choose 418 7 : Nat) : ℝ) ≤ (2 : ℝ) ^ 49 := by exact_mod_cast choose_418_7_le
    calc ((Nat.choose 418 7 : Nat) : ℝ) * (fmR 3 ^ htMaxCtr 3) ^ 7
        ≤ (2 : ℝ) ^ 49 * ((1 / 2) ^ 30) ^ 7 :=
          mul_le_mul hch (pow_le_pow_left₀ (pow_nonneg (fmR_nonneg 3) _) hR 7)
            (pow_nonneg (pow_nonneg (fmR_nonneg 3) _) _) (by positivity)
      _ = (1 / 2 : ℝ) ^ 161 := by norm_num

/-! ### 2. Tight cap certificate at `good ≥ 31/32 · POS_LIMIT` (`≤ (15/16) · 2⁻¹³⁸`, total `≤ 2⁻¹³⁸`) -/

theorem cap_num32 : Ncap 15 0 * 16 * 2 ^ 394 ≤ 15 * (POS_LIMIT - POS_LIMIT / 32) ^ 15 := by
  unfold POS_LIMIT HT_INST
  decide +kernel

theorem cap_tail32 :
    (2 : ENNReal) ^ 256 * ((((POS_LIMIT - POS_LIMIT / 32 : Nat) : ENNReal))⁻¹ ^ (REJ_CAP + 1) *
      (Ncap (REJ_CAP + 1) 0 : ENNReal)) ≤ ENNReal.ofReal ((15 / 16 : ℝ) * (1 / 2) ^ 138) := by
  have hN := cap_num32
  have hR : ENNReal.ofReal ((15 / 16 : ℝ) * (1 / 2) ^ 138) =
      (15 : ENNReal) / (16 * (2 : ENNReal) ^ 138) := by
    rw [show (15 / 16 : ℝ) * (1 / 2) ^ 138 = 15 / (16 * 2 ^ 138) by rw [one_div, inv_pow]; ring]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have hNe : ((Ncap 15 0 * 16 * 2 ^ 394 : Nat) : ENNReal) ≤
      ((15 * (POS_LIMIT - POS_LIMIT / 32) ^ 15 : Nat) : ENNReal) := by
    exact_mod_cast hN
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hNe
  generalize ((POS_LIMIT - POS_LIMIT / 32 : Nat) : ENNReal) = g at hNe ⊢
  rw [show REJ_CAP + 1 = 15 from rfl, ← ENNReal.inv_pow, hR]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
    (Or.inl (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)))]
  generalize (Ncap 15 0 : ENNReal) = N at hNe ⊢
  calc (2 : ENNReal) ^ 256 * ((g ^ 15)⁻¹ * N) * (16 * 2 ^ 138)
      = N * 16 * (2 ^ 256 * 2 ^ 138) * (g ^ 15)⁻¹ := by ring
    _ = N * 16 * 2 ^ 394 * (g ^ 15)⁻¹ := by rw [← pow_add]
    _ = (N * 16 * 2 ^ 394) / g ^ 15 := by rw [div_eq_mul_inv]
    _ ≤ 15 := ENNReal.div_le_of_le_mul hNe

set_option exponentiation.threshold 2000 in
theorem total_cap_tail :
    (D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 161) + ENNReal.ofReal ((15 / 16 : ℝ) * (1 / 2) ^ 138) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 138) := by
  have h4 : (D_LAYERS : ENNReal) = ENNReal.ofReal 4 := by unfold D_LAYERS; simp
  rw [h4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-! ### 3. `signIdeal ≠ signIdealPlain` ⇒ `CapEv` -/

private theorem signTryLoop_none_of_all_bad (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (r0 : RVal) (msg : Message) :
    ∀ fuel i,
      (∀ c, i ≤ c → c < i + fuel → ∀ gd, decodeHMsgT tbl (h (wireHMsg (rAt r0 c) msg)) = some gd →
        ∃ l, l < D_LAYERS ∧ layerFails h skSeed l gd.pos.toNat) →
      evalWithAnswerFn h (signTryLoop skSeed tbl r0 msg fuel i) = none := by
  intro fuel
  induction fuel with
  | zero => intro i _; rfl
  | succ fuel ih =>
    intro i hall
    simp only [signTryLoop, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases hd : decodeHMsgT tbl (h (wireHMsg (rAt r0 i) msg)) with
    | none => exact ih (i + 1) (fun c h1 h2 => hall c (by omega) (by omega))
    | some gd =>
      simp only [evalWithAnswerFn_bind]
      rw [evalWithAnswerFn_signHtLoopG_gd h skSeed tbl htbl (layerTgt tbl gd.pos.toNat) gd,
        layerTgt_canon htbl gd.pos.isLt]
      obtain ⟨l, hl, hf⟩ := hall i le_rfl (by omega) gd hd
      have hcanon := evalWithAnswerFn_signHtLoopE_canon h skSeed gd.pos.toNat D_LAYERS gd.pos.toNat
        (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] [] le_rfl
        (by simp [htBitOffset]) (fun _ => by
          simp only [Nat.sub_self, canonCur, ↓reduceIte]
          exact (evalWithAnswerFn_bgsSignFtsM_spec h skSeed gd).1)
      cases he : evalWithAnswerFn h (signHtLoopE skSeed (canonTgt h skSeed gd.pos.toNat) D_LAYERS gd.pos.toNat
          (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) with
      | inl l' =>
        have hht : evalWithAnswerFn h (signHtLoop skSeed (canonTgt h skSeed gd.pos.toNat) D_LAYERS gd.pos.toNat
            (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) = none := by
          rw [← signHtLoopE_map, evalWithAnswerFn_map, he]; rfl
        rw [hht]
        exact ih (i + 1) (fun c h1 h2 => hall c (by omega) (by omega))
      | inr res =>
        rw [he] at hcanon
        exact absurd hf (hcanon l (by omega) hl)

theorem signIdealPlain_none_of_all_bad (h : Hash) (sk : SecretKey) (msg : Message)
    (hall : ∀ c, c < M_FTS → ∀ gd,
      decodeHMsgT (evalWithAnswerFn h (topTableM (skSeedOf sk)))
        (h (wireHMsg (rAt (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) c) msg)) = some gd →
      ∃ l, l < D_LAYERS ∧ layerFails h (skSeedOf sk) l gd.pos.toNat) :
    evalWithAnswerFn h (signIdealPlain (sk, msg)) = none := by
  unfold signIdealPlain
  dsimp only
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rw [signTryLoop_none_of_all_bad h (skSeedOf sk) _ (topTable_canon h (skSeedOf sk)) _ msg M_FTS 0
    (fun c _ hc => hall c (by omega))]
  rfl

/-- A failed capped `signIdeal` has a failed trial loop (gate carry: the loop runs on the top table). -/
private theorem signIdeal_loopT_none (h : Hash) (sk' : SecretKey) (msg : Message)
    (hn : evalWithAnswerFn h (signIdeal (sk', msg)) = none) :
    evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk') (evalWithAnswerFn h (topTableM (skSeedOf sk')))
      (rOfAns (h (wirePrfMsg (skPrfOf sk') msg))) msg M_FTS 0 MemoPR.empty 0) = none := by
  unfold signIdeal at hn
  dsimp only at hn
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hn
  cases hr : evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk') (evalWithAnswerFn h (topTableM (skSeedOf sk')))
      (rOfAns (h (wirePrfMsg (skPrfOf sk') msg))) msg M_FTS 0 MemoPR.empty 0) with
  | none => rfl
  | some res =>
    rw [hr] at hn
    rcases res with ⟨r, fts, s1s, oths, auths, ctrsHt⟩
    simp at hn

/-! ### 4. Pointwise agreement of `gameTrimmedWithSk` -/

private theorem interactTrimmed_query' {α : Type} (programs : Programs bgs4Sizes) (sk : SecretKey)
    (q : (World + SigningSpec bgs4Sizes).Domain)
    (k : (World + SigningSpec bgs4Sizes).Range q → OracleComp (World + SigningSpec bgs4Sizes) α)
    (rem srem : Nat) (log : SigningLog bgs4Sizes) :
    interactTrimmed programs sk
        ((liftM ((World + SigningSpec bgs4Sizes).query q) :
            OracleComp (World + SigningSpec bgs4Sizes) ((World + SigningSpec bgs4Sizes).Range q)) >>= k)
        rem srem log =
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            interactTrimmed programs sk (k x) rem srem log
      | .inl (.inr hq) =>
          if rem = 0 then pure none
          else (liftM (World.query (.inr hq)) : OracleComp World _) >>= fun ans =>
            interactTrimmed programs sk (k ans) (rem - 1) srem log
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure none
          else liftM (programs .sign (sk, msg)) >>= fun ans =>
            interactTrimmed programs sk (k ans) (rem - 1) (srem - 1) (log ++ [⟨msg, ans⟩]) := by
  cases q with
  | inl wq => cases wq <;> rfl
  | inr msg => rfl

private theorem simulateQ_fixed_lift_hash {β : Type} (h : Hash) (p : OracleComp HashSpec β) :
    simulateQ (fixed h) (liftM p : OracleComp World β) = pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    simp only [liftM_bind, simulateQ_bind, evalWithAnswerFn_bind]
    change (pure (h q) >>= fun x => simulateQ (fixed h) (liftM (k x) : OracleComp World β)) =
      pure (evalWithAnswerFn h (k (h q)))
    rw [pure_bind]
    exact ih (h q)

theorem interactTrimmed_eq_of_sign_agree {α : Type} (p1 p2 : Programs bgs4Sizes) (h : Hash) (sk : SecretKey)
    (hagree : ∀ msg, evalWithAnswerFn h (p1 .sign (sk, msg)) = evalWithAnswerFn h (p2 .sign (sk, msg)))
    (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem log,
      simulateQ (fixed h) (interactTrimmed p1 sk p rem srem log) =
        simulateQ (fixed h) (interactTrimmed p2 sk p rem srem log) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem log; rfl
  | query_bind q k ih =>
    intro rem srem log
    rw [interactTrimmed_query', interactTrimmed_query']
    rcases q with (coin | hq) | msg <;> dsimp only
    · simp only [simulateQ_bind, simulateQ_spec_query]
      congr 1; funext x; exact ih x rem srem log
    · split_ifs with h0
      · rfl
      · simp only [simulateQ_bind, simulateQ_spec_query]; exact ih _ (rem - 1) srem log
    · split_ifs with h0
      · rfl
      · simp only [simulateQ_bind, simulateQ_fixed_lift_hash, pure_bind]
        rw [hagree msg]
        exact ih _ (rem - 1) (srem - 1) _

theorem gameTrimmedWithSk_eq_of_sign_agree (p1 p2 : Programs bgs4Sizes) (h : Hash) (Q : Nat)
    (adv : Adversary bgs4Sizes) (sk : SecretKey)
    (hkg : p1 .keygen sk = p2 .keygen sk)
    (hvf : p1 .verify = p2 .verify)
    (hagree : ∀ msg, evalWithAnswerFn h (p1 .sign (sk, msg)) = evalWithAnswerFn h (p2 .sign (sk, msg))) :
    simulateQ (fixed h) (gameTrimmedWithSk p1 Q adv sk) =
      simulateQ (fixed h) (gameTrimmedWithSk p2 Q adv sk) := by
  unfold gameTrimmedWithSk
  rw [hkg]
  simp only [simulateQ_bind]
  congr 1; funext x
  rcases x with _ | pk
  · rfl
  · simp only [simulateQ_bind]
    rw [interactTrimmed_eq_of_sign_agree p1 p2 h sk hagree]
    congr 1; funext res
    rcases res with _ | ⟨_ | forgery, log, remAfter⟩
    · rfl
    · rfl
    · dsimp only; unfold verifyTrimmed; rw [hvf]


/-! ### 5. `ConcBad32` fiber bound on any domain `D ⊇ Q_fts ∪ Q_ht` and `trimmed_ideal_le_plain` -/

section CapDomain
variable (sk : SecretKey) (D : Finset Query)

noncomputable def Dlo' : Finset Query := D.filter (fun q => queryTag q < 3)
noncomputable def Dhi' : Finset Query := D.filter (fun q => ¬ queryTag q < 3)
noncomputable def Dm' : Finset Query := (Dhi' D).filter (fun q => queryTag q = TAG_H_MSG)
noncomputable def Dw' : Finset Query := (Dhi' D).filter (fun q => ¬ queryTag q = TAG_H_MSG)

noncomputable def splitD' : (D → BitVec 256) ≃ (Dlo' D → BitVec 256) × (Dhi' D → BitVec 256) where
  toFun g := (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩, fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
  invFun p q :=
    if h : queryTag q.1 < 3 then p.1 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    else p.2 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
  left_inv g := by funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨glo, ghi⟩
    apply Prod.ext
    · funext ⟨q, hq⟩; dsimp only; rw [dif_pos (Finset.mem_filter.mp hq).2]
    · funext ⟨q, hq⟩; dsimp only; rw [dif_neg (Finset.mem_filter.mp hq).2]

noncomputable def splitH' : (Dhi' D → BitVec 256) ≃ (Dm' D → BitVec 256) × (Dw' D → BitVec 256) where
  toFun g := (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩, fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
  invFun p q :=
    if h : queryTag q.1 = TAG_H_MSG then p.1 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    else p.2 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
  left_inv g := by funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨gm, gw⟩
    apply Prod.ext
    · funext ⟨q, hq⟩; dsimp only; rw [dif_pos (Finset.mem_filter.mp hq).2]
    · funext ⟨q, hq⟩; dsimp only; rw [dif_neg (Finset.mem_filter.mp hq).2]

noncomputable def hOf' (glo : Dlo' D → BitVec 256) (gm : Dm' D → BitVec 256) (gw : Dw' D → BitVec 256) : Hash :=
  Security.FiniteTable.extend D ∅ ((splitD' D).symm (glo, (splitH' D).symm (gm, gw)))

theorem hOf'_lo (glo gm gw) (q : Query) (hq : q ∈ Dlo' D) : hOf' D glo gm gw q = glo ⟨q, hq⟩ := by
  have hD : q ∈ D := (Finset.mem_filter.mp hq).1
  have ht : queryTag q < 3 := (Finset.mem_filter.mp hq).2
  unfold hOf' Security.FiniteTable.extend; simp only [hD, ↓reduceDIte, splitD', Equiv.coe_fn_symm_mk, ht]; rfl

theorem hOf'_m (glo gm gw) (q : Query) (hq : q ∈ Dm' D) : hOf' D glo gm gw q = gm ⟨q, hq⟩ := by
  have hH : q ∈ Dhi' D := (Finset.mem_filter.mp hq).1
  have hD : q ∈ D := (Finset.mem_filter.mp hH).1
  have ht : ¬ queryTag q < 3 := (Finset.mem_filter.mp hH).2
  have hm : queryTag q = TAG_H_MSG := (Finset.mem_filter.mp hq).2
  unfold hOf' Security.FiniteTable.extend
  simp only [hD, ↓reduceDIte, splitD', splitH', Equiv.coe_fn_symm_mk, hm, show ¬ TAG_H_MSG < 3 by decide]; rfl

theorem hOf'_w (glo gm gw) (q : Query) (hq : q ∈ Dw' D) : hOf' D glo gm gw q = gw ⟨q, hq⟩ := by
  have hH : q ∈ Dhi' D := (Finset.mem_filter.mp hq).1
  have hD : q ∈ D := (Finset.mem_filter.mp hH).1
  have ht : ¬ queryTag q < 3 := (Finset.mem_filter.mp hH).2
  have hm : ¬ queryTag q = TAG_H_MSG := (Finset.mem_filter.mp hq).2
  unfold hOf' Security.FiniteTable.extend
  simp only [hD, ↓reduceDIte, splitD', splitH', Equiv.coe_fn_symm_mk, ht, hm]; rfl

theorem hOf'_out (glo gm gw) (q : Query) (hq : q ∉ D) : hOf' D glo gm gw q = 0 := by
  unfold hOf' Security.FiniteTable.extend; simp [hq]; rfl

theorem layerFails_hOf'_m (glo gm gm' gw) {l pos : Nat} (hpos : pos < POS_LIMIT) :
    layerFails (hOf' D glo gm gw) (skSeedOf sk) l pos ↔ layerFails (hOf' D glo gm' gw) (skSeedOf sk) l pos := by
  refine layerFails_congr_hash (fun q hq => ?_) _ hpos
  by_cases hD : q ∈ D
  · by_cases hlo : queryTag q < 3
    · rw [hOf'_lo D glo gm gw q (Finset.mem_filter.mpr ⟨hD, hlo⟩),
          hOf'_lo D glo gm' gw q (Finset.mem_filter.mpr ⟨hD, hlo⟩)]
    · have hH : q ∈ Dhi' D := Finset.mem_filter.mpr ⟨hD, hlo⟩
      rw [hOf'_w D glo gm gw q (Finset.mem_filter.mpr ⟨hH, hq⟩),
          hOf'_w D glo gm' gw q (Finset.mem_filter.mpr ⟨hH, hq⟩)]
  · rw [hOf'_out D glo gm gw q hD, hOf'_out D glo gm' gw q hD]

noncomputable def hLo' (glo : Dlo' D → BitVec 256) : Hash := fun q => if h : q ∈ Dlo' D then glo ⟨q, h⟩ else 0

theorem hOf'_tag_lt3 (glo gm gw) (q : Query) (hq : queryTag q < 3) : hOf' D glo gm gw q = hLo' D glo q := by
  by_cases hD : q ∈ D
  · have hlo : q ∈ Dlo' D := Finset.mem_filter.mpr ⟨hD, hq⟩
    rw [hOf'_lo D glo gm gw q hlo]; simp [hLo', hlo]
  · have hlo : q ∉ Dlo' D := fun h => hD (Finset.mem_filter.mp h).1
    rw [hOf'_out D glo gm gw q hD]; simp [hLo', hlo]

noncomputable def chFix' (glo : Dlo' D → BitVec 256) (l pos : Nat) : Node × Node :=
  canonCur (hLo' D glo) (skSeedOf sk) l pos

theorem canonCur_hOf' (glo gm gw) {l pos : Nat} (hpos : pos < POS_LIMIT) :
    canonCur (hOf' D glo gm gw) (skSeedOf sk) l pos = chFix' sk D glo l pos :=
  canonCur_congr (fun q hq => hOf'_tag_lt3 D glo gm gw q (by omega)) _ hpos

/-- Gate carry: the top table on the cap domain, fixed by the structure answers (`topTableM` asks circuit / `PRF`
    queries only). -/
noncomputable def tblFix' (glo : Dlo' D → BitVec 256) : Nat → Nat → BitVec 256 :=
  evalWithAnswerFn (hLo' D glo) (topTableM (skSeedOf sk))

theorem tbl_hOf' (glo gm gw) :
    evalWithAnswerFn (hOf' D glo gm gw) (topTableM (skSeedOf sk)) = tblFix' sk D glo :=
  evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_topTableM _) (fun q hq => hOf'_tag_lt3 D glo gm gw q (by omega))

theorem topCanon_tblFix' (glo gm gw) : TopCanon (hOf' D glo gm gw) (skSeedOf sk) (tblFix' sk D glo) := by
  rw [← tbl_hOf' sk D glo gm gw]; exact topTable_canon _ _

/-- Carry1: the canonical target digits are fixed by the structure answers. -/
theorem canonTgt_hOf' (glo gm gw) (pos : Nat) :
    canonTgt (hOf' D glo gm gw) (skSeedOf sk) pos = canonTgt (hLo' D glo) (skSeedOf sk) pos :=
  Ext2899.Ext16b.canonTgt_congr (fun q hq => hOf'_tag_lt3 D glo gm gw q (lt3_of_t01 hq)) _ pos

/-- Carry1: the block decoder of the layer-`l` block `x` on the cap domain: the dense decoder aimed at the block's
    target digit `Ext16b.tgtX (hLo' D glo) (skSeedOf sk) l x` (fixed by the structure answers; it depends on the
    block through the top address bit only). -/
noncomputable def decB' (glo : Dlo' D → BitVec 256) (l x : Nat) : BitVec 256 → Option WotsDigits :=
  Carry1.decodeTargetC l (Ext2899.Ext16b.tgtX (hLo' D glo) (skSeedOf sk) l x)

/-- Carry1: every block decoder rejects exactly as often as the leader's decoder (`474 · N_HTX l · 2^120` accepted
    answers under any target digit). -/
theorem failMass_decB' (glo : Dlo' D → BitVec 256) {l : Nat} (hl : l < D_LAYERS) (x : Nat) :
    failMass (decB' sk D glo l x) = failMass (decodeHWots l) :=
  failMass_decodeTargetC l _ (Ext2899.Ext16b.tgtX_lt _ _ hl x)

theorem memQB' (hHt : Q_ht ⊆ D) {l x c : Nat} (hl : l < D_LAYERS) (hx : x < nL l) (hc : c < htMaxCtr l) (ch : Node × Node) :
    wireHWots l (htTree l (x * 2 ^ htBitOffset l)) (htLeaf l (x * 2 ^ htBitOffset l)) c ch.1 ch.2 ∈ Dw' D := by
  have hD : _ ∈ D := hHt (mem_Q_ht hl (rep_lt hl hx) hc ch.1 ch.2)
  have ht := queryTag_wireHWots l (htTree l (x * 2 ^ htBitOffset l)) (htLeaf l (x * 2 ^ htBitOffset l)) c ch.1 ch.2
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD, ?_⟩, ?_⟩
  · rw [ht]; unfold TAG_H_WOTS; omega
  · rw [ht]; unfold TAG_H_WOTS TAG_H_MSG; omega

noncomputable def QB' (hHt : Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) (l x : Nat) : Finset (Dw' D) :=
  if h : l < D_LAYERS ∧ x < nL l then
    (Finset.range (htMaxCtr l)).attach.image fun c =>
      ⟨wireHWots l (htTree l (x * 2 ^ htBitOffset l)) (htLeaf l (x * 2 ^ htBitOffset l)) c.1
        (chFix' sk D glo l (x * 2 ^ htBitOffset l)).1 (chFix' sk D glo l (x * 2 ^ htBitOffset l)).2,
        memQB' D hHt h.1 h.2 (Finset.mem_range.mp c.2) _⟩
  else ∅

theorem mem_QB' (hHt : Q_ht ⊆ D) {glo : Dlo' D → BitVec 256} {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) (q : Dw' D) :
    q ∈ QB' sk D hHt glo l x ↔ ∃ c, c < htMaxCtr l ∧ q.1 = wireHWots l (htTree l (x * 2 ^ htBitOffset l))
      (htLeaf l (x * 2 ^ htBitOffset l)) c (chFix' sk D glo l (x * 2 ^ htBitOffset l)).1
      (chFix' sk D glo l (x * 2 ^ htBitOffset l)).2 := by
  unfold QB'
  rw [dif_pos ⟨hl, hx⟩, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, hc⟩, _, rfl⟩; exact ⟨c, Finset.mem_range.mp hc, rfl⟩
  · rintro ⟨c, hc, hq⟩; exact ⟨⟨c, Finset.mem_range.mpr hc⟩, Finset.mem_attach _ _, Subtype.ext hq.symm⟩

theorem QB'_card (hHt : Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    (QB' sk D hHt glo l x).card = htMaxCtr l := by
  unfold QB'
  rw [dif_pos ⟨hl, hx⟩, Finset.card_image_of_injective _ ?_]
  · simp
  · rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq
    have hq := congrArg Subtype.val heq; dsimp only at hq
    have hl16 : l < 16 := lt_of_lt_of_le hl (by unfold D_LAYERS; decide)
    have hp := pos_lt_pow37 (rep_lt hl hx)
    exact Subtype.ext (wireHWots_inj hl16 hl16 (htTree_lt hp) (htTree_lt hp) (htLeaf_lt hl) (htLeaf_lt hl)
      (lt_trans (Finset.mem_range.mp hc1) (htMaxCtr_lt_pow24 l))
      (lt_trans (Finset.mem_range.mp hc2) (htMaxCtr_lt_pow24 l)) hq).2.2.2.1

theorem QB'_disj (hHt : Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) {l : Nat} (hl : l < D_LAYERS) :
    ∀ x y, x < nL l → y < nL l → x ≠ y → Disjoint (QB' sk D hHt glo l x) (QB' sk D hHt glo l y) := by
  intro x y hx hy hxy
  rw [Finset.disjoint_left]; intro q hqx hqy
  obtain ⟨c1, hc1, h1⟩ := (mem_QB' sk D hHt hl hx q).mp hqx
  obtain ⟨c2, hc2, h2⟩ := (mem_QB' sk D hHt hl hy q).mp hqy
  rw [h1] at h2
  have hl16 : l < 16 := lt_of_lt_of_le hl (by unfold D_LAYERS; decide)
  have hpx := pos_lt_pow37 (rep_lt hl hx); have hpy := pos_lt_pow37 (rep_lt hl hy)
  obtain ⟨-, htt, hlf, -⟩ := wireHWots_inj hl16 hl16 (htTree_lt hpx) (htTree_lt hpy) (htLeaf_lt hl) (htLeaf_lt hl)
    (lt_trans hc1 (htMaxCtr_lt_pow24 l)) (lt_trans hc2 (htMaxCtr_lt_pow24 l)) h2
  apply hxy
  have hpre := prefix_eq_tree_leaf l (x * 2 ^ htBitOffset l)
  have hpre' := prefix_eq_tree_leaf l (y * 2 ^ htBitOffset l)
  rw [rep_div] at hpre hpre'; rw [hpre, hpre', htt, hlf]

theorem QB'_disj_all (hHt : Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) {b b' : Nat × Nat} (hb : b ∈ Blocks) (hb' : b' ∈ Blocks)
    (hne : b ≠ b') : Disjoint (QB' sk D hHt glo b.1 b.2) (QB' sk D hHt glo b'.1 b'.2) := by
  obtain ⟨l1, x1⟩ := b; obtain ⟨l2, x2⟩ := b'
  have hb1 := mem_Blocks.mp hb; have hb2 := mem_Blocks.mp hb'; dsimp only at hb1 hb2 ⊢
  rw [Finset.disjoint_left]; intro q h1 h2
  obtain ⟨c1, hc1, e1⟩ := (mem_QB' sk D hHt hb1.1 hb1.2 q).mp h1
  obtain ⟨c2, hc2, e2⟩ := (mem_QB' sk D hHt hb2.1 hb2.2 q).mp h2
  rw [e1] at e2
  have hl16 : l1 < 16 := lt_of_lt_of_le hb1.1 (by unfold D_LAYERS; decide)
  have hl16' : l2 < 16 := lt_of_lt_of_le hb2.1 (by unfold D_LAYERS; decide)
  have hpx := pos_lt_pow37 (rep_lt hb1.1 hb1.2); have hpy := pos_lt_pow37 (rep_lt hb2.1 hb2.2)
  obtain ⟨hll, htt, hlf, -⟩ := wireHWots_inj hl16 hl16' (htTree_lt hpx) (htTree_lt hpy) (htLeaf_lt hb1.1)
    (htLeaf_lt hb2.1) (lt_trans hc1 (htMaxCtr_lt_pow24 _)) (lt_trans hc2 (htMaxCtr_lt_pow24 _)) e2
  subst hll; apply hne
  have hpre := prefix_eq_tree_leaf l1 (x1 * 2 ^ htBitOffset l1)
  have hpre' := prefix_eq_tree_leaf l1 (x2 * 2 ^ htBitOffset l1)
  rw [rep_div] at hpre hpre'; rw [hpre, hpre', htt, hlf]

theorem layerFails_iff_QB' (hHt : Q_ht ⊆ D) (glo gm gw) {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    layerFails (hOf' D glo gm gw) (skSeedOf sk) l (x * 2 ^ htBitOffset l) ↔
      ∀ q ∈ QB' sk D hHt glo l x, decB' sk D glo l x (gw q) = none := by
  rw [layerFails_iff, canonCur_hOf' sk D glo gm gw (rep_lt hl hx), canonTgt_hOf' sk D glo gm gw]
  constructor
  · intro hall q hq
    obtain ⟨c, hc, hqc⟩ := (mem_QB' sk D hHt hl hx q).mp hq
    rw [← hOf'_w D glo gm gw q.1 q.2, hqc]; exact hall c hc
  · intro hall c hc
    have hm := memQB' D hHt hl hx hc (chFix' sk D glo l (x * 2 ^ htBitOffset l))
    rw [hOf'_w D glo gm gw _ hm]
    exact hall ⟨_, hm⟩ ((mem_QB' sk D hHt hl hx _).mpr ⟨c, hc, rfl⟩)

noncomputable def badSet' (hHt : Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) (gw : Dw' D → BitVec 256) (l : Nat) : Finset Nat :=
  (Finset.range (nL l)).filter (fun x => ∀ q ∈ QB' sk D hHt glo l x, decB' sk D glo l x (gw q) = none)

def ConcBad32' (hHt : Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) (gw : Dw' D → BitVec 256) : Prop :=
  ∃ l, l < D_LAYERS ∧ kCap l ≤ (badSet' sk D hHt glo gw l).card

open Classical in
theorem badPos'_card_le (hHt : Q_ht ⊆ D) (glo gm gw) (hE : ¬ ConcBad32' sk D hHt glo gw) :
    ((Finset.range POS_LIMIT).filter
      (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf' D glo gm gw) (skSeedOf sk) l pos)).card ≤ POS_LIMIT / 32 := by
  have hlayer : ∀ l, l < D_LAYERS →
      ((Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf' D glo gm gw) (skSeedOf sk) l pos)).card ≤
        kCap l * 2 ^ htBitOffset l := by
    intro l hl
    have hsub : (Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf' D glo gm gw) (skSeedOf sk) l pos) ⊆
        (badSet' sk D hHt glo gw l).biUnion
          (fun x => (Finset.range POS_LIMIT).filter (fun pos => pos / 2 ^ htBitOffset l = x)) := by
      intro pos hp; rw [Finset.mem_filter, Finset.mem_range] at hp; rw [Finset.mem_biUnion]
      have hx : pos / 2 ^ htBitOffset l < nL l := by
        have h := nL_mul hl; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, h]; exact hp.1)
      refine ⟨pos / 2 ^ htBitOffset l, ?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, rfl⟩⟩
      unfold badSet'; rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr hx, (layerFails_iff_QB' sk D hHt glo gm gw hl hx).mp ?_⟩
      refine (layerFails_congr _ _ hl ?_).mp hp.2; rw [rep_div]
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _
      (fun x _ => card_prefix_class_le POS_LIMIT (htBitOffset l) x))
    have hlt : (badSet' sk D hHt glo gw l).card < kCap l := by by_contra hc; exact hE ⟨l, hl, by omega⟩
    calc _ ≤ (badSet' sk D hHt glo gw l).card * 2 ^ htBitOffset l := hcard
      _ ≤ kCap l * 2 ^ htBitOffset l := Nat.mul_le_mul_right _ hlt.le
  have hsub : (Finset.range POS_LIMIT).filter
      (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf' D glo gm gw) (skSeedOf sk) l pos) ⊆
      (Finset.range D_LAYERS).biUnion
        (fun l => (Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf' D glo gm gw) (skSeedOf sk) l pos)) := by
    intro pos hp; rw [Finset.mem_filter] at hp; obtain ⟨l, hl, hf⟩ := hp.2
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hl, Finset.mem_filter.mpr ⟨hp.1, hf⟩⟩
  have hsum : ∑ l ∈ Finset.range D_LAYERS, kCap l * 2 ^ htBitOffset l ≤ POS_LIMIT / 32 := by
    unfold D_LAYERS kCap nL POS_LIMIT HT_INST htBitOffset
    decide
  calc _ ≤ ((Finset.range D_LAYERS).biUnion
          (fun l => (Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf' D glo gm gw) (skSeedOf sk) l pos))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ l ∈ Finset.range D_LAYERS,
          ((Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf' D glo gm gw) (skSeedOf sk) l pos)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ l ∈ Finset.range D_LAYERS, kCap l * 2 ^ htBitOffset l :=
        Finset.sum_le_sum fun l hl => hlayer l (Finset.mem_range.mp hl)
    _ ≤ POS_LIMIT / 32 := hsum

noncomputable def rFix' (glo : Dlo' D → BitVec 256) (msg : Message) : RVal :=
  rOfAns (hLo' D glo (wirePrfMsg (skPrfOf sk) msg))

theorem memDm' (hFts : Q_fts ⊆ D) (glo : Dlo' D → BitVec 256) (msg : Message) {c : Nat} (hc : c < M_FTS) :
    wireHMsg (rAt (rFix' sk D glo msg) c) msg ∈ Dm' D := by
  have hD : wireHMsg (rAt (rFix' sk D glo msg) c) msg ∈ D := hFts (mem_Q_fts hc _ msg)
  have ht := queryTag_wireHMsg (rAt (rFix' sk D glo msg) c) msg
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD, by rw [ht]; unfold TAG_H_MSG; omega⟩, ht⟩

def goodPos' (glo : Dlo' D → BitVec 256) (gw : Dw' D → BitVec 256) (pos : Nat) : Prop :=
  ∀ l, l < D_LAYERS → ¬ layerFails (hOf' D glo (fun _ => 0) gw) (skSeedOf sk) l pos

def hitPos' (glo : Dlo' D → BitVec 256) (gw : Dw' D → BitVec 256) (b : Nat × Nat) (pos : Nat) : Prop :=
  pos / 2 ^ htBitOffset b.1 = b.2 ∧ layerFails (hOf' D glo (fun _ => 0) gw) (skSeedOf sk) b.1 pos

def blockBad' (hHt : Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) (gw : Dw' D → BitVec 256) (b : Nat × Nat) : Prop :=
  ∀ q ∈ QB' sk D hHt glo b.1 b.2, decB' sk D glo b.1 b.2 (gw q) = none

open Classical in
theorem good'_card_ge (hHt : Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) (gw : Dw' D → BitVec 256) (hE : ¬ ConcBad32' sk D hHt glo gw) :
    POS_LIMIT - POS_LIMIT / 32 ≤ ((Finset.range POS_LIMIT).filter (goodPos' sk D glo gw)).card := by
  have hc := badPos'_card_le sk D hHt glo (fun _ => 0) gw hE
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range POS_LIMIT) (goodPos' sk D glo gw)
  have heq : (Finset.range POS_LIMIT).filter (fun pos => ¬ goodPos' sk D glo gw pos) =
      (Finset.range POS_LIMIT).filter
        (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf' D glo (fun _ => 0) gw) (skSeedOf sk) l pos) := by
    ext pos; simp only [Finset.mem_filter, goodPos', not_forall, not_not, exists_prop]
  rw [heq, Finset.card_range] at hsplit; omega

open Classical in
theorem card_good'_ne_zero (hHt : Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) (gw : Dw' D → BitVec 256) (hE : ¬ ConcBad32' sk D hHt glo gw) :
    Fintype.card {u : BitVec 256 // DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw) u} ≠ 0 := by
  rw [card_decPosT_eq (tblFix' sk D glo) (goodPos' sk D glo gw) (DecPos (goodPos' sk D glo gw)) (fun _ => Iff.rfl)]
  have h : Fintype.card {u : BitVec 256 // DecPos (goodPos' sk D glo gw) u} =
      HMSG_MULT * ((2 ^ 51 * BGS_NP ^ 8) * ((Finset.range POS_LIMIT).filter (goodPos' sk D glo gw)).card) := by
    exact_mod_cast card_decode_pos (goodPos' sk D glo gw)
  rw [h]
  have hg := good'_card_ge sk D hHt glo gw hE
  have hpos : 0 < POS_LIMIT - POS_LIMIT / 32 := by unfold POS_LIMIT HT_INST; norm_num
  have hM : 0 < HMSG_MULT := by unfold HMSG_MULT T_GATE BGS_Q5 BGS_Q4 BGS_NP; norm_num
  have hC : 0 < 2 ^ 51 * BGS_NP ^ 8 := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by unfold BGS_NP; norm_num) _)
  exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos hM (Nat.mul_pos hC (lt_of_lt_of_le hpos hg)))

open Classical in
theorem rr'_le (hHt : Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) (gw : Dw' D → BitVec 256) (hE : ¬ ConcBad32' sk D hHt glo gw)
    (b : Nat × Nat) (hb : b ∈ Blocks) :
    (Fintype.card {u : BitVec 256 // DecPosT (tblFix' sk D glo) (hitPos' sk D glo gw b) u} : ENNReal) /
        (Fintype.card {u : BitVec 256 // DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw) u} : ENNReal) ≤
      (if blockBad' sk D hHt glo gw b then (bw b : ENNReal) else 0) * ((POS_LIMIT - POS_LIMIT / 32 : Nat) : ENNReal)⁻¹ := by
  have hb' := mem_Blocks.mp hb
  rw [card_decPosT_eq (tblFix' sk D glo) (hitPos' sk D glo gw b) (DecPos (hitPos' sk D glo gw b)) (fun _ => Iff.rfl),
    card_decPosT_eq (tblFix' sk D glo) (goodPos' sk D glo gw) (DecPos (goodPos' sk D glo gw)) (fun _ => Iff.rfl)]
  rw [card_decode_pos, card_decode_pos, ← mul_assoc, ← mul_assoc]
  have hC0 : (HMSG_MULT : ENNReal) * ((2 ^ 51 * BGS_NP ^ 8 : Nat) : ENNReal) ≠ 0 := by
    have hM : 0 < HMSG_MULT := by unfold HMSG_MULT T_GATE BGS_Q5 BGS_Q4 BGS_NP; norm_num
    have hC : 0 < 2 ^ 51 * BGS_NP ^ 8 := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by unfold BGS_NP; norm_num) _)
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') (Nat.cast_ne_zero.mpr hC.ne')
  have hCt : (HMSG_MULT : ENNReal) * ((2 ^ 51 * BGS_NP ^ 8 : Nat) : ENNReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  rw [ENNReal.mul_div_mul_left _ _ hC0 hCt, div_eq_mul_inv]
  apply mul_le_mul'
  · split_ifs with hbad
    · have hsub : (Finset.range POS_LIMIT).filter (hitPos' sk D glo gw b) ⊆
          (Finset.range POS_LIMIT).filter (fun pos => pos / 2 ^ htBitOffset b.1 = b.2) := by
        intro pos hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
      have := (Finset.card_le_card hsub).trans (card_prefix_class_le POS_LIMIT (htBitOffset b.1) b.2)
      unfold bw; exact_mod_cast this
    · have hempty : (Finset.range POS_LIMIT).filter (hitPos' sk D glo gw b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro pos _ hhit; apply hbad
        have hx : pos / 2 ^ htBitOffset b.1 = b.2 * 2 ^ htBitOffset b.1 / 2 ^ htBitOffset b.1 := by
          rw [rep_div]; exact hhit.1
        have hrep := (layerFails_congr _ _ hb'.1 hx).mp hhit.2
        exact (layerFails_iff_QB' sk D hHt glo (fun _ => 0) gw hb'.1 hb'.2).mp hrep
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  · apply ENNReal.inv_le_inv.mpr; exact_mod_cast good'_card_ge sk D hHt glo gw hE

def BadQ' (hHt : Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) (S : Finset (Nat × Nat)) (q : Dw' D) (u : BitVec 256) : Prop :=
  ∀ b ∈ S, q ∈ QB' sk D hHt glo b.1 b.2 → decB' sk D glo b.1 b.2 u = none

open Classical in
theorem card_gw'_allBad (hHt : Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) (β : List (Nat × Nat)) (hβ : ∀ b ∈ β, b ∈ Blocks) :
    (Fintype.card {gw : Dw' D → BitVec 256 // ∀ b ∈ β, blockBad' sk D hHt glo gw b} : ENNReal) ≤
      qq ^ β.toFinset.card * Fintype.card (Dw' D → BitVec 256) := by
  have hS : ∀ b ∈ β.toFinset, b ∈ Blocks := fun b hb => hβ b (List.mem_toFinset.mp hb)
  have hsub : Fintype.card {gw : Dw' D → BitVec 256 // ∀ b ∈ β, blockBad' sk D hHt glo gw b} ≤
      Fintype.card {gw : Dw' D → BitVec 256 //
        ∀ q ∈ β.toFinset.biUnion (fun b => QB' sk D hHt glo b.1 b.2), BadQ' sk D hHt glo β.toFinset q (gw q)} := by
    apply Fintype.card_subtype_mono
    intro gw hgw q _ b hb hq; exact hgw b (List.mem_toFinset.mp hb) q hq
  have hprod : ∏ q ∈ β.toFinset.biUnion (fun b => QB' sk D hHt glo b.1 b.2),
      (Fintype.card {u : BitVec 256 // BadQ' sk D hHt glo β.toFinset q u} : ENNReal) / 2 ^ 256 ≤ qq ^ β.toFinset.card := by
    rw [Finset.prod_biUnion (fun b hb b' hb' hne => QB'_disj_all sk D hHt glo (hS b hb) (hS b' hb') hne),
      ← Finset.prod_const qq]
    apply Finset.prod_le_prod'; intro b hb; have hbB := mem_Blocks.mp (hS b hb)
    calc ∏ q ∈ QB' sk D hHt glo b.1 b.2,
            (Fintype.card {u : BitVec 256 // BadQ' sk D hHt glo β.toFinset q u} : ENNReal) / 2 ^ 256
        ≤ ∏ _q ∈ QB' sk D hHt glo b.1 b.2, failMass (decodeHWots b.1) := by
          apply Finset.prod_le_prod'; intro q hq; rw [← failMass_decB' sk D glo hbB.1 b.2, failMass_eq_card_subtype]
          apply ENNReal.div_le_div_right
          exact_mod_cast Fintype.card_subtype_mono _ _ (fun u (hu : BadQ' sk D hHt glo β.toFinset q u) => hu b hb hq)
      _ = failMass (decodeHWots b.1) ^ htMaxCtr b.1 := by rw [Finset.prod_const, QB'_card sk D hHt glo hbB.1 hbB.2]
      _ ≤ qq := fm_pow_le_qq hbB.1
  calc _ ≤ (Fintype.card {gw : Dw' D → BitVec 256 //
          ∀ q ∈ β.toFinset.biUnion (fun b => QB' sk D hHt glo b.1 b.2), BadQ' sk D hHt glo β.toFinset q (gw q)} : ENNReal) := by
        exact_mod_cast hsub
    _ = _ := card_fun_forall_dep _ (BadQ' sk D hHt glo β.toFinset)
    _ ≤ _ := by gcongr

noncomputable def qsm' (hFts : Q_fts ⊆ D) (glo : Dlo' D → BitVec 256) (msg : Message) : List (Dm' D) :=
  (List.range' 0 M_FTS).pmap
    (fun c (hc : c < M_FTS) => ⟨wireHMsg (rAt (rFix' sk D glo msg) c) msg, memDm' sk D hFts glo msg hc⟩)
    (fun c hc => by have := List.mem_range'.mp hc; omega)

theorem qsm'_nodup (hFts : Q_fts ⊆ D) (glo : Dlo' D → BitVec 256) (msg : Message) : (qsm' sk D hFts glo msg).Nodup := by
  unfold qsm'
  refine List.Nodup.pmap ?_ (List.nodup_range')
  intro a ha b hb heq
  have hq := congrArg Subtype.val heq; dsimp only at hq
  exact rAt_inj (lt_of_lt_of_le ha M_FTS_le27) (lt_of_lt_of_le hb M_FTS_le27) (wireHMsg_inj hq).1

theorem qsm'_map (hFts : Q_fts ⊆ D) (glo gm gw) (msg : Message) :
    (qsm' sk D hFts glo msg).map gm =
      (List.range' 0 M_FTS).map (fun c => hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg)) := by
  unfold qsm'; rw [List.map_pmap]
  exact pmap_eq_map_of (p := fun c => c < M_FTS) _ (fun c => hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg))
    (fun c hc => (hOf'_m D glo gm gw _ (memDm' sk D hFts glo msg hc)).symm) _ _

attribute [irreducible] qsm'

def CapEv' (hFts : Q_fts ⊆ D) (glo : Dlo' D → BitVec 256) (msg : Message) (gm : Dm' D → BitVec 256) (gw : Dw' D → BitVec 256) : Prop :=
  ∃ β ∈ Pats MemoPR.empty (REJ_CAP + 1), EB (DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw))
    (β.map (fun b => DecPosT (tblFix' sk D glo) (hitPos' sk D glo gw b))) ((qsm' sk D hFts glo msg).map gm)

theorem cap_link' (glo gm gw) (msg : Message) :
    ∀ fuel i m k, MemoSound (hOf' D glo gm gw) (skSeedOf sk) m → k ≤ REJ_CAP →
      evalWithAnswerFn (hOf' D glo gm gw)
        (signTryLoopMemo (skSeedOf sk) (tblFix' sk D glo) (rFix' sk D glo msg) msg fuel i m k) = none →
      (∀ c, i ≤ c → c < i + fuel →
        ¬ DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw) (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg))) ∨
      ∃ β ∈ Pats m (REJ_CAP + 1 - k), EB (DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw))
        (β.map (fun b => DecPosT (tblFix' sk D glo) (hitPos' sk D glo gw b)))
        ((List.range' i fuel).map (fun c => hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg))) := by
  intro fuel
  induction fuel with
  | zero => intro i m k _ _ _; left; intro c h1 h2; omega
  | succ fuel ih =>
    intro i m k hm hk hnone
    have notGood : ∀ gd,
        decodeHMsgT (tblFix' sk D glo) (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) = some gd →
        (∃ l, l < D_LAYERS ∧ layerFails (hOf' D glo gm gw) (skSeedOf sk) l gd.pos.toNat) →
        ¬ DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw)
          (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) := by
      rintro gd hd ⟨l, hl, hf⟩ ⟨gd', hd', hgood⟩
      rw [hd] at hd'; cases hd'
      exact hgood l hl ((layerFails_hOf'_m sk D glo gm (fun _ => 0) gw gd.inRange).mp hf)
    have extL : ¬ DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw)
          (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) →
        (∀ c, i + 1 ≤ c → c < i + 1 + fuel →
          ¬ DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw)
            (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg))) →
        (∀ c, i ≤ c → c < i + (fuel + 1) →
          ¬ DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw)
            (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg))) := by
      intro hnu hall c hc1 hc2
      by_cases hci : c = i
      · subst hci; exact hnu
      · exact hall c (by omega) (by omega)
    have extR : ∀ β : List (Nat × Nat), ¬ DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw)
          (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) →
        EB (DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw))
          (β.map (fun b => DecPosT (tblFix' sk D glo) (hitPos' sk D glo gw b)))
          ((List.range' (i + 1) fuel).map (fun c => hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg))) →
        EB (DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw))
          (β.map (fun b => DecPosT (tblFix' sk D glo) (hitPos' sk D glo gw b)))
          (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg) ::
            (List.range' (i + 1) fuel).map (fun c => hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg))) := by
      intro β hnu hE; cases β with | nil => trivial | cons b β => exact Or.inr ⟨hnu, hE⟩
    rw [List.range'_succ, List.map_cons]
    unfold signTryLoopMemo at hnone
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hnone
    cases hd : decodeHMsgT (tblFix' sk D glo) (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) with
    | none =>
      rw [hd] at hnone
      have hnu : ¬ DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw)
          (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) := by
        rintro ⟨gd, hgd, _⟩; rw [hd] at hgd; cases hgd
      rcases ih (i + 1) m k hm hk hnone with hall | ⟨β, hβ, hE⟩
      · exact Or.inl (extL hnu hall)
      · exact Or.inr ⟨β, hβ, extR β hnu hE⟩
    | some gd =>
      rw [hd] at hnone; dsimp only at hnone
      by_cases hsk : memoSkip m gd.pos.toNat = true
      · rw [if_pos hsk] at hnone
        have hnu := notGood gd hd (hm _ hsk)
        rcases ih (i + 1) m k hm hk hnone with hall | ⟨β, hβ, hE⟩
        · exact Or.inl (extL hnu hall)
        · exact Or.inr ⟨β, hβ, extR β hnu hE⟩
      · rw [if_neg hsk] at hnone
        simp only [evalWithAnswerFn_bind] at hnone
        rw [evalWithAnswerFn_signHtLoopEG_gd (hOf' D glo gm gw) (skSeedOf sk) (tblFix' sk D glo)
          (topCanon_tblFix' sk D glo gm gw) (layerTgt (tblFix' sk D glo) gd.pos.toNat) gd,
          layerTgt_canon (topCanon_tblFix' sk D glo gm gw) gd.pos.isLt] at hnone
        have hcanon := evalWithAnswerFn_signHtLoopE_canon (hOf' D glo gm gw) (skSeedOf sk) gd.pos.toNat
          D_LAYERS gd.pos.toNat (evalWithAnswerFn (hOf' D glo gm gw) (bgsSignFtsM (skSeedOf sk) gd)).1
          [] [] [] [] le_rfl (by simp [htBitOffset]) (fun _ => by
            simp only [Nat.sub_self, canonCur, ↓reduceIte]
            exact (evalWithAnswerFn_bgsSignFtsM_spec (hOf' D glo gm gw) (skSeedOf sk) gd).1)
        cases he : evalWithAnswerFn (hOf' D glo gm gw) (signHtLoopE (skSeedOf sk)
            (canonTgt (hOf' D glo gm gw) (skSeedOf sk) gd.pos.toNat) D_LAYERS gd.pos.toNat
            (evalWithAnswerFn (hOf' D glo gm gw) (bgsSignFtsM (skSeedOf sk) gd)).1 [] [] [] []) with
        | inr res => rw [he] at hnone; simp at hnone
        | inl l =>
          rw [he] at hnone hcanon; dsimp only at hnone
          obtain ⟨_, hl, hf⟩ := hcanon
          have hnu := notGood gd hd ⟨l, hl, hf⟩
          have hhit : DecPosT (tblFix' sk D glo) (hitPos' sk D glo gw (l, memoIdx l gd.pos.toNat))
              (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) :=
            ⟨gd, hd, rfl, (layerFails_hOf'_m sk D glo gm (fun _ => 0) gw gd.inRange).mp hf⟩
          have hB : (l, memoIdx l gd.pos.toNat) ∈ Blocks := mem_Blocks.mpr ⟨hl, by
            have := nL_mul hl; unfold memoIdx
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, this]; exact gd.inRange)⟩
          have hok : okB m (l, memoIdx l gd.pos.toNat) := by
            simp only [memoSkip, Bool.or_eq_true, decide_eq_true_eq, not_or] at hsk
            refine ⟨fun h2 => ?_, fun h3 => ?_⟩
            · dsimp only at h2 ⊢; subst h2; exact hsk.2
            · dsimp only at h3 ⊢; subst h3; exact hsk.1
          by_cases hkc : k = REJ_CAP
          · rw [if_pos hkc] at hnone; right
            refine ⟨[(l, memoIdx l gd.pos.toNat)], ?_, Or.inl ⟨hhit, trivial⟩⟩
            rw [show REJ_CAP + 1 - k = 0 + 1 by omega, mem_Pats_cons]
            exact ⟨hB, hok, by rw [Pats]; exact Finset.mem_singleton_self _⟩
          · rw [if_neg hkc] at hnone
            rcases ih (i + 1) (memoAdd m l gd.pos.toNat) (k + 1) (memoSound_add hm hl hf) (by omega) hnone with
              hall | ⟨β, hβ, hE'⟩
            · exact Or.inl (extL hnu hall)
            · right
              refine ⟨(l, memoIdx l gd.pos.toNat) :: β, ?_, Or.inl ⟨hhit, hE'⟩⟩
              rw [show REJ_CAP + 1 - k = (REJ_CAP + 1 - (k + 1)) + 1 by omega, mem_Pats_cons, memoB_eq]
              exact ⟨hB, hok, hβ⟩

theorem sign_ne_implies_CapEv' (hFts : Q_fts ⊆ D) (glo gm gw) (msg : Message)
    (hne : evalWithAnswerFn (hOf' D glo gm gw) (signIdeal (sk, msg)) ≠
      evalWithAnswerFn (hOf' D glo gm gw) (signIdealPlain (sk, msg))) :
    CapEv' sk D hFts glo msg gm gw := by
  have hnone : evalWithAnswerFn (hOf' D glo gm gw) (signIdeal (sk, msg)) = none := by
    rcases evalWithAnswerFn_signIdeal_eq_plain (hOf' D glo gm gw) (sk, msg) with h1 | h2
    · exact h1
    · exact absurd h2 hne
  have hloop := signIdeal_loopT_none (hOf' D glo gm gw) sk msg hnone
  have hr : rOfAns (hOf' D glo gm gw (wirePrfMsg (skPrfOf sk) msg)) = rFix' sk D glo msg := by
    rw [hOf'_tag_lt3 D glo gm gw _ (by rw [queryTag_wirePrfMsg]; decide)]; rfl
  rw [hr, tbl_hOf' sk D glo gm gw] at hloop
  rcases cap_link' sk D glo gm gw msg M_FTS 0 MemoPR.empty 0 (memoSound_empty _ _) (Nat.zero_le _) hloop with
    hall | ⟨β, hβ, hE⟩
  · exfalso
    apply hne
    rw [hnone]
    symm
    refine signIdealPlain_none_of_all_bad (hOf' D glo gm gw) sk msg fun c hc gd hd => ?_
    rw [hr, tbl_hOf' sk D glo gm gw] at hd
    have hnot := hall c (Nat.zero_le _) (by omega)
    by_contra hgood
    apply hnot
    refine ⟨gd, hd, fun l hl hf => hgood ⟨l, hl, (layerFails_hOf'_m sk D glo gm (fun _ => 0) gw gd.inRange).mpr hf⟩⟩
  · exact ⟨β, hβ, by rw [qsm'_map sk D hFts glo gm gw msg]; exact hE⟩

open Classical in
theorem fiber_bound_cap32 (hFts : Q_fts ⊆ D) (hHt : Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) :
    (Fintype.card {p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) //
        ∃ msg : Message, evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdealPlain (sk, msg))} : ENNReal) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 138) *
        ((Fintype.card (Dm' D → BitVec 256) : ENNReal) * (Fintype.card (Dw' D → BitVec 256) : ENNReal)) := by
  set A := Fintype.card (Dm' D → BitVec 256) with hA
  set Bw := Fintype.card (Dw' D → BitVec 256) with hBw
  set G0inv : ENNReal := ((POS_LIMIT - POS_LIMIT / 32 : Nat) : ENNReal)⁻¹
  let CP : Message → Finset ((Dm' D → BitVec 256) × (Dw' D → BitVec 256)) := fun msg =>
    Finset.univ.filter fun p => ¬ ConcBad32' sk D hHt glo p.2 ∧ CapEv' sk D hFts glo msg p.1 p.2
  have hsub : (Finset.univ.filter fun p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) =>
      ∃ msg : Message, evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdeal (sk, msg)) ≠
        evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdealPlain (sk, msg))) ⊆
      (Finset.univ.filter fun p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) => ConcBad32' sk D hHt glo p.2) ∪
      (Finset.univ : Finset Message).biUnion CP := by
    intro p hp; rw [Finset.mem_filter] at hp
    by_cases hc : ConcBad32' sk D hHt glo p.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    · obtain ⟨msg, hne⟩ := hp.2
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨msg, Finset.mem_univ _, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, sign_ne_implies_CapEv' sk D hFts glo p.1 p.2 msg hne⟩
  have hlayer : ∀ l, l < D_LAYERS →
      ((Finset.univ.filter fun gw : Dw' D → BitVec 256 => kCap l ≤ (badSet' sk D hHt glo gw l).card).card : ENNReal) ≤
        ENNReal.ofReal ((1 / 2) ^ 161) * Bw := by
    intro l hl
    have h := ratio_count_ge_dep (α := Dw' D) (nL l) (kCap l) (htMaxCtr l) (QB' sk D hHt glo l)
      (fun x hx => QB'_card sk D hHt glo hl hx) (QB'_disj sk D hHt glo hl) (decB' sk D glo l)
      (failMass (decodeHWots l)) (fun x _ => (failMass_decB' sk D glo hl x).le)
    have h2 := (ENNReal.div_le_iff (card_fun_ne_zero _) (card_fun_ne_top _)).mp (h.trans (conc_tail32 hl))
    rw [Fintype.card_subtype] at h2; unfold badSet'; convert h2 using 3
  have hconcGw : ((Finset.univ.filter fun gw : Dw' D → BitVec 256 => ConcBad32' sk D hHt glo gw).card : ENNReal) ≤
      (D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 161) * Bw) := by
    have hU : (Finset.univ.filter fun gw : Dw' D → BitVec 256 => ConcBad32' sk D hHt glo gw) ⊆
        (Finset.range D_LAYERS).biUnion (fun l => Finset.univ.filter
          fun gw : Dw' D → BitVec 256 => kCap l ≤ (badSet' sk D hHt glo gw l).card) := by
      intro gw hg; obtain ⟨l, hl, hc⟩ := (Finset.mem_filter.mp hg).2
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    calc _ ≤ (((Finset.range D_LAYERS).biUnion _).card : ENNReal) := by exact_mod_cast Finset.card_le_card hU
      _ ≤ ∑ l ∈ Finset.range D_LAYERS, ((Finset.univ.filter
            fun gw : Dw' D → BitVec 256 => kCap l ≤ (badSet' sk D hHt glo gw l).card).card : ENNReal) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ Finset.range D_LAYERS, ENNReal.ofReal ((1 / 2) ^ 161) * Bw :=
          Finset.sum_le_sum fun l hl => hlayer l (Finset.mem_range.mp hl)
      _ = (D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 161) * Bw) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hconc : ((Finset.univ.filter fun p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) =>
      ConcBad32' sk D hHt glo p.2).card : ENNReal) ≤ A * ((D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 161) * Bw)) := by
    rw [card_filter_prod]
    have hterm : ∀ gw : Dw' D → BitVec 256,
        (Finset.univ.filter fun gm : Dm' D → BitVec 256 => ConcBad32' sk D hHt glo (gm, gw).2).card =
          if ConcBad32' sk D hHt glo gw then A else 0 := by
      intro gw; by_cases h : ConcBad32' sk D hHt glo gw <;> simp [h, hA]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, Nat.cast_mul, mul_comm]
    exact mul_le_mul' le_rfl hconcGw
  have hcapPart : ∀ msg : Message, ((CP msg).card : ENNReal) ≤
      G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) * (A * Bw) := by
    intro msg
    show ((Finset.univ.filter fun p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) =>
      ¬ ConcBad32' sk D hHt glo p.2 ∧ CapEv' sk D hFts glo msg p.1 p.2).card : ENNReal) ≤ _
    rw [card_filter_prod, Nat.cast_sum]
    have hper : ∀ gw : Dw' D → BitVec 256, ((Finset.univ.filter fun gm : Dm' D → BitVec 256 =>
        ¬ ConcBad32' sk D hHt glo (gm, gw).2 ∧ CapEv' sk D hFts glo msg (gm, gw).1 (gm, gw).2).card : ENNReal) ≤
        ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1),
          (if ∀ b ∈ β, blockBad' sk D hHt glo gw b then (β.map (fun b => (bw b : ENNReal))).prod else 0) *
            (G0inv ^ (REJ_CAP + 1) * A) := by
      intro gw
      by_cases hC : ConcBad32' sk D hHt glo gw
      · have : (Finset.univ.filter fun gm : Dm' D → BitVec 256 =>
            ¬ ConcBad32' sk D hHt glo (gm, gw).2 ∧ CapEv' sk D hFts glo msg (gm, gw).1 (gm, gw).2) = ∅ := by
          ext gm; simp [hC]
        rw [this, Finset.card_empty, Nat.cast_zero]; exact bot_le
      · have hsubβ : (Finset.univ.filter fun gm : Dm' D → BitVec 256 =>
            ¬ ConcBad32' sk D hHt glo (gm, gw).2 ∧ CapEv' sk D hFts glo msg (gm, gw).1 (gm, gw).2) ⊆
            (Pats MemoPR.empty (REJ_CAP + 1)).biUnion (fun β => Finset.univ.filter fun gm : Dm' D → BitVec 256 =>
              EB (DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw))
                (β.map (fun b => DecPosT (tblFix' sk D glo) (hitPos' sk D glo gw b)))
                ((qsm' sk D hFts glo msg).map gm)) := by
          intro gm hgm; obtain ⟨β, hβ, hE⟩ := (Finset.mem_filter.mp hgm).2.2
          exact Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
        refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card hsubβ).trans Finset.card_biUnion_le)) ?_
        rw [Nat.cast_sum]; refine Finset.sum_le_sum fun β hβ => ?_
        obtain ⟨hlen, hβB⟩ := Pats_props _ _ β hβ; rw [← Fintype.card_subtype]
        have hEB := card_EB_le (α := Dm' D) (DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw))
          (card_good'_ne_zero sk D hHt glo gw hC)
          (qsm' sk D hFts glo msg) (qsm'_nodup sk D hFts glo msg)
          (β.map (fun b => DecPosT (tblFix' sk D glo) (hitPos' sk D glo gw b)))
          (fun A' hA' u hu hg => by
            obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hA'
            obtain ⟨gd, hd, _, hf⟩ := hu; obtain ⟨gd', hd', hgood⟩ := hg
            rw [hd] at hd'; cases hd'; exact hgood b.1 (mem_Blocks.mp (hβB b hbm)).1 hf)
        rw [List.map_map] at hEB; refine hEB.trans ?_
        have hprod := prod_ite_le' (blockBad' sk D hHt glo gw) (fun b => (bw b : ENNReal))
          ((fun A' => (Fintype.card {u : BitVec 256 // A' u} : ENNReal) /
            (Fintype.card {u : BitVec 256 // DecPosT (tblFix' sk D glo) (goodPos' sk D glo gw) u} : ENNReal)) ∘
              (fun b => DecPosT (tblFix' sk D glo) (hitPos' sk D glo gw b))) G0inv β (REJ_CAP + 1) hlen
          (fun b hb => rr'_le sk D hHt glo gw hC b (hβB b hb))
        calc _ ≤ ((if ∀ b ∈ β, blockBad' sk D hHt glo gw b then (β.map (fun b => (bw b : ENNReal))).prod else 0) *
              G0inv ^ (REJ_CAP + 1)) * A := mul_le_mul' hprod le_rfl
          _ = _ := by ring
    calc _ ≤ ∑ gw : Dw' D → BitVec 256, ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1),
          (if ∀ b ∈ β, blockBad' sk D hHt glo gw b then (β.map (fun b => (bw b : ENNReal))).prod else 0) *
            (G0inv ^ (REJ_CAP + 1) * A) := Finset.sum_le_sum fun gw _ => hper gw
      _ = ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1), (β.map (fun b => (bw b : ENNReal))).prod *
            (G0inv ^ (REJ_CAP + 1) * A) *
              (Fintype.card {gw : Dw' D → BitVec 256 // ∀ b ∈ β, blockBad' sk D hHt glo gw b} : ENNReal) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
          simp_rw [ite_mul, zero_mul]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]; ring
      _ ≤ ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1), (β.map (fun b => (bw b : ENNReal))).prod *
            (G0inv ^ (REJ_CAP + 1) * A) * (qq ^ β.toFinset.card * Bw) :=
          Finset.sum_le_sum fun β hβ => mul_le_mul' le_rfl (card_gw'_allBad sk D hHt glo β (Pats_props _ _ β hβ).2)
      _ = G0inv ^ (REJ_CAP + 1) * (A * Bw) * ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1),
            (β.map (fun b => (bw b : ENNReal))).prod * qpow ∅ β := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
          rw [qpow_eq β ∅, Finset.sdiff_empty]; ring
      _ ≤ G0inv ^ (REJ_CAP + 1) * (A * Bw) * (Ncap (REJ_CAP + 1) 0 : ENNReal) := by
          gcongr; exact patsum_le (REJ_CAP + 1) MemoPR.empty ∅ 0 (by simp) (by simp) (by simp) (by simp [WD, REJ_CAP])
      _ = G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) * (A * Bw) := by ring
  have hcardMsg : ((Finset.univ : Finset Message).card : ENNReal) = 2 ^ 256 := by
    rw [Finset.card_univ, card_bitVec_any]; norm_num
  rw [Fintype.card_subtype]
  calc _ ≤ ((Finset.univ.filter fun p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) =>
          ConcBad32' sk D hHt glo p.2).card : ENNReal) + ∑ msg : Message, ((CP msg).card : ENNReal) := by
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset Message)) (t := CP)
        calc _ ≤ (((Finset.univ.filter fun p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) =>
              ConcBad32' sk D hHt glo p.2).card + ∑ msg : Message, (CP msg).card : Nat) : ENNReal) := by
              exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
          _ = _ := by simp only [Nat.cast_add, Nat.cast_sum]
    _ ≤ A * ((D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 161) * Bw)) +
        ∑ _msg : Message, G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) * (A * Bw) :=
        add_le_add hconc (Finset.sum_le_sum fun msg _ => hcapPart msg)
    _ = ((D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 161) +
          (2 : ENNReal) ^ 256 * (G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal))) * (A * Bw) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardMsg]; ring
    _ ≤ ((D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 161) + ENNReal.ofReal ((15 / 16 : ℝ) * (1 / 2) ^ 138)) * (A * Bw) := by
        gcongr; exact cap_tail32
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 138) * (A * Bw) := by gcongr; exact total_cap_tail

open Classical in
theorem prob_exists_signIdeal_ne_plain (hFts : Q_fts ⊆ D) (hHt : Q_ht ⊆ D) :
    Pr[fun g : D → BitVec 256 =>
        ∃ msg : Message, evalWithAnswerFn (Security.FiniteTable.extend D ∅ g) (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (Security.FiniteTable.extend D ∅ g) (signIdealPlain (sk, msg)) |
        Security.FiniteTable.tableDraw D] ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 138) := by
  have hunif : Security.FiniteTable.tableDraw D = ($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256)) := by
    unfold Security.FiniteTable.tableDraw; rfl
  rw [hunif, probEvent_uniformSample]
  have hfiber : ∀ glo : Dlo' D → BitVec 256,
      (Fintype.card {ghi : Dhi' D → BitVec 256 //
          ∃ msg : Message, evalWithAnswerFn (Security.FiniteTable.extend D ∅ ((splitD' D).symm (glo, ghi)))
            (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (Security.FiniteTable.extend D ∅ ((splitD' D).symm (glo, ghi)))
            (signIdealPlain (sk, msg))} : ENNReal) /
        (Fintype.card (Dhi' D → BitVec 256) : ENNReal) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 138) := by
    intro glo
    let eH : {ghi : Dhi' D → BitVec 256 //
        ∃ msg : Message, evalWithAnswerFn (Security.FiniteTable.extend D ∅ ((splitD' D).symm (glo, ghi)))
          (signIdeal (sk, msg)) ≠
        evalWithAnswerFn (Security.FiniteTable.extend D ∅ ((splitD' D).symm (glo, ghi)))
          (signIdealPlain (sk, msg))} ≃
      {p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) //
        ∃ msg : Message, evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdealPlain (sk, msg))} := {
      toFun := fun ⟨ghi, h⟩ => ⟨splitH' D ghi, by unfold hOf'; simpa [(splitH' D).symm_apply_apply] using h⟩
      invFun := fun ⟨p, h⟩ => ⟨(splitH' D).symm p, h⟩
      left_inv := fun ⟨ghi, _⟩ => Subtype.ext ((splitH' D).symm_apply_apply ghi)
      right_inv := fun ⟨p, _⟩ => Subtype.ext ((splitH' D).apply_symm_apply p)
    }
    have hc : Fintype.card _ = Fintype.card _ := Fintype.card_congr eH
    have hden : Fintype.card (Dhi' D → BitVec 256) =
        Fintype.card (Dm' D → BitVec 256) * Fintype.card (Dw' D → BitVec 256) := by
      rw [Fintype.card_congr (splitH' D), Fintype.card_prod]
    rw [hc, hden, Nat.cast_mul]
    exact ENNReal.div_le_of_le_mul (fiber_bound_cap32 sk D hFts hHt glo)
  let eAll : {g : D → BitVec 256 //
      ∃ msg : Message, evalWithAnswerFn (Security.FiniteTable.extend D ∅ g) (signIdeal (sk, msg)) ≠
        evalWithAnswerFn (Security.FiniteTable.extend D ∅ g) (signIdealPlain (sk, msg))} ≃
      (glo : Dlo' D → BitVec 256) × {ghi : Dhi' D → BitVec 256 //
        ∃ msg : Message, evalWithAnswerFn (Security.FiniteTable.extend D ∅ ((splitD' D).symm (glo, ghi)))
          (signIdeal (sk, msg)) ≠
        evalWithAnswerFn (Security.FiniteTable.extend D ∅ ((splitD' D).symm (glo, ghi)))
          (signIdealPlain (sk, msg))} := {
    toFun := fun ⟨g, hg⟩ =>
      ⟨(splitD' D g).1, ⟨(splitD' D g).2, by simpa [(splitD' D).symm_apply_apply] using hg⟩⟩
    invFun := fun ⟨glo, ⟨ghi, hgh⟩⟩ => ⟨(splitD' D).symm (glo, ghi), hgh⟩
    left_inv := fun ⟨g, _⟩ => Subtype.ext ((splitD' D).symm_apply_apply g)
    right_inv := fun ⟨glo, ⟨ghi, hgh⟩⟩ => by
      have h1 : (splitD' D ((splitD' D).symm (glo, ghi))).1 = glo := congrArg Prod.fst ((splitD' D).apply_symm_apply (glo, ghi))
      have h2 : (splitD' D ((splitD' D).symm (glo, ghi))).2 = ghi := congrArg Prod.snd ((splitD' D).apply_symm_apply (glo, ghi))
      exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [h1])).mpr h2)
  }
  have hcardAll : (Fintype.card {g : D → BitVec 256 //
      ∃ msg : Message, evalWithAnswerFn (Security.FiniteTable.extend D ∅ g) (signIdeal (sk, msg)) ≠
        evalWithAnswerFn (Security.FiniteTable.extend D ∅ g) (signIdealPlain (sk, msg))} : ENNReal) =
      ∑ glo : Dlo' D → BitVec 256,
        (Fintype.card {ghi : Dhi' D → BitVec 256 //
          ∃ msg : Message, evalWithAnswerFn (Security.FiniteTable.extend D ∅ ((splitD' D).symm (glo, ghi)))
            (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (Security.FiniteTable.extend D ∅ ((splitD' D).symm (glo, ghi)))
            (signIdealPlain (sk, msg))} : ENNReal) := by
    rw [Fintype.card_congr eAll, Fintype.card_sigma, Nat.cast_sum]
  have hcardDenom : (Fintype.card (D → BitVec 256) : ENNReal) =
      (Fintype.card (Dlo' D → BitVec 256) : ENNReal) * (Fintype.card (Dhi' D → BitVec 256) : ENNReal) := by
    rw [Fintype.card_congr (splitD' D), Fintype.card_prod, Nat.cast_mul]
  have hloPos : (Fintype.card (Dlo' D → BitVec 256) : ENNReal) ≠ 0 := card_fun_ne_zero _
  have hloTop : (Fintype.card (Dlo' D → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hhiPos : (Fintype.card (Dhi' D → BitVec 256) : ENNReal) ≠ 0 := card_fun_ne_zero _
  have hhiTop : (Fintype.card (Dhi' D → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← Fintype.card_subtype, hcardAll, hcardDenom]
  rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
  simp_rw [← ENNReal.div_eq_inv_mul]
  calc ∑ glo : Dlo' D → BitVec 256, _ / ((Fintype.card (Dlo' D → BitVec 256) : ENNReal) *
        (Fintype.card (Dhi' D → BitVec 256) : ENNReal))
      = ∑ glo : Dlo' D → BitVec 256,
        (_ / (Fintype.card (Dhi' D → BitVec 256) : ENNReal)) / (Fintype.card (Dlo' D → BitVec 256) : ENNReal) := by
          apply Finset.sum_congr rfl; intro glo _
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hloPos) (Or.inl hloTop), div_eq_mul_inv, div_eq_mul_inv]; ring
    _ ≤ ∑ _glo : Dlo' D → BitVec 256, ENNReal.ofReal ((1 / 2 : ℝ) ^ 138) / (Fintype.card (Dlo' D → BitVec 256) : ENNReal) :=
        Finset.sum_le_sum fun glo _ => ENNReal.div_le_div_right (hfiber glo) _
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ 138) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ENNReal.div_eq_inv_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel hloPos hloTop, one_mul]

end CapDomain

/-! ### 6. Final `trimmed_ideal_le_plain` theorem -/

theorem shared_event_add_le {α : Type} (p1 p2 : OracleComp World α) (E : α → Prop)
    (D : Finset Query) (h1 : Security.FiniteTable.footprint p1 ⊆ D) (h2 : Security.FiniteTable.footprint p2 ⊆ D)
    (Bad : (D → BitVec 256) → Prop)
    (hagree : ∀ g, ¬ Bad g →
      simulateQ (fixed (Security.FiniteTable.extend D ∅ g)) p1 =
        simulateQ (fixed (Security.FiniteTable.extend D ∅ g)) p2) :
    Pr[E | (simulateQ shared p1).run' ∅] ≤
      Pr[E | (simulateQ shared p2).run' ∅] + Pr[Bad | Security.FiniteTable.tableDraw D] := by
  classical
  have hprob : ∀ {β : Type} {c1 c2 : ProbComp β} {P : β → Prop}, 𝒮[c1] = 𝒮[c2] → Pr[P | c1] = Pr[P | c2] := by
    intro β c1 c2 P heq
    simp only [probEvent_eq_tsum_ite, probOutput_def, heq]
  rw [hprob (Security.FiniteTable.shared_eager p1 D h1 ∅),
      hprob (Security.FiniteTable.shared_eager p2 D h2 ∅)]
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun g => ?_
  by_cases hb : Bad g
  · rw [if_pos hb]
    calc Pr[= g | Security.FiniteTable.tableDraw D] * Pr[E | simulateQ (fixed (Security.FiniteTable.extend D ∅ g)) p1]
        ≤ Pr[= g | Security.FiniteTable.tableDraw D] * 1 := mul_le_mul' le_rfl probEvent_le_one
      _ = Pr[= g | Security.FiniteTable.tableDraw D] := mul_one _
      _ ≤ _ := le_add_self
  · rw [if_neg hb, add_zero, hagree g hb]

theorem trimmed_ideal_le_plain (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] ≤
      Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 138) := by
  have hsplit : ∀ (progs : Programs bgs4Sizes),
      Pr[= true | (simulateQ shared (gameTrimmed progs Q adv)).run' ∅] =
        ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk progs Q adv sk)).run' ∅] := by
    intro progs
    rw [← probEvent_eq_eq_probOutput]
    unfold gameTrimmed
    rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
    have hsk : (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey)).run ∅ =
        (fun sk => (sk, ∅)) <$> ($ᵗ SecretKey : ProbComp SecretKey) := by
      rfl
    rw [hsk, map_eq_pure_bind, bind_assoc]
    simp only [pure_bind, probEvent_bind_eq_tsum]
    rfl
  rw [hsplit idealProgram, hsplit (progWith signPlain)]
  have hper : ∀ sk : SecretKey,
      Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk idealProgram Q adv sk)).run' ∅] ≤
        Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk (progWith signPlain) Q adv sk)).run' ∅] +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ 138) := by
    intro sk
    let D := Security.FiniteTable.footprint (gameTrimmedWithSk idealProgram Q adv sk) ∪
             Security.FiniteTable.footprint (gameTrimmedWithSk (progWith signPlain) Q adv sk) ∪
             Q_fts ∪ Q_ht
    have h1 : Security.FiniteTable.footprint (gameTrimmedWithSk idealProgram Q adv sk) ⊆ D := by
      intro q hq; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq))
    have h2 : Security.FiniteTable.footprint (gameTrimmedWithSk (progWith signPlain) Q adv sk) ⊆ D := by
      intro q hq; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
    have hFts : Q_fts ⊆ D := fun q hq => Finset.mem_union_left _ (Finset.mem_union_right _ hq)
    have hHt : Q_ht ⊆ D := fun q hq => Finset.mem_union_right _ hq
    refine (shared_event_add_le _ _ (fun b => b = true) D h1 h2
      (fun g => ∃ msg, evalWithAnswerFn (Security.FiniteTable.extend D ∅ g) (signIdeal (sk, msg)) ≠
        evalWithAnswerFn (Security.FiniteTable.extend D ∅ g) (signIdealPlain (sk, msg)))
      (fun g hnot => by
        apply gameTrimmedWithSk_eq_of_sign_agree idealProgram (progWith signPlain)
        · unfold idealProgram progWith; rfl
        · unfold idealProgram progWith; rfl
        · intro msg; by_contra hne; exact hnot ⟨msg, hne⟩)).trans ?_
    exact add_le_add le_rfl (prob_exists_signIdeal_ne_plain sk D hFts hHt)
  calc ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk idealProgram Q adv sk)).run' ∅]
      ≤ ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          (Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk (progWith signPlain) Q adv sk)).run' ∅] +
            ENNReal.ofReal ((1 / 2 : ℝ) ^ 138)) :=
        ENNReal.tsum_le_tsum fun sk => mul_le_mul' le_rfl (hper sk)
    _ = (∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk (progWith signPlain) Q adv sk)).run' ∅]) +
        (∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)]) * ENNReal.ofReal ((1 / 2 : ℝ) ^ 138) := by
        simp_rw [mul_add]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_left (by simp) tsum_probOutput_le_one

end ShrincsGolfCandidate.Bgs4.Ext2899.CapReduce
