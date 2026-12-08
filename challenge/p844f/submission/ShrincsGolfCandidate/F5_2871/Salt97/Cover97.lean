import ShrincsGolfCandidate.F5_2871.SecCoverage
import ShrincsGolfCandidate.F5_2871.Salt97.GateA

/-!
# SALT97 on the ecf9306b tree (32-owner Occ chain): `coverage97`, the coverage certificate at the cap-set load

`BgsCover.f5_coverageBound` (+ `SecCoverage.f5_coverageBound` for the keyed gc gate) certifies, at kaan's gate
`BGS_GATE_LIM = 1228` and for every history length `n ≤ 2^40`, that a fresh accepted `H_MSG` answer is covered
with probability `≤ Rates.rLo`. The short salt needs the same certificate for histories up to the cap-set load
`L97 = 2^40 + 2^31 + 2^20` (signing tape + early tape), which only holds at the lower gate `1209`
(`GateA.priced97`, kernel). This file re-instantiates that chain at `(L97, gl = 1209)`:

1. the gate at limit `gl`: exact fibre count `card_hmsgAcceptGL_fiber` (`BgsCode.card_hmsgAccept_fiber` with `gl`)
   and the coverage-probability reduction `prob_hmsgAcceptGL_pred`;
2. the binomial position mass at `L97`: `massL97_upper` (the square-and-multiply-with-ceilings bound
   `sqMul_bound` replaces `init_iter_bound_T37 40`; the ratio step is `massT37_upper`'s with `L97 − q`), and the
   `q ≥ 68` tail (`tail68_bound97`);
3. `f5_physicalCoverage97_le` / `f5_coverage_gate97_le` (`OccComplete`'s, with `GateA.grandL L97`);
4. `umean_L97_covered_eq` / `coverage97_base` (`BgsCover`'s, with `Fin L97`);
5. the keyed gate: `coverage97` (`SecCoverage`'s transfer through the relabeling involution).

The proofs are the cited ones with the stated substitutions; the per-position occupancy machinery
(`f5Body`, `OccReplay*`, `OccGCheck*`) is life-free and used unchanged.
-/

namespace ShrincsGolfCandidate.F5_2871.Salt97.Cover97

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open OccOwner BgsCode OccNumeric OccLocal OccFirewall OccComplete OccDP Rates BgsCover
open ShrincsGolfCandidate.F5_2871.Salt97.GateA
open scoped ENNReal BigOperators
open Classical

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-! ## 1. The gate at limit `gl` -/

/-- `BgsCode.hmsgAcceptWords` with the gate limit `gl` in place of `BGS_GATE_LIM`. -/
def hmsgAcceptWordsGL (gl : Nat) (w0 _w1 w2 w3 : BitVec 64) : Bool :=
  decide ((w0 >>> BGS_GATE_SHIFT).toNat < gl) &&
  decide (w2.toNat < BGS_LIM2) &&
  decide (w3.toNat < BGS_LIM3)

/-- `BgsCode.hmsgAccept` at gate limit `gl`. -/
def hmsgAcceptGL (gl : Nat) (x : BitVec 256) : Bool :=
  hmsgAcceptWordsGL gl (x.extractLsb' 0 64) (x.extractLsb' 64 64)
    (x.extractLsb' 128 64) (x.extractLsb' 192 64)

theorem hmsgAcceptGL_lim (x : BitVec 256) : hmsgAcceptGL BGS_GATE_LIM x = hmsgAccept x := rfl

/-- The gc signer's keyed gate at limit `gl` (`hmsgAcceptT` with the gate at `gl`). -/
def hmsgAcceptTGL (gl : Nat) (tgt : Nat → Nat) (x : BitVec 256) : Bool :=
  hmsgAcceptGL gl (gcXor (tgt (decodeHMsg x).pos.val) x)

/-- Fibre size at gate `gl` (`HMSG_FIBER_SIZE` with `gl`). -/
abbrev fiberGL (gl : Nat) : Nat := gl * 2 ^ 12 * BGS_K2 * BGS_K3

theorem accL_eq_mul (gl : Nat) : accL gl = fiberGL gl * HMSG_SPACE_SIZE := by
  unfold accL fiberGL HMSG_SPACE_SIZE BGS_LIM2 BGS_LIM3 BGS_POS BGS_U
  ring

theorem card_w0_fiberGL (gl : Nat) (hgl : gl ≤ 2 ^ 27) (pos : Fin BGS_POS) :
    (Finset.univ.filter (fun w0 : BitVec 64 =>
      (w0 >>> BGS_GATE_SHIFT).toNat < gl ∧ w0.toNat % BGS_POS = pos.val)).card = gl := by
  have hpos_pos : 0 < BGS_POS := by positivity
  trans (Finset.univ : Finset (Fin gl)).card
  swap
  · simp
  refine Finset.card_bij
    (fun w0 hw => ⟨w0.toNat / BGS_POS, by
      have hw' := (Finset.mem_filter.mp hw).2
      have h1 : (w0 >>> BGS_GATE_SHIFT).toNat < gl := hw'.1
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
      exact h1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb heq => by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hd : a.toNat / BGS_POS = b.toNat / BGS_POS := congrArg Fin.val heq
      apply BitVec.eq_of_toNat_eq
      have d1 := Nat.div_add_mod a.toNat BGS_POS
      have d2 := Nat.div_add_mod b.toNat BGS_POS
      rw [← d1, ← d2, hd, ha'.2, hb'.2])
    (fun q _ => by
      let n := q.val * BGS_POS + pos.val
      have hq : q.val < gl := q.isLt
      have hp : pos.val < BGS_POS := pos.isLt
      have hn : n < 2 ^ 64 := by
        dsimp only [n]; unfold BGS_POS at *; omega
      refine ⟨BitVec.ofNat 64 n, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
            Nat.shiftRight_eq_div_pow]
          have hdiv : n / BGS_POS = q.val := by
            dsimp only [n]
            rw [Nat.mul_comm q.val, Nat.mul_add_div hpos_pos, Nat.div_eq_of_lt hp, Nat.add_zero]
          change n / BGS_POS < gl
          rw [hdiv]; exact hq
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
          dsimp only [n]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp]
      · apply Fin.ext
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, n]
        rw [Nat.mul_comm, Nat.mul_add_div hpos_pos, Nat.div_eq_of_lt hp, Nat.add_zero])

set_option linter.constructorNameAsVariable false in
open private splitWords4 card_mod_fiber card_w1_fiber from ShrincsGolfCandidate.F5_2871.BgsCode in
/-- Every decoded tuple has exactly `fiberGL gl` accepted preimages at gate `gl ≤ 2^27`
(`BgsCode.card_hmsgAccept_fiber` with `gl`). -/
theorem card_hmsgAcceptGL_fiber (gl : Nat) (hgl : gl ≤ 2 ^ 27) (d : HMsgDecoded) :
    (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptGL gl x = true ∧ decodeHMsg x = d)).card =
      fiberGL gl := by
  let r2 := packW2 d.rk0 (fun i => d.rkGL ⟨i.val, by omega⟩)
  let r3 := packW3 (fun i => d.rkGL ⟨5 + i.val, by omega⟩) d.rkG5 d.rkL
  have hr2 : r2 < BGS_M2 := packW2_lt _ _
  have hr3 : r3 < BGS_M3 := packW3_lt _ _ _
  let S0 := Finset.univ.filter (fun w0 : BitVec 64 =>
    (w0 >>> BGS_GATE_SHIFT).toNat < gl ∧ w0.toNat % BGS_POS = d.pos.val)
  let S1 := Finset.univ.filter (fun w1 : BitVec 64 =>
    (w1.toNat / 2 ^ 47) % BGS_U = d.uInit.val ∧
    (∀ i : Fin 11, (w1.toNat / 2 ^ (4 * i.val)) % 16 = (d.edges11 i).val) ∧
    (w1.toNat / 2 ^ 44) % 8 = d.edge11.val)
  let S2 := Finset.univ.filter (fun w2 : BitVec 64 => w2.toNat < BGS_LIM2 ∧ w2.toNat % BGS_M2 = r2)
  let S3 := Finset.univ.filter (fun w3 : BitVec 64 => w3.toNat < BGS_LIM3 ∧ w3.toNat % BGS_M3 = r3)
  have hiff (w0 w1 w2 w3 : BitVec 64) :
      (hmsgAcceptWordsGL gl w0 w1 w2 w3 = true ∧ decodeHMsgWords w0 w1 w2 w3 = d) ↔
      (w0 ∈ S0 ∧ w1 ∈ S1 ∧ w2 ∈ S2 ∧ w3 ∈ S3) := by
    simp only [S0, S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and, hmsgAcceptWordsGL,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨h0, h2⟩, h3⟩, hdec⟩
      have hpos : w0.toNat % BGS_POS = d.pos.val :=
        congrArg (fun z : HMsgDecoded => z.pos.val) hdec
      have hu : (w1.toNat / 2 ^ 47) % BGS_U = d.uInit.val :=
        congrArg (fun z : HMsgDecoded => z.uInit.val) hdec
      have he11 : ∀ i : Fin 11, (w1.toNat / 2 ^ (4 * i.val)) % 16 = (d.edges11 i).val := fun i =>
        congrArg (fun z : HMsgDecoded => (z.edges11 i).val) hdec
      have heL : (w1.toNat / 2 ^ 44) % 8 = d.edge11.val :=
        congrArg (fun z : HMsgDecoded => z.edge11.val) hdec
      have hr0' : (unpackW2 (w2.toNat % BGS_M2)).1 = d.rk0 :=
        congrArg (fun z : HMsgDecoded => z.rk0) hdec
      have hrGL1' : (unpackW2 (w2.toNat % BGS_M2)).2 = fun i : Fin 5 => d.rkGL ⟨i.val, by omega⟩ := by
        funext i
        have := congrArg (fun z : HMsgDecoded => z.rkGL ⟨i.val, by omega⟩) hdec
        simpa only [decodeHMsgWords, i.isLt, ↓reduceDIte] using this
      have hrGL2' : (unpackW3 (w3.toNat % BGS_M3)).1.1 = fun i : Fin 4 => d.rkGL ⟨5 + i.val, by omega⟩ := by
        funext i
        have := congrArg (fun z : HMsgDecoded => z.rkGL ⟨5 + i.val, by omega⟩) hdec
        have hnot : ¬ (5 + i.val < 5) := by omega
        simp only [decodeHMsgWords, hnot, ↓reduceDIte] at this
        simpa [Nat.add_sub_cancel_left] using this
      have hrG5' : (unpackW3 (w3.toNat % BGS_M3)).1.2 = d.rkG5 :=
        congrArg (fun z : HMsgDecoded => z.rkG5) hdec
      have hrL' : (unpackW3 (w3.toNat % BGS_M3)).2 = d.rkL :=
        congrArg (fun z : HMsgDecoded => z.rkL) hdec
      have hw2 : w2.toNat % BGS_M2 = r2 := by
        have hp := packW2_unpackW2 (w2.toNat % BGS_M2) (Nat.mod_lt _ bgs_m2_pos)
        rw [← hp, hr0', hrGL1']
      have hw3 : w3.toNat % BGS_M3 = r3 := by
        have hp := packW3_unpackW3 (w3.toNat % BGS_M3) (Nat.mod_lt _ bgs_m3_pos)
        rw [← hp, hrGL2', hrG5', hrL']
      exact ⟨⟨h0, hpos⟩, ⟨hu, he11, heL⟩, ⟨h2, hw2⟩, ⟨h3, hw3⟩⟩
    · rintro ⟨⟨h0, hpos⟩, ⟨hu, he11, heL⟩, ⟨h2, hw2⟩, ⟨h3, hw3⟩⟩
      refine ⟨⟨⟨h0, h2⟩, h3⟩, ?_⟩
      cases d with
      | mk pos u e11 eL rk0 rkGL rkG5 rkL =>
        dsimp only [r2, r3] at hw2 hw3
        simp only [decodeHMsgWords, hw2, hw3, unpackW2_packW2, unpackW3_packW3]
        congr 1
        · exact Fin.ext hpos
        · exact Fin.ext hu
        · funext i; exact Fin.ext (he11 i)
        · exact Fin.ext heL
        · funext i
          by_cases hi : i.val < 5
          · simp [hi]
          · simp only [hi, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
  have hbij :
      (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptGL gl x = true ∧ decodeHMsg x = d)).card =
      ((S0 ×ˢ S1) ×ˢ (S2 ×ˢ S3)).card :=
    Finset.card_bij (fun x _ => splitWords4 x)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_product]
        have h := (hiff _ _ _ _).mp hx
        exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩)
      (fun _ _ _ _ h => splitWords4.injective h)
      (fun y hy => ⟨splitWords4.symm y, by
        simp only [Finset.mem_product] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold hmsgAcceptGL decodeHMsg
        have hs := splitWords4.apply_symm_apply y
        have h1 : (splitWords4.symm y).extractLsb' 0 64 = y.1.1 := congrArg (fun z => z.1.1) hs
        have h2 : (splitWords4.symm y).extractLsb' 64 64 = y.1.2 := congrArg (fun z => z.1.2) hs
        have h3 : (splitWords4.symm y).extractLsb' 128 64 = y.2.1 := congrArg (fun z => z.2.1) hs
        have h4 : (splitWords4.symm y).extractLsb' 192 64 = y.2.2 := congrArg (fun z => z.2.2) hs
        rw [h1, h2, h3, h4]
        exact (hiff _ _ _ _).mpr ⟨hy.1.1, hy.1.2, hy.2.1, hy.2.2⟩, splitWords4.apply_symm_apply y⟩)
  rw [hbij, Finset.card_product, Finset.card_product, Finset.card_product,
    card_w0_fiberGL gl hgl, card_w1_fiber, card_mod_fiber BGS_M2 BGS_K2 r2 bgs_m2_pos hr2 bgs_lim2_lt,
    card_mod_fiber BGS_M3 BGS_K3 r3 bgs_m3_pos hr3 bgs_lim3_lt]
  unfold fiberGL; ring

private theorem card_bv256' : Fintype.card (BitVec 256) = 2 ^ 256 := by
  let e : BitVec 256 ≃ Fin (2 ^ 256) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Constant-fiber reduction at gate `gl` (`BgsCover.prob_hmsgAccept_pred` with `gl`). -/
theorem prob_hmsgAcceptGL_pred (gl : Nat) (hgl : gl ≤ 2 ^ 27) (P : HMsgDecoded → Prop) :
    Pr[fun x : BitVec 256 => hmsgAcceptGL gl x = true ∧ P (decodeHMsg x) | ($ᵗ BitVec 256)] =
      ENNReal.ofReal ((((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
        umean HMsgDecoded (fun d => if P d then (1 : ℚ) else 0) : ℚ) : ℝ) := by
  rw [probEvent_uniformSample, card_bv256']
  have hcard :
      (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptGL gl x = true ∧ P (decodeHMsg x))).card =
      fiberGL gl * (Finset.univ.filter P).card := by
    have hunion :
        Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptGL gl x = true ∧ P (decodeHMsg x)) =
        (Finset.univ.filter P).biUnion (fun d =>
          Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptGL gl x = true ∧ decodeHMsg x = d)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro ⟨ha, hP⟩; exact ⟨decodeHMsg x, hP, ha, rfl⟩
      · rintro ⟨d, hP, ha, rfl⟩; exact ⟨ha, hP⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ.filter P : Set HMsgDecoded)
        (fun d => Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptGL gl x = true ∧ decodeHMsg x = d)) := by
      intro d1 _ d2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.2.symm.trans (Finset.mem_filter.mp hx2).2.2)
    rw [hunion, Finset.card_biUnion hdisj]
    have hterm : ∀ d ∈ Finset.univ.filter P,
        (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptGL gl x = true ∧ decodeHMsg x = d)).card =
        fiberGL gl := by
      intro d _
      exact card_hmsgAcceptGL_fiber gl hgl d
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hcard]
  have hq :
      (((fiberGL gl * (Finset.univ.filter P).card : Nat) : ℚ) / (2 ^ 256 : ℚ)) =
      ((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
        umean HMsgDecoded (fun d => if P d then (1 : ℚ) else 0) := by
    unfold umean
    rw [Finset.sum_boole, card_HMsgDecoded, accL_eq_mul]
    have hsp : (HMSG_SPACE_SIZE : ℚ) ≠ 0 := by decide
    rw [div_mul_div_comm, Nat.cast_mul (m := fiberGL gl) (n := HMSG_SPACE_SIZE),
      Nat.cast_mul (m := fiberGL gl)]
    rw [show (fiberGL gl : ℚ) * (HMSG_SPACE_SIZE : ℚ) * ((Finset.univ.filter P).card : ℚ) =
        ((fiberGL gl : ℚ) * ((Finset.univ.filter P).card : ℚ)) * (HMSG_SPACE_SIZE : ℚ) by ring,
      mul_div_mul_right _ _ hsp]
  rw [← hq, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [Nat.cast_pow, Nat.cast_ofNat]

/-! ## 2. The binomial position mass at the cap-set load `L97` -/

/-- `OccNumeric.posPMF` with `life := L97`. -/
noncomputable def posPMF97 (q : Nat) : ℚ := binomPmf (1 / (posSize : ℚ)) L97 q

theorem posPMF97_nonneg (q : Nat) : 0 ≤ posPMF97 q := binomPmf_inv_nonneg posSize L97 q (by decide)

/-- Invariant of `GateA.sqMul` (square-and-multiply with ceilings): it upper-bounds `r^(a + c·e)` whenever
`r^a ≤ interp x` and `r^c ≤ interp b`. -/
theorem sqMul_bound {r : ℚ} (hr : 0 ≤ r) :
    ∀ (fuel x b e a c : Nat), e < 2 ^ fuel → r ^ a ≤ interp x → r ^ c ≤ interp b →
      r ^ (a + c * e) ≤ interp (sqMul fuel x b e)
  | 0, x, b, e, a, c, he, hx, _ => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simpa [sqMul] using hx
  | fuel + 1, x, b, e, a, c, he, hx, hb => by
    have hrb : r ^ (2 * c) ≤ interp (round (b * b)) := by
      have hsq := mul_le_mul hb hb (pow_nonneg hr _) (interp_nonneg _)
      rw [← pow_add, show c + c = 2 * c by ring] at hsq
      refine hsq.trans (le_trans (le_of_eq ?_) (interp_round _))
      unfold interp; push_cast; ring
    have he2 : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he; omega
    by_cases he0 : e = 0
    · subst he0; simpa [sqMul] using hx
    · simp only [sqMul, if_neg he0]
      by_cases hodd : e % 2 = 1
      · rw [if_pos hodd]
        have hxb : r ^ (a + c) ≤ interp (round (x * b)) := by
          have hm := mul_le_mul hx hb (pow_nonneg hr _) (interp_nonneg _)
          rw [← pow_add] at hm
          refine hm.trans (le_trans (le_of_eq ?_) (interp_round _))
          unfold interp; push_cast; ring
        have ih := sqMul_bound hr fuel (round (x * b)) (round (b * b)) (e / 2) (a + c) (2 * c) he2 hxb hrb
        have hexp : a + c + 2 * c * (e / 2) = a + c * e := by
          have h := Nat.div_add_mod e 2
          rw [hodd] at h
          calc a + c + 2 * c * (e / 2) = a + c * (2 * (e / 2) + 1) := by ring
            _ = a + c * e := by rw [h]
        rwa [hexp] at ih
      · rw [if_neg hodd]
        have hev : e % 2 = 0 := by omega
        have ih := sqMul_bound hr fuel x (round (b * b)) (e / 2) a (2 * c) he2 hx hrb
        have hexp : a + 2 * c * (e / 2) = a + c * e := by
          have h := Nat.div_add_mod e 2
          rw [hev, Nat.add_zero] at h
          calc a + 2 * c * (e / 2) = a + c * (2 * (e / 2)) := by ring
            _ = a + c * e := by rw [h]
        rwa [hexp] at ih

/-- `unit·(1 − 2^-37)^L97 ≤ initMassL L97` (replaces `init_iter_bound_T37 40`). -/
theorem initMassL97_bound : (1 - 1 / (posSize : ℚ)) ^ L97 ≤ interp (initMassL L97) := by
  have hr : (0 : ℚ) ≤ 1 - 1 / (posSize : ℚ) := by norm_num [posSize]
  have hx : (1 - 1 / (posSize : ℚ)) ^ 0 ≤ interp unit := by
    rw [pow_zero]
    exact le_of_eq (by unfold interp; rw [div_self (ne_of_gt unit_pos)])
  have hb : (1 - 1 / (posSize : ℚ)) ^ 1 ≤ interp (ceilDiv (unit * (2 ^ 37 - 1)) (2 ^ 37)) := by
    rw [pow_one]
    have h0 := init_iter_bound_T37 0
    simp only [pow_zero, pow_one, Function.iterate_zero, id_eq] at h0
    exact h0
  have h := sqMul_bound hr 64 unit (ceilDiv (unit * (2 ^ 37 - 1)) (2 ^ 37)) L97 0 1 (by decide) hx hb
  rw [zero_add, one_mul] at h
  exact h

/-- `OccNumeric.massT37_upper` at `life := L97`. -/
theorem massL97_upper (q : Nat) (hq : q ≤ L97) : posPMF97 q ≤ interp (massL L97 q) := by
  induction q with
  | zero =>
    have h := initMassL97_bound
    simpa only [posPMF97, binomPmf, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      Nat.sub_zero, massL] using h
  | succ k ih =>
    have hk : k < L97 := by omega
    have h := pmf_ratio (posSize - 1) L97 k hk
    have hD : posSize - 1 + 1 = posSize := by decide
    rw [hD] at h
    change posPMF97 (k + 1) * ((k + 1 : Nat) : ℚ) * ((posSize - 1 : Nat) : ℚ) =
      posPMF97 k * ((L97 - k : Nat) : ℚ) at h
    let den := (k + 1) * (posSize - 1)
    have hd : 0 < den := Nat.mul_pos (Nat.succ_pos _) (by decide)
    have hr : posPMF97 (k + 1) = posPMF97 k * ((L97 - k : Nat) : ℚ) / (den : ℚ) := by
      rw [eq_div_iff (by exact_mod_cast hd.ne')]
      simpa only [den, Nat.cast_mul, ← mul_assoc] using h
    rw [hr]
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ih (by omega)) (Nat.cast_nonneg (L97 - k) : (0 : ℚ) ≤ _))
      (Nat.cast_nonneg den)
    have h2 := div_le_div_of_nonneg_right (ceilDiv_spec (massL L97 k * (L97 - k)) den hd) unit_pos.le
    refine h1.trans (le_trans (le_of_eq ?_) h2)
    unfold interp; push_cast; ring

theorem pos_halves97 (q : Nat) (hq : 67 ≤ q) : 2 * posPMF97 (q + 1) ≤ posPMF97 q := by
  by_cases h : q < L97
  · let D := (q + 1) * (posSize - 1)
    have dpos : 0 < D := Nat.mul_pos (Nat.succ_pos _) (by decide)
    have b0 : 2 * (L97 - q) ≤ 68 * (posSize - 1) :=
      (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)).trans (by decide)
    have bd : 2 * (L97 - q) ≤ D := b0.trans (Nat.mul_le_mul_right _ (by omega))
    have hr := pmf_ratio (posSize - 1) L97 q h
    rw [show posSize - 1 + 1 = posSize by decide] at hr
    change posPMF97 (q + 1) * ((q + 1 : Nat) : ℚ) * ((posSize - 1 : Nat) : ℚ) =
      posPMF97 q * ((L97 - q : Nat) : ℚ) at hr
    apply le_of_mul_le_mul_right _ (show (0 : ℚ) < D by exact_mod_cast dpos)
    have hr' : posPMF97 (q + 1) * (D : ℚ) = posPMF97 q * ((L97 - q : Nat) : ℚ) := by
      simpa only [D, Nat.cast_mul, ← mul_assoc] using hr
    calc
      _ = 2 * (posPMF97 (q + 1) * (D : ℚ)) := by ring
      _ = posPMF97 q * (2 * ((L97 - q : Nat) : ℚ)) := by rw [hr']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast bd) (posPMF97_nonneg q)
  · have hp : posPMF97 (q + 1) = 0 := by
      simp [posPMF97, binomPmf, Nat.choose_eq_zero_of_lt (show L97 < q + 1 by omega)]
    rw [hp, mul_zero]; exact posPMF97_nonneg _

theorem tail_sequence97 (q n : Nat) (hq : 67 ≤ q) :
    (∑ i ∈ Finset.range n, posPMF97 (q + i)) ≤ 2 * posPMF97 q := by
  induction n generalizing q with
  | zero => simpa using mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) (posPMF97_nonneg q)
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h : (∑ i ∈ Finset.range n, posPMF97 (q + (i + 1))) ≤ 2 * posPMF97 (q + 1) := by
      simpa only [Nat.add_right_comm q 1, Nat.add_assoc, Nat.add_comm 1] using ih (q + 1) (by omega)
    simp only [Nat.add_zero]
    exact (add_le_add (h.trans (pos_halves97 q hq)) (le_refl (posPMF97 q))).trans_eq
      (show posPMF97 q + posPMF97 q = 2 * posPMF97 q by ring)

theorem tail68_bound97 (F : Nat → ℚ) (fone : ∀ q, F q ≤ 1) :
    (∑ i ∈ Finset.range (L97 + 1 - 68), posPMF97 (68 + i) * F (68 + i)) ≤ interp (2 * massL L97 68) := by
  calc
    _ ≤ ∑ i ∈ Finset.range (L97 + 1 - 68), posPMF97 (68 + i) := by
      apply Finset.sum_le_sum; intro i _
      simpa using mul_le_mul_of_nonneg_left (fone (68 + i)) (posPMF97_nonneg _)
    _ ≤ 2 * posPMF97 68 := tail_sequence97 68 _ (by decide)
    _ ≤ 2 * interp (massL L97 68) :=
      mul_le_mul_of_nonneg_left (massL97_upper 68 (by decide)) (by norm_num)
    _ = interp (2 * massL L97 68) := by unfold interp; push_cast; ring

/-! ## 3. Physical coverage at `L97` and the gate-`1209` budget -/

def f5MatchingAt97 (x : Fin L97 → Position) (pos : Position) : Finset (Fin L97) :=
  Finset.univ.filter fun i => x i = pos

noncomputable def f5PhysicalCoverage97 (pos : Position) : ℚ :=
  umean (Fin L97 → Position) fun x => f5Body (f5MatchingAt97 x pos)

/-- `OccComplete.f5_physicalCoverage_le` at `life := L97` (`grandUpper ↦ GateA.grandL L97`). -/
theorem f5_physicalCoverage97_le (pos : Position) :
    f5PhysicalCoverage97 pos ≤ interp (grandL L97) := by
  have heq : f5PhysicalCoverage97 pos =
      ∑ q ∈ Finset.range (L97 + 1), posPMF97 q * f5Body (Fin q) := by
    unfold f5PhysicalCoverage97 f5MatchingAt97 posPMF97
    have hcongr : ∀ x : Fin L97 → Position,
        f5Body (Finset.univ.filter fun i => x i = pos) =
        f5Body (Fin (Finset.univ.filter fun i => x i = pos).card) := fun x =>
      f5Body_congr_card (by rw [Fintype.card_coe, Fintype.card_fin])
    rw [umean_congr hcongr]
    rw [show posSize = BGS_POS from rfl]
    simpa only [Fintype.card_fin] using
      umean_hit_count (α := Fin L97) (d := BGS_POS) (by decide) pos (fun q => f5Body (Fin q))
  rw [heq]
  have hsplit : L97 + 1 = 68 + (L97 + 1 - 68) := by decide
  rw [hsplit, Finset.sum_range_add]
  have htail : (∑ i ∈ Finset.range (L97 + 1 - 68), posPMF97 (68 + i) * f5Body (Fin (68 + i))) ≤
      interp (2 * massL L97 68) :=
    tail68_bound97 (fun q => f5Body (Fin q)) (fun q => f5Body_le_one (Fin q))
  have hhead : (∑ q ∈ Finset.range 68, posPMF97 q * f5Body (Fin q)) ≤
      interp (sum (Q_CUT + 1) fun q => round (massL L97 q * f5Predicted q)) +
      interp (buUpperL L97) + interp (buLowerL L97) + interp (buBothL L97) := by
    have h4 (q : Nat) (hq : q ∈ Finset.range 68) :
        posPMF97 q * f5Body (Fin q) ≤
          interp (round (massL L97 q * f5Predicted q)) +
          (if q < 16 then 0 else interp (round2 (massL L97 q * pBUArr.getD q 0 * f5PredLo6 q))) +
          (if q < 16 then 0 else interp (round2 (massL L97 q * pBUArr.getD q 0 * f5PredUp6 q))) +
          (if q < 16 then 0 else interp (round2 (massL L97 q * pBUArr.getD q 0 * pBUArr.getD q 0))) := by
      have hq' : q ≤ Q_CUT := by have := Finset.mem_range.mp hq; unfold Q_CUT; omega
      have hpm : posPMF97 q ≤ interp (massL L97 q) :=
        massL97_upper q (le_trans hq' (by decide))
      have hb := f5Body_le_four_terms (I := Fin q) (by simpa using hq')
      simp only [Fintype.card_fin] at hb
      have hmul : posPMF97 q * f5Body (Fin q) ≤
          interp (massL L97 q) * interp (f5Predicted q) +
          interp (massL L97 q) * interp (pBUHi q) * interp (f5PredLo6 q) +
          interp (massL L97 q) * interp (pBUHi q) * interp (f5PredUp6 q) +
          interp (massL L97 q) * interp (pBUHi q) * interp (pBUHi q) := by
        calc posPMF97 q * f5Body (Fin q)
            ≤ posPMF97 q * (interp (f5Predicted q) + interp (pBUHi q) * interp (f5PredLo6 q) +
                interp (pBUHi q) * interp (f5PredUp6 q) + interp (pBUHi q) * interp (pBUHi q)) :=
              mul_le_mul_of_nonneg_left hb (posPMF97_nonneg q)
          _ ≤ interp (massL L97 q) * (interp (f5Predicted q) + interp (pBUHi q) * interp (f5PredLo6 q) +
                interp (pBUHi q) * interp (f5PredUp6 q) + interp (pBUHi q) * interp (pBUHi q)) :=
              mul_le_mul_of_nonneg_right hpm
                (add_nonneg (add_nonneg (add_nonneg (interp_nonneg _)
                  (mul_nonneg (interp_nonneg _) (interp_nonneg _)))
                  (mul_nonneg (interp_nonneg _) (interp_nonneg _)))
                  (mul_nonneg (interp_nonneg _) (interp_nonneg _)))
          _ = _ := by ring
      refine hmul.trans ?_
      have ht1 : interp (massL L97 q) * interp (f5Predicted q) ≤
          interp (round (massL L97 q * f5Predicted q)) := by
        have := interp_round (massL L97 q * f5Predicted q)
        refine le_trans (le_of_eq ?_) this
        unfold interp; push_cast; ring
      have htriple (a b c : Nat) : interp a * interp b * interp c ≤ interp (round2 (a * b * c)) := by
        have := interp_round2 (a * b * c)
        refine le_trans (le_of_eq ?_) this
        unfold interp; push_cast; ring
      by_cases h16 : q < 16
      · have hp0 : pBUHi q = 0 := by unfold pBUHi; rw [if_pos h16]
        simp only [h16, ↓reduceIte, hp0, interp, Nat.cast_zero, zero_div, mul_zero, zero_mul, add_zero]
        exact ht1
      · simp only [h16, ↓reduceIte, pBUArr_spec hq']
        have ht2 := htriple (massL L97 q) (pBUHi q) (f5PredLo6 q)
        have ht3 := htriple (massL L97 q) (pBUHi q) (f5PredUp6 q)
        have ht4 := htriple (massL L97 q) (pBUHi q) (pBUHi q)
        linarith
    have hsum_le := Finset.sum_le_sum h4
    simp only [Finset.sum_add_distrib] at hsum_le
    refine hsum_le.trans (le_of_eq ?_)
    have hsum_interp (n : Nat) (f : Nat → Nat) :
        (∑ q ∈ Finset.range n, interp (f q)) = interp (sum n f) := by
      unfold interp; rw [sum_eq, Nat.cast_sum, Finset.sum_div]
    have htail16 (f : Nat → Nat) :
        (∑ q ∈ Finset.range 68, if q < 16 then (0 : ℚ) else interp (f q)) =
        interp (sum (Q_CUT + 1 - 16) fun d => f (16 + d)) := by
      rw [show (68 : Nat) = 16 + (Q_CUT + 1 - 16) by decide, Finset.sum_range_add]
      have hz : ∑ q ∈ Finset.range 16, (if q < 16 then (0 : ℚ) else interp (f q)) = 0 := by
        apply Finset.sum_eq_zero; intro q hq; rw [if_pos (Finset.mem_range.mp hq)]
      rw [hz, zero_add]
      have hpos : ∀ d ∈ Finset.range (Q_CUT + 1 - 16),
          (if 16 + d < 16 then (0 : ℚ) else interp (f (16 + d))) = interp (f (16 + d)) := by
        intro d _; rw [if_neg (by omega)]
      rw [Finset.sum_congr rfl hpos, hsum_interp]
    rw [hsum_interp 68, htail16, htail16, htail16]
    rfl
  calc _ ≤ (interp (sum (Q_CUT + 1) fun q => round (massL L97 q * f5Predicted q)) +
              interp (buUpperL L97) + interp (buLowerL L97) + interp (buBothL L97)) +
              interp (2 * massL L97 68) :=
        add_le_add hhead htail
    _ = interp (grandL L97) := by
        unfold grandL f5UpperL interp; push_cast; ring

/-- `OccComplete.f5_coverage_gate_le` at `(L97, gate gl ≤ 1209)`: uses the kernel certificate `GateA.priced97`. -/
theorem f5_coverage_gate97_le (gl : Nat) (hgl : gl ≤ GATE97) (pos : Position) :
    ((accL gl : ℚ) / (2 ^ 256 : ℚ)) * f5PhysicalCoverage97 pos ≤
      ((rLoWeight35 : Nat) : ℚ) / (2 ^ 256 : ℚ) := by
  calc
    _ ≤ ((accL gl : ℚ) / (2 ^ 256 : ℚ)) * interp (grandL L97) :=
      mul_le_mul_of_nonneg_left (f5_physicalCoverage97_le pos) (by positivity)
    _ ≤ _ := by
      unfold interp
      have hp : ((accL gl * grandL L97 : Nat) : ℚ) ≤ ((rLoWeight35 * unit : Nat) : ℚ) := by
        have hmono : accL gl * grandL L97 ≤ accL GATE97 * grandL L97 := by
          unfold accL; gcongr
        exact_mod_cast hmono.trans priced97
      have hu : (0 : ℚ) < unit := unit_pos
      have h256 : (0 : ℚ) < 2 ^ 256 := by positivity
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h256 hu) h256]
      have hp' : (accL gl : ℚ) * (grandL L97 : ℚ) ≤ ((rLoWeight35 : Nat) : ℚ) * (unit : ℚ) := by
        simpa only [Nat.cast_mul] using hp
      nlinarith

/-! ## 4. List-history coverage for every load `n ≤ L97` at gate `1209` -/

private theorem umean_def_eq' {A : Type*} [Fintype A] (f : A → ℚ) :
    umean A f = (∑ a : A, f a) / (Fintype.card A : ℚ) := rfl

attribute [local irreducible] umean

/-- `BgsCover.umean_life_covered_eq` at `life := L97`. -/
theorem umean_L97_covered_eq :
    umean (Fin L97 → HMsgDecoded) (fun f =>
      umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0)) =
    umean Position f5PhysicalCoverage97 := by
  classical
  let eF : (Fin L97 → HMsgDecoded) ≃ (Fin L97 → Position) × (Fin L97 → BgsPay) :=
    (Equiv.arrowCongr (Equiv.refl (Fin L97)) hmsgPayEquiv).trans
      ⟨fun g => (fun i => (g i).1, fun i => (g i).2),
       fun p i => (p.1 i, p.2 i), fun _ => rfl, fun _ => rfl⟩
  rw [← umean_equiv eF.symm, umean_prod]
  have hinner (x : Fin L97 → Position) (H : Fin L97 → BgsPay) :
      umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn (eF.symm (x, H))) d then (1 : ℚ) else 0) =
      umean Position (fun pos => umean BgsPay (fun t =>
        if OccFirewall.bgsCovered (fun i : f5MatchingAt97 x pos => mkDecFromPay ⟨0, by decide⟩ (H i.val))
            (mkDecFromPay ⟨0, by decide⟩ t) then (1 : ℚ) else 0)) := by
    rw [← umean_equiv hmsgPayEquiv.symm, umean_prod]
    apply umean_congr; intro pos; apply umean_congr; intro t
    have hpos_ind : bgsCoveredList (List.ofFn (eF.symm (x, H))) (mkDecFromPay pos t) ↔
        OccFirewall.bgsCovered (fun i : f5MatchingAt97 x pos => mkDecFromPay ⟨0, by decide⟩ (H i.val))
          (mkDecFromPay ⟨0, by decide⟩ t) := by
      rw [bgsCoveredList_ofFn_iff]
      have heq_pos (j : Fin L97) : (eF.symm (x, H) j).pos = x j := rfl
      have hsub : ∀ i : {j : Fin L97 // (eF.symm (x, H) j).pos = (mkDecFromPay pos t).pos},
          i.val ∈ f5MatchingAt97 x pos := fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩
      have hsub' : ∀ i : f5MatchingAt97 x pos, (eF.symm (x, H) i.val).pos = (mkDecFromPay pos t).pos :=
        fun i => (Finset.mem_filter.mp i.property).2
      have hK (k : Nat) (ow : Owner) :
          KnownRev (fun i : {j : Fin L97 // (eF.symm (x, H) j).pos = (mkDecFromPay pos t).pos} =>
            eF.symm (x, H) i.val) k ow ↔
          KnownRev (fun i : f5MatchingAt97 x pos => mkDecFromPay ⟨0, by decide⟩ (H i.val)) k ow := by
        induction k generalizing ow with
        | zero =>
          simp only [KnownRev]
          constructor
          · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub i⟩, hi⟩
          · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub' i⟩, hi⟩
        | succ k ih =>
          unfold KnownRev; split_ifs
          · constructor
            · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub i⟩, hi⟩
            · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub' i⟩, hi⟩
          · apply or_congr
            · constructor
              · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub i⟩, hi⟩
              · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub' i⟩, hi⟩
            · exact forall_congr' fun y => ih (ow.shift y)
          · exact Iff.rfl
      unfold OccFirewall.bgsCovered coveredGuardedG coveredGuardedL coveredGLPhys Known
      refine and_congr ?_ (and_congr ?_ ?_)
      · apply forall_congr'; intro j
        constructor
        · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub i⟩, hi⟩
        · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub' i⟩, hi⟩
      · apply forall_congr'; intro j
        constructor
        · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub i⟩, hi⟩
        · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub' i⟩, hi⟩
      · apply forall_congr'; intro r; apply forall_congr'; intro hr5; apply forall_congr'; intro d
        apply or_congr
        · constructor
          · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub i⟩, hi⟩
          · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub' i⟩, hi⟩
        · apply forall_congr'; intro y; apply imp_congr_right; intro _
          exact hK _ _
    exact if_congr hpos_ind rfl rfl
  simp_rw [hinner]
  have hcomm1 : ∀ x : Fin L97 → Position,
      umean (Fin L97 → BgsPay) (fun H => umean Position fun pos => umean BgsPay fun t =>
        if OccFirewall.bgsCovered (fun i : f5MatchingAt97 x pos => mkDecFromPay ⟨0, by decide⟩ (H i.val))
            (mkDecFromPay ⟨0, by decide⟩ t) then (1 : ℚ) else 0) =
      umean Position (fun pos => f5Body (f5MatchingAt97 x pos)) := by
    intro x
    rw [← umean_prod (f := fun p : (Fin L97 → BgsPay) × Position => umean BgsPay fun t =>
          if OccFirewall.bgsCovered (fun i : f5MatchingAt97 x p.2 => mkDecFromPay ⟨0, by decide⟩ (p.1 i.val))
              (mkDecFromPay ⟨0, by decide⟩ t) then (1 : ℚ) else 0),
        ← umean_equiv (Equiv.prodComm Position (Fin L97 → BgsPay)), umean_prod]
    apply umean_congr; intro pos
    haveI : Nonempty BgsPay :=
      ⟨(((⟨0, by decide⟩, (0, r0WordEquiv ⟨0, by decide⟩),
          (0, rglWordEquiv ⟨0, by decide⟩), (0, rglWordEquiv ⟨0, by decide⟩),
          (0, rglWordEquiv ⟨0, by decide⟩), (0, rglWordEquiv ⟨0, by decide⟩)),
         (0, rgWordEquiv ⟨0, by decide⟩)),
        ((0, rglWordEquiv ⟨0, by decide⟩),
         ((0, rglWordEquiv ⟨0, by decide⟩),
          ((0, rglWordEquiv ⟨0, by decide⟩),
           ((0, rglWordEquiv ⟨0, by decide⟩),
            ((0, rglWordEquiv ⟨0, by decide⟩), (0, rlWordEquiv ⟨0, by decide⟩)))))))⟩
    have hclean :
        (umean (Fin L97 → BgsPay) fun b => umean BgsPay fun t =>
          if OccFirewall.bgsCovered
              (fun i : f5MatchingAt97 x ((Equiv.prodComm Position (Fin L97 → BgsPay)) (pos, b)).2 =>
                mkDecFromPay ⟨0, by decide⟩ (((Equiv.prodComm Position (Fin L97 → BgsPay)) (pos, b)).1 i.val))
            (mkDecFromPay ⟨0, by decide⟩ t) then (1 : ℚ) else 0) =
        umean (Fin L97 → BgsPay) fun b => umean BgsPay fun t =>
          if OccFirewall.bgsCovered (fun i : f5MatchingAt97 x pos => mkDecFromPay ⟨0, by decide⟩ (b i.val))
            (mkDecFromPay ⟨0, by decide⟩ t) then (1 : ℚ) else 0 :=
      umean_congr fun b => umean_congr fun t => if_congr Iff.rfl rfl rfl
    rw [hclean, umean_restrict_finset (f5MatchingAt97 x pos) (f := fun g : f5MatchingAt97 x pos → BgsPay =>
      umean BgsPay fun t =>
        if OccFirewall.bgsCovered (fun i : f5MatchingAt97 x pos => mkDecFromPay ⟨0, by decide⟩ (g i))
            (mkDecFromPay ⟨0, by decide⟩ t) then (1 : ℚ) else 0)]
    unfold f5Body
    have hcomm_ab : ∀ {A B : Type} (iA : Fintype A) (iB : Fintype B) (iBA : Fintype (B × A))
        (f1 : A → B → ℚ) (f2 : B × A → ℚ), (∀ a b, f1 a b = f2 (b, a)) →
        @umean A iA (fun a => @umean B iB (fun b => f1 a b)) = @umean (B × A) iBA f2 := by
      intro A B iA iB iBA f1 f2 hf
      have hsub : iBA = @instFintypeProd B A iB iA := Subsingleton.elim _ _
      subst hsub
      rw [@umean_prod B A iB iA, ← @umean_prod A B iA iB (fun p : A × B => f1 p.1 p.2),
        ← @umean_prod B A iB iA f2]
      refine (@umean_equiv (B × A) (A × B) (@instFintypeProd B A iB iA) (@instFintypeProd A B iA iB)
        (Equiv.prodComm B A) (fun p : A × B => f1 p.1 p.2)).symm.trans ?_
      exact umean_congr fun ⟨b, a⟩ => hf a b
    apply hcomm_ab
    intro a b
    exact if_congr Iff.rfl rfl rfl
  simp_rw [hcomm1]
  rw [← umean_prod (f := fun p : (Fin L97 → Position) × Position => f5Body (f5MatchingAt97 p.1 p.2)),
      ← umean_equiv (Equiv.prodComm Position (Fin L97 → Position)), umean_prod]
  rfl

private theorem ofReal_rLo_rat' :
    ENNReal.ofReal ((((Rates.rLoWeight : Nat) : ℚ) / (2 ^ 256 : ℚ) : ℚ) : ℝ) = Rates.rLo := by
  unfold Rates.rLo Rates.baseUnit
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, div_eq_mul_inv]

/-- **Coverage at the cap-set load, unkeyed gate `gl ≤ 1209`** (`BgsCover.f5_coverageBound` at `life := L97`). -/
theorem coverage97_base (gl : Nat) (hgl : gl ≤ GATE97) (n : Nat) (hn : n ≤ L97) :
    Pr[fun p : List HMsgDecoded × BitVec 256 =>
        hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
      do
        let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
        let x ← $ᵗ BitVec 256
        pure (hist, x)] ≤ Rates.rLo := by
  have hstep1 :
      Pr[fun p : List HMsgDecoded × BitVec 256 =>
          hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
        do
          let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
          let x ← $ᵗ BitVec 256
          pure (hist, x)] ≤
      Pr[fun p : List HMsgDecoded × BitVec 256 =>
          hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
        do
          let hist ← List.ofFn <$> ($ᵗ (Fin L97 → HMsgDecoded))
          let x ← $ᵗ BitVec 256
          pure (hist, x)] := by
    have hlife : n ≤ L97 := hn
    let eSplit : (Fin L97 → HMsgDecoded) ≃ (Fin n → HMsgDecoded) × (Fin (L97 - n) → HMsgDecoded) :=
      { toFun := fun f => (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩,
                           fun j => f ⟨n + j.val, by omega⟩)
        invFun := fun p i => if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩
        left_inv := fun f => by
          funext i; by_cases h : i.val < n <;> simp [h]
          congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun p => by
          apply Prod.ext
          · funext i; simp [i.isLt]
          · funext j
            have hnot : ¬ (n + j.val < n) := by omega
            simp only [hnot, ↓reduceDIte]
            apply congrArg p.2; apply Fin.ext; dsimp; omega }
    have hlaw :
        𝒮[(fun f : Fin L97 → HMsgDecoded => fun i : Fin n => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩) <$>
            ($ᵗ (Fin L97 → HMsgDecoded))] =
        𝒮[$ᵗ (Fin n → HMsgDecoded)] := by
      have he := evalSPMF_map_bijective_uniform_cross (Fin L97 → HMsgDecoded) eSplit eSplit.bijective
      have hp := congrArg (fun d => Prod.fst <$> d) he
      calc
        _ = 𝒮[Prod.fst <$> (eSplit <$> ($ᵗ (Fin L97 → HMsgDecoded)))] := by
          simp only [Functor.map_map, eSplit, Equiv.coe_fn_mk]
        _ = 𝒮[Prod.fst <$> ($ᵗ ((Fin n → HMsgDecoded) × (Fin (L97 - n) → HMsgDecoded)))] := by
          simpa only [evalSPMF_map] using hp
        _ = _ := evalSPMF_map_fst_uniformSample_prod
    have hbind :
        (do let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded)); let x ← $ᵗ BitVec 256; pure (hist, x)) =
        (($ᵗ (Fin n → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)) := by
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    have hbindL :
        (do let hist ← List.ofFn <$> ($ᵗ (Fin L97 → HMsgDecoded)); let x ← $ᵗ BitVec 256; pure (hist, x)) =
        (($ᵗ (Fin L97 → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)) := by
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    have hlaw_bind :
        𝒮[(($ᵗ (Fin n → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256))] =
        𝒮[(($ᵗ (Fin L97 → HMsgDecoded)) >>= fun f =>
          (fun x => (List.ofFn (fun i : Fin n => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩), x)) <$>
            ($ᵗ BitVec 256))] := by
      rw [evalSPMF_bind, ← hlaw, ← evalSPMF_bind, bind_map_left]
    rw [hbind, hbindL]
    have hpeq :
        Pr[fun p : List HMsgDecoded × BitVec 256 =>
            hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
          ($ᵗ (Fin n → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)] =
        Pr[fun p : List HMsgDecoded × BitVec 256 =>
            hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
          ($ᵗ (Fin L97 → HMsgDecoded)) >>= fun f =>
            (fun x => (List.ofFn (fun i : Fin n => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩), x)) <$>
              ($ᵗ BitVec 256)] := by
      simp only [probEvent_def, hlaw_bind]
    rw [hpeq, probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
    apply expectedValue_mono; intro f
    rw [probEvent_map, probEvent_map]
    apply probEvent_mono; intro x _ ⟨ha, hc⟩
    refine ⟨ha, bgsCoveredList_mono ?_ hc⟩
    intro d hd
    rw [List.mem_ofFn] at hd ⊢
    obtain ⟨i, rfl⟩ := hd
    exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩, rfl⟩
  refine hstep1.trans ?_
  have hbindL :
      (do let hist ← List.ofFn <$> ($ᵗ (Fin L97 → HMsgDecoded)); let x ← $ᵗ BitVec 256; pure (hist, x)) =
      (($ᵗ (Fin L97 → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)) := by
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
  rw [hbindL, probEvent_bind_eq_expectedValue]
  have hper (f : Fin L97 → HMsgDecoded) :
      Pr[fun p : List HMsgDecoded × BitVec 256 =>
          hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
          (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)] =
      ENNReal.ofReal ((((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
        umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0) : ℚ) : ℝ) := by
    rw [probEvent_map]
    dsimp only [Function.comp_def]
    exact prob_hmsgAcceptGL_pred gl (le_trans hgl (by decide)) (fun d => bgsCoveredList (List.ofFn f) d)
  have havg :
      expectedValue ($ᵗ (Fin L97 → HMsgDecoded)) (fun f =>
        Pr[fun p : List HMsgDecoded × BitVec 256 =>
            hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
            (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)]) =
      ENNReal.ofReal ((((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
        umean (Fin L97 → HMsgDecoded) (fun f =>
          umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0)) : ℚ) : ℝ) := by
    rw [expectedValue, tsum_fintype]
    have hterm : ∀ f : Fin L97 → HMsgDecoded,
        Pr[= f | ($ᵗ (Fin L97 → HMsgDecoded))] *
          Pr[fun p : List HMsgDecoded × BitVec 256 =>
              hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
            (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)] =
        (Fintype.card (Fin L97 → HMsgDecoded) : ENNReal)⁻¹ *
          ENNReal.ofReal ((((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
            umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0) : ℚ) : ℝ) := by
      intro f; rw [probOutput_uniformSample, hper f]
    rw [Finset.sum_congr rfl (fun f _ => hterm f), ← Finset.mul_sum]
    have hnn (f : Fin L97 → HMsgDecoded) :
        0 ≤ ((((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
          umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0) : ℚ) : ℝ) := by
      exact_mod_cast mul_nonneg (by positivity)
        (umean_nonneg fun d => by split_ifs <;> norm_num)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun f _ => hnn f)]
    have hcard_pos : 0 < Fintype.card (Fin L97 → HMsgDecoded) := Fintype.card_pos
    rw [show ((Fintype.card (Fin L97 → HMsgDecoded) : ENNReal)⁻¹) =
        ENNReal.ofReal ((Fintype.card (Fin L97 → HMsgDecoded) : ℝ)⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hcard_pos), ENNReal.ofReal_natCast]]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply congrArg ENNReal.ofReal
    have hrat :
        ((Fintype.card (Fin L97 → HMsgDecoded) : ℚ)⁻¹ *
          ∑ f : Fin L97 → HMsgDecoded,
            ((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
              umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0)) =
        ((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
          umean (Fin L97 → HMsgDecoded) (fun f =>
            umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0)) := by
      rw [← Finset.mul_sum, umean_def_eq']
      ring
    have hratR := congrArg (fun q : ℚ => (q : ℝ)) hrat
    simpa only [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum] using hratR
  rw [havg, umean_L97_covered_eq, ← ofReal_rLo_rat']
  apply ENNReal.ofReal_le_ofReal
  have hgate :
      ((accL gl : ℚ) / (2 ^ 256 : ℚ)) * umean Position f5PhysicalCoverage97 ≤
      ((Rates.rLoWeight : Nat) : ℚ) / (2 ^ 256 : ℚ) := by
    rw [← umean_mul_left]
    calc umean Position (fun pos => ((accL gl : ℚ) / (2 ^ 256 : ℚ)) * f5PhysicalCoverage97 pos)
        ≤ umean Position (fun _ => ((OccDP.rLoWeight35 : Nat) : ℚ) / (2 ^ 256 : ℚ)) :=
          umean_mono (f5_coverage_gate97_le gl hgl)
      _ = ((Rates.rLoWeight : Nat) : ℚ) / (2 ^ 256 : ℚ) := umean_const Position _
  exact_mod_cast hgate

/-! ## 5. The keyed gc gate -/

/-- `GateCarry.card_hmsgAcceptT` at gate `gl`: the relabeling involution keeps the decoded tuple. -/
theorem card_hmsgAcceptTGL (gl : Nat) (tgt : Nat → Nat) (P : HMsgDecoded → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptTGL gl tgt x = true ∧ P (decodeHMsg x))).card =
      (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptGL gl x = true ∧ P (decodeHMsg x))).card := by
  refine Finset.card_bij (fun x _ => gcXor (tgt (decodeHMsg x).pos.val) x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [decodeHMsg_gcXor]
    exact hx
  · intro a _ b _ hab
    have := congrArg (fun x : BitVec 256 => gcXor (tgt (decodeHMsg x).pos.val) x) hab
    simpa only [decodeHMsg_gcXor, gcXor_gcXor] using this
  · intro y hy
    refine ⟨gcXor (tgt (decodeHMsg y).pos.val) y, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      unfold hmsgAcceptTGL
      rw [decodeHMsg_gcXor, gcXor_gcXor]
      exact hy
    · simp only [decodeHMsg_gcXor, gcXor_gcXor]

theorem keyed_point97 (gl : Nat) (tgt : Nat → Nat) (hist : List HMsgDecoded) :
    Pr[fun x : BitVec 256 => hmsgAcceptTGL gl tgt x = true ∧ bgsCoveredList hist (decodeHMsg x) |
      ($ᵗ BitVec 256)] =
    Pr[fun x : BitVec 256 => hmsgAcceptGL gl x = true ∧ bgsCoveredList hist (decodeHMsg x) |
      ($ᵗ BitVec 256)] := by
  classical
  rw [probEvent_uniformSample, probEvent_uniformSample]
  have hc := card_hmsgAcceptTGL gl tgt (fun d => bgsCoveredList hist d)
  simp only [hc]

/-- **`coverage97`**: at every gate `gl ≤ 1209` (keyed by any gc target) and for every history length up to the cap-set
load `L97 = 2^40 + 2^31 + 2^20`, a fresh accepted answer is covered with probability `≤ Rates.rLo`. -/
theorem coverage97 (gl : Nat) (hgl : gl ≤ GATE97) (tgt : Nat → Nat) (n : Nat) (hn : n ≤ L97) :
    Pr[fun p : List HMsgDecoded × BitVec 256 =>
        hmsgAcceptTGL gl tgt p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
      do
        let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
        let x ← $ᵗ BitVec 256
        pure (hist, x)] ≤ Rates.rLo := by
  refine le_trans (le_of_eq ?_) (coverage97_base gl hgl n hn)
  rw [probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
  congr 1
  funext hist
  simp only [bind_pure_comp, probEvent_map, Function.comp_def]
  exact keyed_point97 gl tgt hist

end ShrincsGolfCandidate.F5_2871.Salt97.Cover97
