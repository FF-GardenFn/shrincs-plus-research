import ShrincsGolfCandidate.F5_2871.SecCoverage
import ShrincsGolfCandidate.F5_2871.Salt97.AdaptivePoissonDom
import ShrincsGolfCandidate.F5_2871.Salt97.EarlyChernoff
import ShrincsGolfCandidate.F5_2871.Salt97.GateA
import ShrincsGolfCandidate.F5_2871.Salt97.Cover97

/-!
# SALT97: the flag-at-query coupling (statement + proof skeleton)

Salt `129 → 97` bits on the
GLR+gc tree. The short salt lives in a finite additive group `G` (`ZMod 2^97`); the
signer of `m` walks `R₀ + i • d` (`d = 1`: counter mode, an ADD instead of F5's XOR fold) for
`i < WALK = 2^25` and outputs the first salt whose `H_msg` answer passes the gc signer gate
`hmsgAcceptT tgt`.

**Flag.** A raw `H_msg` query on `(x, m)` is *flagged* iff `x` is the signer's accepted salt of `m`
and `m` has not been signed yet, for EVERY queried message (signed later or never). F5 instead draws
the signer's row only at the first signing (`SecAdvanceBase.signFrom`) and bills a predicted row as a
loss (`SecAdvance.advanceRate = rHi` per raw query); that bill is what forces the 129-bit salt.

**New game.** The flag is decided when the raw query is answered, by a coin with the posterior
`flagProb` (§2). A flagged answer is read from an early tape `e[0..EARLY_CAP)` (iid uniform accepted
answers). Signing a flagged message replays that cell; signing an unflagged one draws a fresh
signing-tape row conditioned on the memo exactly as today (`SecAdvance.effective` /
`Selective.transplant`). The cap set is signing tape ++ early tape, so `CoverageBound` is needed up
to `CAP_LOAD = 2^40 + EARLY_CAP` (Gate A, `coverage97`).

**Three charges replace the advance fee** (first moments only, no second-moment certificate):
* (C1) an unflagged fresh raw query: `SecCoverage.density` of the cap set (its answer is independent
  of both tapes; the flag coin reads acceptance bits only);
* (C2) more than `EARLY_CAP` flags: `≤ 2^-367` unconditionally (`flag_count_tail`, from the ported
  `AdaptivePoissonDom` on the game tree closed by final signings, `extendFinal`, and `EarlyChernoff`);
* (C3) a flagged query covered by the rest of the cap set: `≤ WALK / (|G| − WALK·n_m) · density`
  pointwise (`flagProb_le`).

The top bound `salt97_bound` is PROVED from these charges (union bound; the rate fact is
`flagRate_le_rHi`). No `sorry`: `coverage97` (Gate A at the cap-set load) is proved in `Cover97`.
-/

namespace ShrincsGolfCandidate.F5_2871.Salt97

open ShrincsGolf Requests BgsCode OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

/-! ## 0. Parameters (design values) -/

/-- Walk cap: the signer tries `2^25` salts (F5's `FTS_MAX_CTR + 1`). -/
abbrev WALK : Nat := 2 ^ 25
/-- Early-tape length `N = 2^31 + 2^20` (the 0dd17b80 cap). -/
abbrev EARLY_CAP : Nat := 2 ^ 31 + 2 ^ 20
/-- Cap-set length: signing tape (`LIFETIME = 2^40`) plus early tape. -/
abbrev CAP_LOAD : Nat := 2 ^ 40 + EARLY_CAP
/-- Gate limit of the short-salt point on GLR's tables: the largest gate pricing at the cap-set load
(`GateA.priced97` / `GateA.not_priced97_1890`, kernel; coverage +0.0225 bit absorbed at 1919 → 1889). -/
abbrev GATE_LIM97 : Nat := GateA.GATE97

/-! ## 1. The counter-mode walk (scheme-independent) -/

section Walk

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Counter-mode offsets `i • d`. -/
def off (d : G) (i : Nat) : G := i • d

/-- The signer's accepted salt (0dd17b80 `ShortR.firstAccepted`, cap `WALK`). -/
def honest (d : G) (A : G → Bool) (r0 : G) : Option G :=
  ShortR.firstAccepted (off d) WALK A r0

/-- The starts from which the walk reaches `x`. -/
def reachers (d x : G) : Finset G :=
  (Finset.range WALK).image (fun i => x - i • d)

theorem card_reachers_le (d x : G) : (reachers d x).card ≤ WALK :=
  Finset.card_image_le.trans (by simp)

/-- The accepted salt `x` is reached from one of its `WALK` reachers. -/
theorem mem_reachers_of_honest (d : G) (A : G → Bool) (r0 x : G) (h : honest d A r0 = some x) :
    r0 ∈ reachers d x := by
  unfold honest ShortR.firstAccepted at h
  cases hf : (List.range WALK).find? (fun i => A (r0 + off d i)) with
  | none => simp [hf] at h
  | some i =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hi : i ∈ List.range WALK := List.mem_of_find?_eq_some hf
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (List.mem_range.mp hi), ?_⟩
    rw [← h]
    simp [off]

end Walk

/-! ## 2. The flag coin: posterior of "this query is the accepted salt" -/

section Posterior

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [SampleableType G] [SampleableType (G → BitVec 256)]

/-- The adversary's memo for one message: answers of the salts already queried on it. -/
abbrev Memo (G : Type) := G → Option (BitVec 256)

/-- Answers as seen through the memo. -/
def viewAns (memo : Memo G) (ans : G → BitVec 256) : G → BitVec 256 :=
  fun y => (memo y).getD (ans y)

/-- Eager reference law of one message: `R₀` uniform and every `H_msg` answer uniform. -/
noncomputable def refMsg : ProbComp (G × (G → BitVec 256)) := do
  let r0 ← $ᵗ G
  let ans ← $ᵗ (G → BitVec 256)
  pure (r0, ans)

/-- The signer's accepted salt under the gc gate, queried salts read through the memo. -/
def honestOf (tgt : Nat → Nat) (d : G) (memo : Memo G) (z : G × (G → BitVec 256)) : Option G :=
  honest d (fun u => hmsgAcceptT tgt (viewAns memo z.2 u)) z.1

/-- Salts already queried in a memo. -/
def queried (memo : Memo G) : Finset G := Finset.univ.filter fun y => (memo y).isSome = true

/-- No salt of `earlier` is the accepted salt under the view `view`. -/
def NoHitAmong (tgt : Nat → Nat) (d : G) (view : Memo G) (earlier : Finset G)
    (z : G × (G → BitVec 256)) : Prop :=
  ∀ y ∈ earlier, honestOf tgt d view z ≠ some y

/-- **The flag coin.** Given the current memo (which holds the answer of the just-queried salt `x`)
and no earlier flag on the message (no salt queried before `x` is the accepted salt), the posterior
probability that `x` is the accepted salt. -/
noncomputable def flagProb (tgt : Nat → Nat) (d : G) (memo : Memo G) (x : G) : ℝ≥0∞ :=
  Pr[fun z => honestOf tgt d memo z = some x ∧ NoHitAmong tgt d memo ((queried memo).erase x) z |
      refMsg] /
    Pr[fun z => NoHitAmong tgt d memo ((queried memo).erase x) z | refMsg]

/-- Querying a fresh salt `x` adds exactly `x` to the queried set. -/
theorem queried_update_erase (memo : Memo G) (x : G) (hx : memo x = none) (y : BitVec 256) :
    (queried (Function.update memo x (some y))).erase x = queried memo := by
  ext u
  by_cases hu : u = x
  · subst hu; simp [queried, hx]
  · simp [queried, Function.update_of_ne hu, hu]

omit [DecidableEq G] in
/-- The first marginal of the reference law is the uniform start `R₀`. -/
theorem refMsg_fst : 𝒮[Prod.fst <$> (refMsg : ProbComp (G × (G → BitVec 256)))] = 𝒮[$ᵗ G] := by
  simp only [refMsg, map_bind, map_pure]
  apply evalSPMF_ext
  intro r
  rw [probOutput_bind_eq_tsum]
  simp only [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  simp only [← probOutput_bind_eq_tsum, bind_pure]

/-- Probability that the start lies in a set `S`: `|S| / |G|`. -/
theorem prob_fst_mem (S : Finset G) :
    Pr[fun z => z.1 ∈ S | (refMsg : ProbComp (G × (G → BitVec 256)))] =
      (S.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞) := by
  have h1 : Pr[fun z => z.1 ∈ S | (refMsg : ProbComp (G × (G → BitVec 256)))] =
      Pr[fun r => r ∈ S | Prod.fst <$> (refMsg : ProbComp (G × (G → BitVec 256)))] := by
    rw [probEvent_map]
    rfl
  have h2 : Pr[fun r => r ∈ S | Prod.fst <$> (refMsg : ProbComp (G × (G → BitVec 256)))] =
      Pr[fun r => r ∈ S | ($ᵗ G)] := by
    simp only [probEvent_def, refMsg_fst]
  rw [h1, h2, probEvent_uniformSample]
  simp

/-- **(C3), pointwise.** `Pr[flag | state] ≤ WALK / (|G| − WALK·n_m)`, where `n_m` bounds the salts
already queried on the message (besides `x`). -/
theorem flagProb_le (tgt : Nat → Nat) (d : G) (memo : Memo G) (x : G) (nm : Nat)
    (hnm : ((queried memo).erase x).card ≤ nm) (room : WALK * nm < Fintype.card G) :
    flagProb tgt d memo x ≤ (WALK : ℝ≥0∞) / ((Fintype.card G - WALK * nm : Nat) : ℝ≥0∞) := by
  classical
  set M' : Finset G := (queried memo).erase x with hM'
  set U : Finset G := M'.biUnion (fun y => reachers d y) with hU
  have hpos : (Fintype.card G : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : G)⟩).ne'
  have htop : (Fintype.card G : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  -- numerator: the accepted salt `x` is reached only from its `WALK` reachers
  have hnum : Pr[fun z => honestOf tgt d memo z = some x ∧ NoHitAmong tgt d memo M' z |
      (refMsg : ProbComp (G × (G → BitVec 256)))] ≤ (WALK : ℝ≥0∞) / Fintype.card G := by
    calc _ ≤ Pr[fun z => z.1 ∈ reachers d x | (refMsg : ProbComp (G × (G → BitVec 256)))] :=
          probEvent_mono fun z _ h => mem_reachers_of_honest d _ z.1 x h.1
      _ = ((reachers d x).card : ℝ≥0∞) / Fintype.card G := prob_fst_mem _
      _ ≤ (WALK : ℝ≥0∞) / Fintype.card G := by
          gcongr
          exact_mod_cast card_reachers_le d x
  -- denominator: off the `≤ WALK·nm` starts reaching an earlier salt, no earlier query was the accepted salt
  have hcardU : U.card ≤ WALK * nm := by
    calc U.card ≤ ∑ y ∈ M', (reachers d y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ M', WALK := Finset.sum_le_sum fun y _ => card_reachers_le d y
      _ = M'.card * WALK := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ nm * WALK := Nat.mul_le_mul_right _ hnm
      _ = WALK * nm := Nat.mul_comm _ _
  have hden : ((Fintype.card G - WALK * nm : ℕ) : ℝ≥0∞) / Fintype.card G ≤
      Pr[fun z => NoHitAmong tgt d memo M' z | (refMsg : ProbComp (G × (G → BitVec 256)))] := by
    calc ((Fintype.card G - WALK * nm : ℕ) : ℝ≥0∞) / Fintype.card G
        ≤ ((Uᶜ).card : ℝ≥0∞) / Fintype.card G := by
          gcongr
          rw [Finset.card_compl]
          exact_mod_cast Nat.sub_le_sub_left hcardU _
      _ = Pr[fun z => z.1 ∈ Uᶜ | (refMsg : ProbComp (G × (G → BitVec 256)))] := (prob_fst_mem _).symm
      _ ≤ Pr[fun z => NoHitAmong tgt d memo M' z | (refMsg : ProbComp (G × (G → BitVec 256)))] := by
          refine probEvent_mono fun z _ hz => ?_
          intro y hy hxy
          have hzU : z.1 ∈ U := Finset.mem_biUnion.mpr ⟨y, hy, mem_reachers_of_honest d _ z.1 y hxy⟩
          exact (Finset.mem_compl.mp hz) hzU
  -- divide
  unfold flagProb
  calc _ ≤ ((WALK : ℝ≥0∞) / Fintype.card G) /
        (((Fintype.card G - WALK * nm : ℕ) : ℝ≥0∞) / Fintype.card G) := ENNReal.div_le_div hnum hden
    _ = (WALK : ℝ≥0∞) / ((Fintype.card G - WALK * nm : ℕ) : ℝ≥0∞) := by
        have hinv : ((((Fintype.card G - WALK * nm : ℕ) : ℝ≥0∞)) * (Fintype.card G : ℝ≥0∞)⁻¹)⁻¹ =
            (((Fintype.card G - WALK * nm : ℕ) : ℝ≥0∞))⁻¹ * (Fintype.card G : ℝ≥0∞) := by
          rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hpos)) (Or.inr (ENNReal.inv_ne_zero.mpr htop)),
            inv_inv]
        simp only [div_eq_mul_inv]
        rw [hinv]
        calc (WALK : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ *
              ((((Fintype.card G - WALK * nm : ℕ) : ℝ≥0∞))⁻¹ * (Fintype.card G : ℝ≥0∞))
            = (WALK : ℝ≥0∞) * (((Fintype.card G - WALK * nm : ℕ) : ℝ≥0∞))⁻¹ *
              ((Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card G : ℝ≥0∞)) := by ring
          _ = (WALK : ℝ≥0∞) * (((Fintype.card G - WALK * nm : ℕ) : ℝ≥0∞))⁻¹ := by
              rw [ENNReal.inv_mul_cancel hpos htop, mul_one]

/-- The reference law integrates the start first. -/
theorem prob_refMsg (P : G × (G → BitVec 256) → Prop) :
    Pr[P | (refMsg : ProbComp (G × (G → BitVec 256)))] =
      expectedValue ($ᵗ G) (fun r0 => Pr[fun ans => P (r0, ans) | ($ᵗ (G → BitVec 256))]) := by
  classical
  unfold refMsg
  rw [probEvent_bind_eq_expectedValue]
  congr 1
  funext r0
  rw [probEvent_bind_eq_expectedValue]
  simp only [probEvent_pure]
  exact SecCoverage.mean_indicator _ _

/-- **Coordinate independence of the uniform answer function.** An event that does not read `ans x`
factors against `ans x = y`. -/
theorem factor_coord (x : G) (y : BitVec 256) (F : G × (G → BitVec 256) → Prop)
    (hF : ∀ r0 ans c, F (r0, Function.update ans x c) ↔ F (r0, ans)) :
    Pr[fun z => z.2 x = y ∧ F z | (refMsg : ProbComp (G × (G → BitVec 256)))] =
      Pr[= y | ($ᵗ BitVec 256)] * Pr[F | (refMsg : ProbComp (G × (G → BitVec 256)))] := by
  classical
  have inner : ∀ r0 : G,
      Pr[fun ans : G → BitVec 256 => ans x = y ∧ F (r0, ans) | ($ᵗ (G → BitVec 256))] =
        Pr[= y | ($ᵗ BitVec 256)] *
          Pr[fun ans : G → BitVec 256 => F (r0, ans) | ($ᵗ (G → BitVec 256))] := by
    intro r0
    have hfiber : ∀ c : BitVec 256,
        ((Finset.univ.filter fun ans : G → BitVec 256 => F (r0, ans)).filter fun ans => ans x = c).card =
          (Finset.univ.filter fun ans : G → BitVec 256 => ans x = y ∧ F (r0, ans)).card := by
      intro c
      refine Finset.card_nbij' (fun ans => Function.update ans x y) (fun ans => Function.update ans x c)
        ?_ ?_ ?_ ?_
      · intro ans h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
          Finset.mem_filter] at h ⊢
        exact ⟨by simp, (hF r0 ans y).mpr h.1⟩
      · intro ans h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
          Finset.mem_filter] at h ⊢
        exact ⟨(hF r0 ans c).mpr h.2, by simp⟩
      · intro ans h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
          Finset.mem_filter] at h
        dsimp only
        rw [Function.update_idem]
        exact Function.update_eq_self_iff.mpr h.2.symm
      · intro ans h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
          Finset.mem_filter] at h
        dsimp only
        rw [Function.update_idem]
        exact Function.update_eq_self_iff.mpr h.1.symm
    have hfib : (Finset.univ.filter fun ans : G → BitVec 256 => F (r0, ans)).card =
        Fintype.card (BitVec 256) *
          (Finset.univ.filter fun ans : G → BitVec 256 => ans x = y ∧ F (r0, ans)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun ans : G → BitVec 256 => ans x) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.sum_congr rfl (fun c _ => hfiber c), Finset.sum_const,
        Finset.card_univ, smul_eq_mul]
    have hK0 : (Fintype.card (BitVec 256) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hKt : (Fintype.card (BitVec 256) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [probEvent_uniformSample, probEvent_uniformSample, probOutput_uniformSample, hfib, Nat.cast_mul,
      mul_div_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hK0 hKt, one_mul]
  rw [prob_refMsg, prob_refMsg, ← EarlyTail.ev_const_mul]
  congr 1
  funext r0
  exact inner r0

/-- On `ans x = y`, the views through `memo` and through `memo[x ↦ y]` agree. -/
theorem viewAns_update_of_eq (memo : Memo G) (x : G) (hx : memo x = none) (y : BitVec 256)
    (ans : G → BitVec 256) (hy : ans x = y) :
    viewAns memo ans = viewAns (Function.update memo x (some y)) ans := by
  funext u
  by_cases hu : u = x
  · subst hu; simp [viewAns, hx, hy]
  · simp [viewAns, Function.update_of_ne hu]

/-- The view through `memo[x ↦ y]` does not read `ans x`. -/
theorem viewAns_update_ans (memo : Memo G) (x : G) (y c : BitVec 256) (ans : G → BitVec 256) :
    viewAns (Function.update memo x (some y)) (Function.update ans x c) =
      viewAns (Function.update memo x (some y)) ans := by
  funext u
  by_cases hu : u = x
  · subst hu; simp [viewAns]
  · simp [viewAns, Function.update_of_ne hu]

theorem honestOf_update_ans (tgt : Nat → Nat) (d : G) (memo : Memo G) (x : G) (y c : BitVec 256)
    (r0 : G) (ans : G → BitVec 256) :
    honestOf tgt d (Function.update memo x (some y)) (r0, Function.update ans x c) =
      honestOf tgt d (Function.update memo x (some y)) (r0, ans) := by
  unfold honestOf
  simp only
  rw [viewAns_update_ans]

theorem honestOf_update_of_eq (tgt : Nat → Nat) (d : G) (memo : Memo G) (x : G) (hx : memo x = none)
    (y : BitVec 256) (z : G × (G → BitVec 256)) (hy : z.2 x = y) :
    honestOf tgt d memo z = honestOf tgt d (Function.update memo x (some y)) z := by
  unfold honestOf
  rw [viewAns_update_of_eq memo x hx y z.2 hy]

/-- **Flag coupling, one query (law preservation of the coin).** In the eager reference, conditioned on
no earlier flag, "the queried salt `x` answers `y` and is the accepted salt" has mass
`Pr[ans x = y] · flagProb(memo[x ↦ y], x) · Pr[no earlier flag | memo[x ↦ y]]`, while "answers `y`"
has mass `Pr[ans x = y] · Pr[no earlier flag | memo[x ↦ y]]` (`answer_marginal`). So deciding the flag
when the query is answered, with the coin `flagProb` on the extended memo, reproduces the eager law. -/
theorem flag_bayes (tgt : Nat → Nat) (d : G) (memo : Memo G) (x : G) (hx : memo x = none)
    (y : BitVec 256) :
    Pr[fun z => z.2 x = y ∧ honestOf tgt d memo z = some x ∧ NoHitAmong tgt d memo (queried memo) z |
        refMsg] =
      Pr[= y | ($ᵗ BitVec 256)] * (flagProb tgt d (Function.update memo x (some y)) x *
        Pr[fun z => NoHitAmong tgt d (Function.update memo x (some y)) (queried memo) z | refMsg]) := by
  have hev : (fun z : G × (G → BitVec 256) => z.2 x = y ∧ honestOf tgt d memo z = some x ∧
      NoHitAmong tgt d memo (queried memo) z) =
      (fun z => z.2 x = y ∧ (honestOf tgt d (Function.update memo x (some y)) z = some x ∧
        NoHitAmong tgt d (Function.update memo x (some y)) (queried memo) z)) := by
    funext z
    apply propext
    constructor
    · rintro ⟨hy, hh, hn⟩
      refine ⟨hy, ?_, ?_⟩
      · rw [← honestOf_update_of_eq tgt d memo x hx y z hy]; exact hh
      · intro u hu; rw [← honestOf_update_of_eq tgt d memo x hx y z hy]; exact hn u hu
    · rintro ⟨hy, hh, hn⟩
      refine ⟨hy, ?_, ?_⟩
      · rw [honestOf_update_of_eq tgt d memo x hx y z hy]; exact hh
      · intro u hu; rw [honestOf_update_of_eq tgt d memo x hx y z hy]; exact hn u hu
  rw [hev, factor_coord x y _ (fun r0 ans c => by
    simp only [NoHitAmong, honestOf_update_ans tgt d memo x y c r0 ans])]
  congr 1
  -- `flagProb · Pr[NoHit] = Pr[accepted at x ∧ NoHit]`
  have herase : (queried (Function.update memo x (some y))).erase x = queried memo :=
    queried_update_erase memo x hx y
  unfold flagProb
  rw [herase]
  by_cases h0 : Pr[fun z => NoHitAmong tgt d (Function.update memo x (some y)) (queried memo) z |
      (refMsg : ProbComp (G × (G → BitVec 256)))] = 0
  · have hz : Pr[fun z => honestOf tgt d (Function.update memo x (some y)) z = some x ∧
        NoHitAmong tgt d (Function.update memo x (some y)) (queried memo) z |
        (refMsg : ProbComp (G × (G → BitVec 256)))] = 0 :=
      nonpos_iff_eq_zero.mp ((probEvent_mono fun z _ h => h.2).trans h0.le)
    rw [h0, hz, mul_zero]
  · rw [ENNReal.div_mul_cancel h0 (ne_top_of_le_ne_top ENNReal.one_ne_top probEvent_le_one)]

/-- The answer marginal: seeing `y` at a fresh `x` with no earlier flag has mass
`Pr[ans x = y] · Pr[no earlier flag | memo[x ↦ y]]` (same factorization as `flag_bayes`). -/
theorem answer_marginal (tgt : Nat → Nat) (d : G) (memo : Memo G) (x : G) (hx : memo x = none)
    (y : BitVec 256) :
    Pr[fun z => z.2 x = y ∧ NoHitAmong tgt d memo (queried memo) z | refMsg] =
      Pr[= y | ($ᵗ BitVec 256)] *
        Pr[fun z => NoHitAmong tgt d (Function.update memo x (some y)) (queried memo) z | refMsg] := by
  have hev : (fun z : G × (G → BitVec 256) => z.2 x = y ∧ NoHitAmong tgt d memo (queried memo) z) =
      (fun z => z.2 x = y ∧ NoHitAmong tgt d (Function.update memo x (some y)) (queried memo) z) := by
    funext z
    apply propext
    constructor
    · rintro ⟨hy, hn⟩
      exact ⟨hy, fun u hu => by rw [← honestOf_update_of_eq tgt d memo x hx y z hy]; exact hn u hu⟩
    · rintro ⟨hy, hn⟩
      exact ⟨hy, fun u hu => by rw [honestOf_update_of_eq tgt d memo x hx y z hy]; exact hn u hu⟩
  rw [hev, factor_coord x y _ (fun r0 ans c => by
    simp only [NoHitAmong, honestOf_update_ans tgt d memo x y c r0 ans])]

end Posterior

/-! ## 3. (C2) The flag count is Poisson dominated; its cap tail is `2^-367` -/

section Count

open AdaptivePoissonDom

variable {M : Type} [Fintype M] [DecidableEq M]
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- Close a game tree by signing every message (in list order) at each leaf. Flags of an
unsigned-forever message become early hits at its virtual final signing. -/
def signAll : List M → GTree M G Ω
  | [] => .leaf
  | m :: ms => .sign m (fun _ => signAll ms)

/-- The game tree extended by final signings of `ms` at every leaf. -/
def extendFinal (ms : List M) : GTree M G Ω → GTree M G Ω
  | .leaf => signAll ms
  | .query m x k => .query m x (fun b => extendFinal ms (k b))
  | .sign m k => .sign m (fun o => extendFinal ms (k o))

theorem qb_signAll (ms : List M) : qb (signAll (G := G) (Ω := Ω) ms) = 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [signAll, qb, ih]
    exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Nat.zero_le _)

/-- Final signings add no `H_msg` query, so the query bound `Q` of the tree is unchanged. -/
theorem qb_extendFinal (ms : List M) (t : GTree M G Ω) : qb (extendFinal ms t) = qb t := by
  induction t with
  | leaf => exact qb_signAll ms
  | query m x k ih => simp only [extendFinal, qb, ih]
  | sign m k ih => simp only [extendFinal, qb, ih]

/-- **(C2) input, tree level: factorial moments of the flag count.** For any adaptive game tree
with at most `Q` raw `H_msg` queries on every path, the early-hit count of the tree closed by final
signings (every flag, signed later or never, is an early hit at its first real or virtual signing)
has the `Bin(Q, (2 − p)|L|/(n|G|))` factorial moments. PROVED from the ported `AdaptivePoissonDom`. -/
theorem flags_FM_tree (d : G) (T : ℕ) {n : ℕ} (L : Finset (Fin n)) {p : ℝ} (hn : 0 < n) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (ms : List M) (t : GTree M G (Ans n)) {Q : ℕ} (hQ : qb t ≤ Q) :
    AdaptiveEarlyHitBound (P0 (νA p n)) (earlyHitsL d T L (extendFinal ms t)) Q
      ((2 - p) * L.card / (n * Fintype.card G)) :=
  adaptiveEarlyHitBound_game d T L hn hp0 hp1 (extendFinal ms t) (by rw [qb_extendFinal]; exact hQ)

/-- **(C2).** With `Q·q ≤ 2^31` (design: `Q < 2^127`, `q = (2 − p)/2^97`), more than `EARLY_CAP`
flags happen with probability `≤ 2^-367`. PROVED from the ported `EarlyChernoff`. -/
theorem flag_count_tail {α : Type} {game : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (fm : EarlyTail.FMHyp game K Q q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 31) :
    Pr[fun z => EARLY_CAP < K z | game] ≤ (2 ^ 367 : ℝ≥0∞)⁻¹ :=
  (EarlyTail.tail_cap_le fm hq hQq).trans EarlyTail.ofReal_exp_neg255_le

end Count

/-! ## 4. (C1) / Gate A: coverage of the cap set -/

section Coverage

variable {tgt : Nat → Nat}

/-- Coverage certificate at the cap-set load (`n ≤ 2^40 + EARLY_CAP`), gate `GATE_LIM97`, rate `r`
(`Cover97.hmsgAcceptTGL gl tgt` is `hmsgAcceptT tgt` with the gate at `gl`). -/
def CoverageBound97 (tgt : Nat → Nat) (r : ℝ≥0∞) : Prop :=
  ∀ n, n ≤ CAP_LOAD →
    Pr[fun p : List HMsgDecoded × BitVec 256 =>
        Cover97.hmsgAcceptTGL GATE_LIM97 tgt p.2 = true ∧ BgsCover.bgsCoveredList p.1 (decodeHMsg p.2) |
      do
        let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
        let x ← $ᵗ BitVec 256
        pure (hist, x)] ≤ r

/-- **Gate A (PROVED).** At `GATE_LIM97 = 1889` the cap-set coverage fits `Rates.rLo`
(`Cover97.coverage97`: the `BgsCover` / `OccComplete` chain at load `L97` with the generalised mass, priced by the
kernel certificate `GateA.priced97`). -/
theorem coverage97 (tgt : Nat → Nat) : CoverageBound97 tgt Rates.rLo := by
  intro n hn
  exact Cover97.coverage97 GATE_LIM97 le_rfl tgt n (le_of_le_of_eq hn (by decide))

/-- **(C1), per raw query.** A fresh answer read through the unflagged branch is a uniform answer
independent of the cap history, so its coverage probability is the density of the cap set. -/
theorem unflagged_charge (hist : List HMsgDecoded) :
    Pr[fun y : BitVec 256 => (hmsgAcceptT tgt) y = true ∧ BgsCover.bgsCoveredList hist (decodeHMsg y) |
      ($ᵗ BitVec 256)] ≤ SecCoverage.density tgt hist :=
  le_rfl

open Classical in
/-- **(C3), per raw query.** The flagged-and-covered mass of one fresh query is at most the pointwise
flag bound times the density of the cap set: `flagProb_le` pointwise (the memo minus `x` is the
earlier memo), then the remaining mean of the covered indicator is `SecCoverage.density`. -/
theorem flagged_charge {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [SampleableType G] [SampleableType (G → BitVec 256)]
    (d : G) (memo : Memo G) (x : G) (hx : memo x = none) (nm : Nat)
    (hnm : (queried memo).card ≤ nm) (room : WALK * nm < Fintype.card G) (hist : List HMsgDecoded) :
    expectedValue ($ᵗ BitVec 256) (fun y =>
        (if (hmsgAcceptT tgt) y = true ∧ BgsCover.bgsCoveredList hist (decodeHMsg y) then 1 else 0) *
          flagProb tgt d (Function.update memo x (some y)) x) ≤
      SecCoverage.density tgt hist * ((WALK : ℝ≥0∞) / ((Fintype.card G - WALK * nm : Nat) : ℝ≥0∞)) := by
  have hpt : ∀ y : BitVec 256, flagProb tgt d (Function.update memo x (some y)) x ≤
      (WALK : ℝ≥0∞) / ((Fintype.card G - WALK * nm : Nat) : ℝ≥0∞) := by
    intro y
    refine flagProb_le tgt d _ x nm ?_ room
    rw [queried_update_erase memo x hx y]
    exact hnm
  calc expectedValue ($ᵗ BitVec 256) (fun y =>
        (if (hmsgAcceptT tgt) y = true ∧ BgsCover.bgsCoveredList hist (decodeHMsg y) then 1 else 0) *
          flagProb tgt d (Function.update memo x (some y)) x)
      ≤ expectedValue ($ᵗ BitVec 256) (fun y =>
        (if (hmsgAcceptT tgt) y = true ∧ BgsCover.bgsCoveredList hist (decodeHMsg y) then 1 else 0) *
          ((WALK : ℝ≥0∞) / ((Fintype.card G - WALK * nm : Nat) : ℝ≥0∞))) :=
        expectedValue_mono _ (fun y => by gcongr; exact hpt y)
    _ = SecCoverage.density tgt hist * ((WALK : ℝ≥0∞) / ((Fintype.card G - WALK * nm : Nat) : ℝ≥0∞)) := by
        rw [expectedValue_mul_const, SecCoverage.mean_indicator]
        rfl

end Coverage

/-! ## 5. The top bound (replaces F5's `advance` term) -/

/-- The observed flagged game, in the shape `SecFinishMid.planted_bound_of_monitor` consumes, with
the advance flag replaced by the flag-cap overflow and the coverage split by flag. -/
structure FlagGame (α : Type) where
  run : ProbComp α
  key : α → Prop
  binding : α → Prop
  coverU : α → Prop       -- an unflagged fresh raw query was covered by the cap set
  coverF : α → Prop       -- a flagged raw query was covered by the rest of the cap set
  flags : α → ℕ           -- the flag count `K`
  qs : α → List Query     -- the adversary's raw queries

/-- **The SALT97 loss decomposition and bound.** If a win of the flagged game is a key guess, a
binding break, a covered fresh digest (flagged or not), or a flag-cap overflow, then its probability
is at most the sum of the five charges. PROVED (union bound). -/
theorem salt97_bound {α : Type} (game : FlagGame α) (win : α → Prop)
    (cases : ∀ z, win z → game.key z ∨ game.binding z ∨ game.coverU z ∨ game.coverF z ∨
      EARLY_CAP < game.flags z)
    {bk bb bu bf bo : ℝ≥0∞}
    (hk : Pr[game.key | game.run] ≤ bk) (hb : Pr[game.binding | game.run] ≤ bb)
    (hu : Pr[game.coverU | game.run] ≤ bu) (hf : Pr[game.coverF | game.run] ≤ bf)
    (ho : Pr[fun z => EARLY_CAP < game.flags z | game.run] ≤ bo) :
    Pr[win | game.run] ≤ bk + bb + bu + bf + bo := by
  calc Pr[win | game.run]
      ≤ Pr[fun z => game.key z ∨ game.binding z ∨ game.coverU z ∨ game.coverF z ∨
          EARLY_CAP < game.flags z | game.run] := probEvent_mono fun z _ h => cases z h
    _ ≤ Pr[game.key | game.run] + Pr[fun z => game.binding z ∨ game.coverU z ∨ game.coverF z ∨
          EARLY_CAP < game.flags z | game.run] := probEvent_or_le _ _ _
    _ ≤ bk + (bb + (bu + (bf + bo))) := by
        refine add_le_add hk ?_
        refine (probEvent_or_le _ _ _).trans (add_le_add hb ?_)
        refine (probEvent_or_le _ _ _).trans (add_le_add hu ?_)
        exact (probEvent_or_le _ _ _).trans (add_le_add hf ho)
    _ = bk + bb + bu + bf + bo := by ring

/-- **Rate arithmetic (replaces `Rates.combine_f5`).** The advance fee `rHi` per raw `H_msg` query is
gone; such a query is billed coverage `rLo` (Gate A, `coverage97`) plus the flagged-coverage rate
`2·2^-71·2^-112` (C3 with `n_m ≤ 2^71`; messages with more queries are billed 1 each and number at most
`Q / 2^71`). The flagged rate fits in the freed `rHi`, so the per-query budget stays
`rHi + rLo = 2^-127`; the overflow `2^-367` fits in the keygen-call allowance of `precise_budget_f5`. -/
theorem flagRate_le_rHi : (2 : ℝ≥0∞) * (2 ^ 71 : ℝ≥0∞)⁻¹ * (2 ^ 112 : ℝ≥0∞)⁻¹ ≤ Rates.rHi := by
  -- left side `≤ 2^-182 ≤ 2^-128 ≤ rHi = rHiWeight·2^-256`
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hl : (2 : ℝ≥0∞) * (2 ^ 71 : ℝ≥0∞)⁻¹ * (2 ^ 112 : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞) ^ 182)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ENNReal.inv_pow,
      show (2 : ℝ≥0∞)⁻¹ ^ 71 = 2⁻¹ * 2⁻¹ ^ 70 by rw [← pow_succ']]
    calc (2 : ℝ≥0∞) * (2⁻¹ * 2⁻¹ ^ 70) * 2⁻¹ ^ 112 = (2 * 2⁻¹) * (2⁻¹ ^ 70 * 2⁻¹ ^ 112) := by ring
      _ = 2⁻¹ ^ 182 := by rw [ENNReal.mul_inv_cancel h2 h2t, one_mul, ← pow_add]
  have hmid : ((2 : ℝ≥0∞) ^ 182)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 128)⁻¹ :=
    ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hr : ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ Rates.rHi := by
    -- `rHi = rHiWeight · 2^-256` with `2^128 ≤ rHiWeight`
    have h1 : ((2 : ℝ≥0∞) ^ 128)⁻¹ = ((2 ^ 128 : Nat) : ℝ≥0∞) * Rates.baseUnit := by
      unfold Rates.baseUnit
      rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ≥0∞) ^ 256 = 2 ^ 128 * 2 ^ 128 by rw [← pow_add],
        ENNReal.mul_inv (Or.inl (pow_ne_zero _ h2)) (Or.inl (ENNReal.pow_ne_top h2t)),
        ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ h2) (ENNReal.pow_ne_top h2t), one_mul]
    rw [h1]
    unfold Rates.rHi
    exact Rates.nat_mul_base_le (by decide)
  rw [hl]
  exact hmid.trans hr

/-! ## 6. Port obligations

* **P1 (interpreter).** The flagged TapeSpec step: raw tag-3 = answer, then the coin `flagProb` on the
  answer's acceptance bit (law preservation: `flag_bayes`), early-tape read on a flag; signing =
  replay of the flagged cell, else today's `SecAdvance.signFrom` / `effective` on the memo.
* **P2 (laws).** `digest_presample`, `tracked_presample`, `tapeObserve_advance_presample`,
  `advanceHandler_law`, `combined_interleaved`, `executeGame_combined`, `compileTape_law` re-proved for
  P1.
* **P3 (projection).** For fixed non-`H_msg` randomness the flagged run is an `AdaptivePoissonDom.GTree`;
  its flag count is `earlyHitsL` of `extendFinal univ t` (`flags_FM_tree`), averaged by
  `AdaptiveEarlyHitBound.mix`; read on the ProbComp it is `EarlyTail.FMHyp` with `q = (2 − p)/2^97`.
* **P4 (terminal).** SecFinish*'s case analysis with the advance case replaced by the flag replay, giving
  the `cases` hypothesis of `salt97_bound`; coverage split `coverU` (C1 through
  `SecCoverage.coverage_charge` on history `signingHistory tape ++ early`) / `coverF` (C3 through
  `flagged_charge`, the early cell fresh when read as in 0dd17b80 `EarlyFresh2899.run_early_take`).
-/

end ShrincsGolfCandidate.F5_2871.Salt97
