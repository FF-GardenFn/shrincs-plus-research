import ShrincsGolfCandidate.F5_2871.SecGame97
import ShrincsGolfCandidate.F5_2871.Salt97.Coupling

/-!
# SALT97: the laws of the flagged game

In the flagged game, a message's hidden pair `walk m = (u, a)` (eager row and pending honest value) is drawn at
its FIRST TOUCH. Early hits are deterministic (the honest cell `stop u` queried while `m` is unsigned). ONE handler
(`programmed97` / `step97`):
* from `init97 [] []` (empty tapes) it is the *pending game*: the ideal world is POINTWISE equal to it under
  `DigestMemo97` (transfer seams S1');
* from `init97 d e` with presampled tapes it is the observed game `sampleObservedGame97`: coverage, C3, overflow and
  the terminal split are proved there. Every pre-drawn answer is a rejected prefix cell, so `StepCharge97` holds.
`presample97` (S2') equates the two runs.

Seams (replacing F5's per-first-signing `compare_fresh_sign` / `openDigestMemo`; there is no `advance` case):
* **S1'a `draw_split`**: the honest answer of a uniform row is an independent uniform accepted draw.
* **S1'b `open_first_touch`**: the ideal world opens a message's PRF cell and its `2^25` walk cells at once.
* **S1'c `raw_step97` / `sign_step97`**: one ideal step = one flagged step, memo re-synchronised by `memo97`.
* **S2' `presample97`**: the pending game = the run on presampled tapes.
* **P3** is in (`Salt97/LawsP3.lean`, `flags_FMHyp_E` on the pending game `programmed97` from `init97 [] []`,
  with `Tag3Bound`);
  `flag_overflow_of_FM` (PROVED) turns it into the `2^-367` tail.
* **C3 `coverF` / `flaggedCover97`**: an early cell covered by the rest of the cap set, billed against the cap-set
  density with factor `Q·2^-50`.
* **I1 / I2 / S6** `sign97_digest`, `raw97_flag`, `sign97_tape`, `accepted_on_cap` under `WalkInv`.

All `sorry` nodes are the open obligations. Everything else here is PROVED.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Laws

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec SecCodec BgsCode BgsCover
open SecPlantedTransfer
open SecPlanting (Words structuredQueries)
open SecObserve97 Salt97.FlagStep Salt97.Sign97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

set_option linter.constructorNameAsVariable false

variable {tgt : Nat → Nat}

/-! ## S1'a. The honest answer of a uniform row is an independent accepted draw -/

/-- **S1'a.** Replacing the honest (first accepted) answer of a uniform row by an independent uniform accepted answer
keeps the row uniform. (In the ideal world the walk block opened at a first touch is `blockRow u a`.) -/
theorem first_eq_stop (u : SecAdvance.Row) :
    Selective.first tgt u.2 = (SecAdvance.stop tgt u).map (Fin.ofNat _) := rfl

theorem blockRow_swap (u : SecAdvance.Row) (g : Selective.Good tgt) :
    blockRow tgt u g.val = (u.1, ((Selective.swapRow tgt) u.2 g).1) := by
  unfold blockRow
  cases hk : SecAdvance.stop tgt u with
  | none =>
    have hf : Selective.first tgt u.2 = none := by rw [first_eq_stop, hk]; rfl
    rw [Selective.swap_none g hf]
  | some k =>
    have hf : Selective.first tgt u.2 = some (Fin.ofNat _ k) := by rw [first_eq_stop, hk]; rfl
    rw [Selective.swap_some g hf]

theorem card_good : Fintype.card (Selective.Good tgt) = HMSG_ACCEPT_COUNT :=
  (Fintype.card_subtype _).trans ((card_hmsgAcceptT_eq tgt).trans card_hmsgAccept)

theorem good_nonempty : Nonempty (Selective.Good tgt) :=
  Fintype.card_pos_iff.mp (by rw [card_good]; decide)

noncomputable instance instSampleGood : SampleableType (Selective.Good tgt) :=
  haveI := good_nonempty (tgt := tgt)
  SampleableType.ofFintype _

theorem drawAcc_law :
    𝒮[drawAcc tgt] = 𝒮[(fun g : Selective.Good tgt => g.val) <$> ($ᵗ (Selective.Good tgt))] := by
  classical
  set S : Finset (BitVec 256) := Finset.univ.filter fun a : BitVec 256 => hmsgAcceptT tgt a = true with hS
  have hne : S.Nonempty := by
    obtain ⟨g⟩ := good_nonempty (tgt := tgt)
    exact ⟨g.val, by simp [hS, g.property]⟩
  have : Nonempty S := hne.to_subtype
  let _ : SampleableType S := SampleableType.ofFintype _
  have hdraw : drawAcc tgt = (fun z : S => z.1) <$> ($ᵗ S) := by
    unfold drawAcc uniformOf
    rw [dif_pos hne]
  rw [hdraw]
  let e : S ≃ Selective.Good tgt :=
    Equiv.subtypeEquivRight (fun a => by simp [hS])
  have hu : 𝒮[e <$> ($ᵗ S)] = 𝒮[$ᵗ (Selective.Good tgt)] :=
    evalSPMF_map_bijective_uniform_cross _ e e.bijective
  have hf : (fun z : S => z.1) = (fun g : Selective.Good tgt => g.val) ∘ e := by
    funext z; rfl
  rw [hf]
  rw [show ((fun g : Selective.Good tgt => g.val) ∘ e) <$> ($ᵗ S) =
      (fun g : Selective.Good tgt => g.val) <$> (e <$> ($ᵗ S)) by rw [Functor.map_map]; rfl]
  rw [evalSPMF_map, hu, ← evalSPMF_map]

theorem draw_split (tgt : Nat → Nat) :
    𝒮[SecAdvance.draw] = 𝒮[SecAdvance.draw >>= fun u => (blockRow tgt u) <$> drawAcc tgt] := by
  classical
  have step1 : 𝒮[SecAdvance.draw >>= fun u => (blockRow tgt u) <$> drawAcc tgt] =
      𝒮[SecAdvance.draw >>= fun u => (fun g : Selective.Good tgt => blockRow tgt u g.val) <$>
        ($ᵗ (Selective.Good tgt))] := by
    apply evalSPMF_bind_congr'
    intro u
    rw [evalSPMF_map, drawAcc_law, ← evalSPMF_map, Functor.map_map]
  rw [step1]
  simp only [SecAdvance.draw, bind_assoc, pure_bind, blockRow_swap]
  apply evalSPMF_bind_congr'
  intro r
  have hprod := SecPlanting.Circuit.uniform_product (SecAdvance.Counter → BitVec 256) (Selective.Good tgt)
  have hbij : 𝒮[(Selective.rowEquiv tgt) <$> ($ᵗ ((SecAdvance.Counter → BitVec 256) × Selective.Good tgt))] =
      𝒮[$ᵗ ((SecAdvance.Counter → BitVec 256) × Selective.Good tgt)] :=
    evalSPMF_map_bijective_uniform_cross _ _ (Selective.rowEquiv tgt).bijective
  have lhs : 𝒮[($ᵗ (SecAdvance.Counter → BitVec 256)) >>= fun ds => (pure (r, ds) : ProbComp SecAdvance.Row)] =
      𝒮[(fun v : (SecAdvance.Counter → BitVec 256) × Selective.Good tgt => ((r, v.1) : SecAdvance.Row)) <$>
          ($ᵗ ((SecAdvance.Counter → BitVec 256) × Selective.Good tgt))] := by
    rw [evalSPMF_map, hprod, ← evalSPMF_map]
    simp only [map_bind, map_pure]
    apply evalSPMF_bind_congr'
    intro ds
    apply evalSPMF_ext; intro x
    rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  have rhs : 𝒮[($ᵗ (SecAdvance.Counter → BitVec 256)) >>= fun ds =>
        (fun g : Selective.Good tgt => ((r, ((Selective.swapRow tgt) ds g).1) : SecAdvance.Row)) <$>
          ($ᵗ (Selective.Good tgt))] =
      𝒮[(fun v : (SecAdvance.Counter → BitVec 256) × Selective.Good tgt => ((r, v.1) : SecAdvance.Row)) <$>
          ((Selective.rowEquiv tgt) <$> ($ᵗ ((SecAdvance.Counter → BitVec 256) × Selective.Good tgt)))] := by
    rw [Functor.map_map, evalSPMF_map, hprod, ← evalSPMF_map]
    simp only [map_bind, map_pure]
    apply evalSPMF_bind_congr'
    intro ds
    rw [map_eq_bind_pure_comp]
    rfl
  rw [lhs, rhs, evalSPMF_map, evalSPMF_map, hbij]


/-! ## S1'b. Opening a message at its first touch (ideal side) -/

/-- The ideal memo after opening `m`'s PRF cell (`u.1`) and the walk PREFIX of `u.1` (the Active cells `c ≤ stop u`, all
of them when `stop u = none`; `SecAdvance.programmedAnswer`), exactly what the ideal signer's walk reads. -/
noncomputable def openRow (tgt : Nat → Nat) (sk : SecretKey) (memo : QueryCache HashSpec) (m : Message)
    (u : SecAdvance.Row) : QueryCache HashSpec := by
  classical
  exact fun q =>
    if q = reqPrfMsg (skPrfOf sk) m then some u.1
    else ((SecAdvance.programmedAnswer tgt) m u q).or (memo q)

theorem overlay_none (a : Selective.Answers) : Selective.overlay (fun _ => none) a = a := by
  funext c; rfl

theorem transplant_none (a : Selective.Answers) : (Selective.transplant tgt) (fun _ => none) a = a := by
  unfold Selective.transplant
  rw [overlay_none]
  cases h : (Selective.first tgt) a with
  | none => rfl
  | some j =>
    simp only [if_pos rfl, Equiv.swap_self, Equiv.coe_refl, Function.comp_id, ite_self]

theorem install_openRow (sk : SecretKey) (memo : QueryCache HashSpec) (m : Message) (x : BitVec 256)
    (ds : Selective.Answers) :
    ((SecAdvance.install tgt) ⟨memo.cacheQuery (reqPrfMsg (skPrfOf sk) m) x, fun _ => none⟩ m (x, ds)).cache =
      openRow tgt sk memo m (x, ds) := by
  classical
  funext q
  rw [SecAdvance.install_cache]
  unfold openRow
  by_cases hq : q = reqPrfMsg (skPrfOf sk) m
  · subst hq
    rw [if_pos rfl]
    have hnone : (SecAdvance.programmedAnswer tgt) m (x, ds) (reqPrfMsg (skPrfOf sk) m) = none := by
      cases h : (SecAdvance.programmedAnswer tgt) m (x, ds) (reqPrfMsg (skPrfOf sk) m) with
      | none => rfl
      | some v =>
        obtain ⟨c, hc⟩ := SecAdvance.programmedAnswer_address h
        have ht := congrArg tagOf hc
        rw [SecAdvance.tagOf_cellQuery, tagOf_reqPrfMsg] at ht
        exact absurd ht (by decide)
    simp only [hnone, Option.none_or, QueryCache.cacheQuery_self]
  · simp only [if_neg hq, QueryCache.cacheQuery_of_ne _ _ hq]

/-- **S1'b (silent opening at first touch).** For a message none of whose cells (PRF or `H_MSG`) is in the memo, the
ideal world's remaining run has the law of drawing a uniform row `u` and opening the PRF cell and the walk prefix of
`u` in the memo (`open_fresh_prf` + `openFreshHMsgPrefix` with an empty walk memo). -/
theorem open_first_touch {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (all : structuredQueries ⊆ E) (memo : QueryCache HashSpec) (m : Message)
    (freshPrf : memo (reqPrfMsg (skPrfOf sk) m) = none)
    (freshCells : ∀ s : Salt, memo (reqHMsgFolded s m) = none)
    (run : Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun words => run (digestHash sk ordinary (SecTransfer.extend E memo words))] =
    𝒮[SecAdvance.draw >>= fun u => ($ᵗ Words E) >>= fun words =>
      run (digestHash sk ordinary (SecTransfer.extend E (openRow tgt sk memo m u) words))] := by
  have inside : reqPrfMsg (skPrfOf sk) m ∈ E :=
    all ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 7; decide))
  have prf := SecFinish.open_fresh_prf sk ordinary E memo m inside freshPrf (fun _ h => run h)
  simp only at prf
  rw [prf]
  simp only [SecAdvance.draw, bind_assoc, pure_bind]
  apply evalSPMF_bind_congr'
  intro x
  have walk := SecPlantedTransfer.openHMsgPrefix (tgt := tgt) E m
    ⟨memo.cacheQuery (reqPrfMsg (skPrfOf sk) m) x, fun _ => none⟩ x
    (fun i _ => all ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 7; decide)))
    (fun _ h => run (digestHash sk ordinary h))
  have hmemo : SecAdvance.cellMemo ⟨memo.cacheQuery (reqPrfMsg (skPrfOf sk) m) x, fun _ => none⟩ m x =
      fun _ => none := by
    funext c
    change (memo.cacheQuery (reqPrfMsg (skPrfOf sk) m) x) (SecAdvance.cellQuery m x c) = none
    rw [QueryCache.cacheQuery_of_ne _ _ (SecFinish.digest_prf_ne sk m (SecAdvance.tagOf_cellQuery m x c))]
    exact freshCells _
  simp only [hmemo, transplant_none, overlay_none, install_openRow] at walk
  exact walk


/-! ## S1'c. The pointwise invariant and the one-step laws (pending game) -/

/-- The cell view of a flagged state: cached cells first, then the opened walk prefix of a touched message (cells
`c ≤ stop u`, read from `blockRow u a`: the honest cell carries the pending value). -/
noncomputable def blockView (tgt : Nat → Nat) (s : State97 Salt) (q : Query) : Option (BitVec 256) :=
  (s.base.cache q).or <|
    match cellOf q with
    | some (m, x) =>
      match s.walk m with
      | some (u, a) =>
        match walkIdx u.1 x with
        | some c =>
          if ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true then some ((blockRow tgt u a).2 c)
          else none
        | none => none
      | none => none
    | none => none

/-- **The flagged digest memo** (replaces `DigestMemo`). The ideal memo agrees with the flagged state on tag-3 cells
(cache, then filled walk blocks) and on PRF cells (touched messages' replies). An untouched message has no cached cell
and no installed row and no flag; a signed message's honest cell is cached (installed); cached prefix cells agree with
the opened block. -/
structure DigestMemo97 (tgt : Nat → Nat) (sk : SecretKey) (memo : QueryCache HashSpec) (s : State97 Salt) :
    Prop where
  digest : ∀ q, tagOf q = 3 → memo q = blockView tgt s q
  prf : ∀ m, memo (reqPrfMsg (skPrfOf sk) m) = (s.walk m).map fun ua => ua.1.1
  untouched : ∀ m, s.walk m = none → s.base.signed m = none ∧ ∀ x : Salt, s.base.cache (cell97 m x) = none
  signed_cached : ∀ m ua k, s.walk m = some ua → s.base.signed m ≠ none → SecAdvance.stop tgt ua.1 = some k →
    s.base.cache (SecAdvance.cellQuery m ua.1.1 (Fin.ofNat _ k)) ≠ none
  untouched_flags : ∀ m, s.walk m = none → s.flags m = none
  cache_consistent : ∀ m u a (c : SecAdvance.Counter) y, s.walk m = some (u, a) →
    ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true →
    s.base.cache (SecAdvance.cellQuery m u.1 c) = some y → y = (blockRow tgt u a).2 c
  pending_acc : ∀ m u a, s.walk m = some (u, a) → hmsgAcceptT tgt a = true
  flagged_cached : ∀ m x e, s.flags m = some (x, e) → ∃ u a k, s.walk m = some (u, a) ∧
    SecAdvance.stop tgt u = some k ∧ s.base.cache (SecAdvance.cellQuery m u.1 (Fin.ofNat _ k)) = some e

/-- The ideal memo matching a flagged state: tag-3 and PRF cells from the state, every other cell from `memo`. -/
noncomputable def memo97 (tgt : Nat → Nat) (sk : SecretKey) (memo : QueryCache HashSpec) (s : State97 Salt) :
    QueryCache HashSpec := by
  classical
  exact fun q =>
    if tagOf q = 3 then blockView tgt s q
    else if h : ∃ m, reqPrfMsg (skPrfOf sk) m = q then (s.walk (Classical.choose h)).map fun ua => ua.1.1
    else memo q

/- `raw_step97` (S1'c, raw step) moved verbatim to `Salt97/SplitRawStep.lean`. -/

/- `sign_step97` (S1'c, first signing) moved verbatim to `Salt97/SplitSignStep.lean`. -/

/-- Each flagged step keeps the invariant against the re-synchronised memo (both raw and signing steps; non-tag-3
steps keep `memo97` on the digest region). -/
theorem digestMemo97_memo97 (sk : SecretKey) (memo : QueryCache HashSpec) (s : State97 Salt)
    (untouched : ∀ m, s.walk m = none → s.base.signed m = none ∧ ∀ x : Salt, s.base.cache (cell97 m x) = none)
    (signed_cached : ∀ m ua k, s.walk m = some ua → s.base.signed m ≠ none → SecAdvance.stop tgt ua.1 = some k →
      s.base.cache (SecAdvance.cellQuery m ua.1.1 (Fin.ofNat _ k)) ≠ none)
    (untouched_flags : ∀ m, s.walk m = none → s.flags m = none)
    (cache_consistent : ∀ m u a (c : SecAdvance.Counter) y, s.walk m = some (u, a) →
      ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true →
      s.base.cache (SecAdvance.cellQuery m u.1 c) = some y → y = (blockRow tgt u a).2 c)
    (pending_acc : ∀ m u a, s.walk m = some (u, a) → hmsgAcceptT tgt a = true)
    (flagged_cached : ∀ m x e, s.flags m = some (x, e) → ∃ u a k, s.walk m = some (u, a) ∧
      SecAdvance.stop tgt u = some k ∧ s.base.cache (SecAdvance.cellQuery m u.1 (Fin.ofNat _ k)) = some e) :
    DigestMemo97 tgt sk (memo97 tgt sk memo s) s := by
  classical
  refine ⟨fun q tag => ?_, fun m => ?_, untouched, signed_cached, untouched_flags, cache_consistent, pending_acc,
    flagged_cached⟩
  · simp only [memo97, if_pos tag]
  · have h2 : tagOf (reqPrfMsg (skPrfOf sk) m) ≠ 3 := by rw [tagOf_reqPrfMsg]; decide
    have hex : ∃ m', reqPrfMsg (skPrfOf sk) m' = reqPrfMsg (skPrfOf sk) m := ⟨m, rfl⟩
    simp only [memo97, if_neg h2, dif_pos hex]
    have hm : Classical.choose hex = m := prfMsg_injective _ (Classical.choose_spec hex)
    rw [hm]

/-! ## S2'. The pending game = the run on presampled tapes -/

/-- The tape-free, row-free part of a flagged state: base (cache, installed rows), touched messages' replies and honest
indices, flags, count. -/
def forget97 (tgt : Nat → Nat) (s : State97 Salt) :
    SecAdvance.State × (Message → Option (BitVec 256 × Option Nat)) × (Message → Option (Salt × BitVec 256)) × Nat :=
  (s.base, fun m => (s.walk m).map fun ua => (ua.1.1, SecAdvance.stop tgt ua.1), s.flags, s.count)

/-- The flagged tape handler on `TapeState97` (the `step97` of `SecObserve97` as a `QueryImpl`; with empty tapes it is the
pending game). -/
noncomputable def tapeImpl97 (tgt : Nat → Nat) :
    QueryImpl SecAdvance.TapeSpec (StateT TapeState97 ProbComp) :=
  fun q s => (step97 tgt) q s

/-- `p` makes at most `n` raw tag-3 hash queries on every execution path. -/
noncomputable def Tag3Bound {α : Type} (p : OracleComp SecAdvance.TapeSpec α) : Nat → Prop :=
  OracleComp.construct (fun _ _ => True) (fun q _ rec n =>
    match q with
    | .inl (.inr q') => if tagOf q' = 3 then 0 < n ∧ ∀ u, rec u (n - 1) else ∀ u, rec u n
    | _ => ∀ u, rec u n) p

/-! ## P3. The flag count is Poisson dominated -/

/-- The per-query early-hit rate `(2 − p)/2^97`, `p` the acceptance probability of the keyed gate
(`AdaptivePoissonDom` with `L = univ`, `n = 1`, `|G| = 2^97`). -/
noncomputable def qHit (tgt : Nat → Nat) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 - (Fintype.card {a : BitVec 256 // hmsgAcceptT tgt a = true} : ℝ) / 2 ^ 256) / 2 ^ 97)

theorem qHit_le (tgt : Nat → Nat) : qHit tgt ≤ 2 * ((2 : ℝ≥0∞) ^ 97)⁻¹ := by
  unfold qHit
  have hp : (0 : ℝ) ≤ (Fintype.card {a : BitVec 256 // hmsgAcceptT tgt a = true} : ℝ) / 2 ^ 256 := by positivity
  calc ENNReal.ofReal ((2 - (Fintype.card {a : BitVec 256 // hmsgAcceptT tgt a = true} : ℝ) / 2 ^ 256) / 2 ^ 97)
      ≤ ENNReal.ofReal (2 / 2 ^ 97) := by
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
    _ = 2 * ((2 : ℝ≥0∞) ^ 97)⁻¹ := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat, div_eq_mul_inv]

theorem qHit_ne_top (tgt : Nat → Nat) : qHit tgt ≠ ⊤ := ENNReal.ofReal_ne_top

theorem Qq_le (tgt : Nat → Nat) {Q : Nat} (small : Q ≤ 2 ^ 127) :
    ((Q - KEYGEN_CALLS : Nat) : ℝ≥0∞) * qHit tgt ≤ 2 ^ 31 := by
  calc ((Q - KEYGEN_CALLS : Nat) : ℝ≥0∞) * qHit tgt ≤ ((2 ^ 127 : Nat) : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 97)⁻¹) :=
        mul_le_mul' (by exact_mod_cast (Nat.sub_le Q KEYGEN_CALLS).trans small) (qHit_le tgt)
    _ = 2 ^ 31 := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        have h97 : (2 : ℝ≥0∞) ^ 97 ≠ 0 := pow_ne_zero _ two_ne_zero
        have h97t : (2 : ℝ≥0∞) ^ 97 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
        calc (2 : ℝ≥0∞) ^ 127 * (2 * ((2 : ℝ≥0∞) ^ 97)⁻¹)
            = 2 ^ 31 * (2 ^ 97 * ((2 : ℝ≥0∞) ^ 97)⁻¹) := by
              rw [show (2 : ℝ≥0∞) ^ 127 = 2 ^ 30 * 2 ^ 97 by rw [← pow_add],
                show (2 : ℝ≥0∞) ^ 31 = 2 ^ 30 * 2 by rw [pow_succ]]
              ring
          _ = 2 ^ 31 := by rw [ENNReal.mul_inv_cancel h97 h97t, mul_one]

/-- **The flag-cap overflow from an FMHyp** (PROVED; P3 itself is `LawsP3.flags_FMHyp_E`, transported to
the observed game by `presample97` in the assembly). -/
theorem flag_overflow_of_FM {β : Type} {game : ProbComp β} {K : β → ℕ} (Q : Nat) (small : Q ≤ 2 ^ 127)
    (fm : Salt97.EarlyTail.FMHyp game K (Q - KEYGEN_CALLS) (qHit tgt)) :
    Pr[fun z => Salt97.EARLY_CAP < K z | game] ≤ ((2 : ℝ≥0∞) ^ 367)⁻¹ :=
  Salt97P.overflow_of_FMHyp fm (qHit_ne_top tgt) (Qq_le tgt small)

/-! ## C3. A consumed early cell covered by the rest of the cap set -/

/-- **C3 event**: some early cell consumed by an early hit (index `< count`) is covered by the rest of the cap set
(the digest tape and the other early cells). -/
def coverF (z : ObservedGame97) : Prop :=
  ∃ i e, z.state.1.early0[i]? = some e ∧ i < z.state.1.count ∧
    bgsCoveredList (earlyHistory z.state.1.digest0 ++ earlyHistory (z.state.1.early0.eraseIdx i)) (decodeHMsg e)

/-! ## I1 / I2 / S6. The cap-set invariants of the observed game -/

/-- The walk invariant of reachable states: an untouched message has no cached cell and no installed row; for a
touched unsigned message, its cached walk cells before the honest index are rejected, and its honest cell is cached
exactly when it is flagged, with the flagged cell. -/
structure WalkInv (tgt : Nat → Nat) (s : State97 Salt) : Prop where
  untouched : ∀ m, s.walk m = none → s.base.signed m = none ∧ s.flags m = none ∧
    ∀ x : Salt, s.base.cache (cell97 m x) = none
  prefix_rej : ∀ m ua, s.walk m = some ua → s.base.signed m = none → ∀ c : SecAdvance.Counter,
    ((SecAdvance.stop tgt ua.1).all fun k => decide (c.val < k)) = true →
    ∀ y, s.base.cache (SecAdvance.cellQuery m ua.1.1 c) = some y → hmsgAcceptT tgt y = false
  honest : ∀ m ua k, s.walk m = some ua → s.base.signed m = none → SecAdvance.stop tgt ua.1 = some k →
    (s.flags m = none ∧ s.base.cache (SecAdvance.cellQuery m ua.1.1 (Fin.ofNat _ k)) = none) ∨
    (∃ x e, s.flags m = some (x, e) ∧ s.base.cache (SecAdvance.cellQuery m ua.1.1 (Fin.ofNat _ k)) = some e)

/-- The number of signed messages of a state. -/
noncomputable def signedCount (s : State97 Salt) : Nat := by
  classical
  exact (Finset.univ.filter fun m : Message => (s.base.signed m).isSome).card

end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Laws
