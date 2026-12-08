import ShrincsGolfCandidate.M167_2832.SecPadTable
import ShrincsGolfCandidate.Bgs4.Security.WaveD.WaveDKernel

/-! Mass bounds and finite products of the stopped-table kernel. Guesses are
fixed *before* drawing this block. Only the exhaustion bound fixes a losing
prefix. No lemma conditions the distribution of hidden blocks on PadGood. -/
namespace ShrincsGolfCandidate.M167_2832.SecCircuit.PadTable

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr fr_eq_coe)
open scoped ENNReal NNReal BigOperators

noncomputable section

variable {A B N T : Type}

private theorem event_law {m n : ProbComp A} (h : 𝒮[m] = 𝒮[n]) (P : A → Prop) :
    Pr[P | m] = Pr[P | n] := by
  rw [← probEvent_evalSPMF,h,probEvent_evalSPMF]

private theorem event_map (m : ProbComp A) (f : A → B) (P : B → Prop) :
    Pr[P | m >>= fun x => pure (f x)] = Pr[fun x => P (f x) | m] := by
  classical
  rw [probEvent_bind_eq_tsum,probEvent_eq_tsum_ite m]
  apply tsum_congr; intro x
  by_cases h : P (f x) <;> simp [probEvent_pure,h]

private theorem bind_bound (m : ProbComp A) (k : A → ProbComp B) (P : B → Prop)
    (b : ℝ≥0∞) (h : ∀ x, Pr[P | k x] ≤ b) : Pr[P | m >>= k] ≤ b := by
  rw [probEvent_bind_eq_tsum]
  calc _ ≤ ∑' x, Pr[= x | m] * b := ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (h x)
       _ = (∑' x, Pr[= x | m]) * b := ENNReal.tsum_mul_right
       _ ≤ 1 * b := mul_le_mul' tsum_probOutput_le_one le_rfl
       _ = b := one_mul _

private theorem gate_upper (m : ProbComp A) (k : A → ProbComp B) (E : A → Prop)
    (P : B → Prop) (b : ℝ≥0∞) (off : ∀ x, ¬ E x → Pr[P | k x] = 0)
    (on : ∀ x ∈ support m, E x → Pr[P | k x] ≤ b) : Pr[P | m >>= k] ≤ Pr[E | m] * b := by
  classical
  rw [probEvent_bind_eq_tsum,probEvent_eq_tsum_ite m,← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum; intro x
  by_cases h : E x
  · rw [if_pos h]
    by_cases hx : x ∈ support m
    · exact mul_le_mul' le_rfl (on x hx h)
    · rw [probOutput_eq_zero_of_not_mem_support hx,zero_mul,zero_mul]
  · rw [if_neg h,off x h,mul_zero,zero_mul]

private theorem gate_lower (m : ProbComp A) (k : A → ProbComp B) (E : A → Prop)
    (P : B → Prop) (b : ℝ≥0∞) (on : ∀ x, E x → b ≤ Pr[P | k x]) :
    Pr[E | m] * b ≤ Pr[P | m >>= k] := by
  classical
  rw [probEvent_bind_eq_tsum,probEvent_eq_tsum_ite m,← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum; intro x
  by_cases h : E x
  · rw [if_pos h]; exact mul_le_mul' le_rfl (on x h)
  · rw [if_neg h,zero_mul]; exact zero_le

private theorem complement (m : ProbComp A) (P : A → Prop) (hm : Pr[⊥ | m] = 0) :
    Pr[fun x => ¬ P x | m] = 1 - Pr[P | m] := by
  classical
  have h := probEvent_compl m P
  rw [hm,tsub_zero] at h
  exact ENNReal.eq_sub_of_add_eq probEvent_ne_top ((add_comm _ _).trans h)

private theorem union_list (m : ProbComp A) (P : T → A → Prop) (L : List T)
    (b : ℝ≥0∞) (h : ∀ t ∈ L, Pr[P t | m] ≤ b) :
    Pr[fun w => ∃ t ∈ L, P t w | m] ≤ (L.length : ℝ≥0∞) * b := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    have incl : Pr[fun w => ∃ v ∈ t::ts, P v w | m] ≤
        Pr[fun w => P t w ∨ ∃ v ∈ ts, P v w | m] := by
      apply probEvent_mono
      rintro w _ ⟨v,hv,hp⟩
      rcases List.mem_cons.mp hv with e | e
      · exact Or.inl (e ▸ hp)
      · exact Or.inr ⟨v,e,hp⟩
    refine incl.trans ((probEvent_or_le _ _ _).trans ?_)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((ts.length : ℝ≥0∞)*b) b]
    exact add_le_add (h t List.mem_cons_self) (ih (fun v hv => h v (List.mem_cons_of_mem t hv)))

def nodeDraw (red : Raw → N) : ProbComp N := wordDraw >>= fun v => pure (red v)

/-- To discharge the translation hypothesis, it suffices to lift the tweak to
a permutation of raw answers (in the scheme, xor the same low raw bits). -/
theorem translate_of_raw_equiv (red : Raw → N) (tw : N → N) (e : Raw ≃ Raw)
    (comm : ∀ v, tw (red v) = red (e v)) :
    𝒮[nodeDraw red >>= fun d => pure (tw d)] = 𝒮[nodeDraw red] := by
  have perm : 𝒮[e <$> wordDraw] = 𝒮[wordDraw] := by
    apply evalSPMF_ext; intro y
    conv_lhs => rw [← e.apply_symm_apply y]
    rw [probOutput_map_injective _ e.injective]
    simp [wordDraw,probOutput_uniformSample]
  have h := evalSPMF_bind_left perm ((fun v => pure (red v)) : Raw → ProbComp N)
  simpa only [nodeDraw,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,comm] using h

theorem record_law [Fintype N] [DecidableEq N] (red : Raw → N) {c : Nat} (s : Sibs N c)
    (start : T → N) (hit : N → Bool) (ts : List T) (k : Record (Attempt T N c) → ProbComp B) :
    𝒮[scan red s start hit pure ts [] >>= k] =
    𝒮[tables N c >>= fun g => k (replay red s g start hit ts [])] := by
  refine Eq.trans ?_ ((stopped_completion_joint red s start hit ts [] (fun r _ => k r)).trans ?_)
  · apply evalSPMF_bind_congr' _; intro r
    exact (evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
  · apply evalSPMF_bind_congr' _; intro g
    change 𝒮[k (replay red s (fill [] g) start hit ts [])] = _
    rw [fill_empty]

theorem sampled_has_completion [Fintype N] [DecidableEq N] (red : Raw → N) {c : Nat}
    (s : Sibs N c) (start : T → N) (hit : N → Bool) (ts : List T) (r : Record (Attempt T N c))
    (hr : r ∈ support (scan red s start hit pure ts [])) : ∃ g, Completes g r := by
  have law := record_law red s start hit ts pure
  rw [bind_pure] at law
  have mass : Pr[= r | scan red s start hit pure ts []] =
      Pr[= r | tables N c >>= fun g => pure (replay red s g start hit ts [])] := by
    rw [← probOutput_evalSPMF,law,probOutput_evalSPMF]
  have he : r ∈ support (tables N c >>= fun g => pure (replay red s g start hit ts [])) := by
    by_contra hn
    exact ((probOutput_eq_zero_iff _ _).mp (mass.trans (probOutput_eq_zero_of_not_mem_support hn))) hr
  rw [mem_support_bind_iff] at he
  obtain ⟨g,_,hg⟩ := he
  rw [support_pure,Set.mem_singleton_iff] at hg
  rw [hg]; exact ⟨g,replay_completes red s g start hit ts⟩

theorem sampled_fill_replays [Fintype N] [DecidableEq N] (red : Raw → N) {c : Nat}
    (s : Sibs N c) (start : T → N) (hit : N → Bool) (ts : List T) (r : Record (Attempt T N c))
    (hr : r ∈ support (scan red s start hit pure ts [])) (base : Cols N c) :
    replay red s (fill (r.rev.map Prod.snd) base) start hit ts [] = r := by
  obtain ⟨_,hg⟩ := sampled_has_completion red s start hit ts r hr
  exact (validRecord_of_support red s start hit ts [] r hr).2 _ (completes_fill hg base)

/-- A cut before any number of columns, including the cut after the last one. -/
inductive Cut : Nat → Type where
  | atInput {n} : Cut n
  | afterOne {n} : Cut n → Cut (n+1)

def before : {c : Nat} → Level c → Cut c
  | _, .here => .atInput
  | _, .higher j => .afterOne (before j)

def atEnd : (c : Nat) → Cut c
  | 0 => .atInput
  | n+1 => .afterOne (atEnd n)

def operand (red : Raw → N) :
    {c : Nat} → Cut c → Sibs N c → Cols N c → N → N
  | _, .atInput, _, _, u => u
  | _, .afterOne j, s, g, u => operand red j s.2 g.2 (red (g.1 (s.1,u)))

theorem key_at (red : Raw → N) {c : Nat} (j : Level c) (s : Sibs N c) (g : Cols N c) (u : N) :
    (coord j (path red s g u)).1 = (coord j s, operand red (before j) s g u) := by
  revert s g u
  induction j with
  | here => intro s g u; rfl
  | higher j ih => intro s g u; exact ih s.2 g.2 _

theorem value_at_end (red : Raw → N) (c : Nat) (s : Sibs N c) (g : Cols N c) (u : N) :
    lastWord (path red s g u) = operand red (atEnd c) s g u := by
  revert s g u
  induction c with
  | zero => intro s g u; rfl
  | succ n ih => intro s g u; exact ih s.2 g.2 _

/-- One fixed trial in the full columns. Conditioning on all siblings is OK;
conditioning on reaching this trial generally changes its law. -/
theorem fixed_operand_law [DecidableEq N] [Fintype N] (red : Raw → N) {c : Nat}
    (j : Cut c) (s : Sibs N c) (m : ProbComp N) (hm : 𝒮[m] = 𝒮[nodeDraw red])
    (k : N → ProbComp B) :
    𝒮[m >>= fun u => tables N c >>= fun g => k (operand red j s g u)] =
    𝒮[nodeDraw red >>= k] := by
  revert s m hm
  induction j with
  | @atInput n =>
    intro s m hm
    refine Eq.trans ?_ (evalSPMF_bind_left hm k)
    apply evalSPMF_bind_congr' _; intro u
    have input (g : Cols N n) : operand red .atInput s g u = u := by
      cases n <;> rfl
    have total : Pr[⊥ | tables N n] = 0 := probFailure_of_liftM_PMF (tables N n)
    simpa only [input] using
      (evalSPMF_bind_const_of_probFailure_zero (tables N n) total (k u))
  | @afterOne n j ih =>
    intro s m hm
    have inner (u : N) :
        𝒮[tables N (n+1) >>= fun g => k (operand red (.afterOne j) s g u)] =
          𝒮[nodeDraw red >>= k] := by
      simp only [tables,stackDraw,bind_assoc,pure_bind,operand]
      refine (column_eval (s.1,u) (fun v => tables N n >>= fun g =>
        k (operand red j s.2 g (red v)))).trans ?_
      simpa only [nodeDraw,bind_assoc,pure_bind] using ih s.2 (nodeDraw red) rfl
    refine Eq.trans (evalSPMF_bind_congr' m inner) ?_
    exact evalSPMF_bind_const_of_probFailure_zero _ (by simp) _

theorem sibling_law (m : ProbComp N) {c : Nat} (j : Level c) (k : N → ProbComp B) :
    𝒮[stackDraw m c >>= fun s => k (coord j s)] = 𝒮[m >>= k] := by
  induction j with
  | here =>
    simp only [stackDraw,bind_assoc,pure_bind,coord]
    apply evalSPMF_bind_congr' _; intro v
    exact evalSPMF_bind_const_of_probFailure_zero _ (by simp) _
  | higher j ih =>
    simp only [stackDraw,bind_assoc,pure_bind,coord]
    exact (evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).trans ih

structure Inputs (N : Type) (c : Nat) where
  siblings : Sibs N c
  left : N
  pad : N

abbrev Block (T N : Type) (c : Nat) := Inputs N c × Record (Attempt T N c)
abbrev World (N : Type) (c : Nat) := Inputs N c × Cols N c

def boundaries (red : Raw → N) (c : Nat) : ProbComp (Inputs N c) := do
  let s ← stackDraw (nodeDraw red) c
  let x ← nodeDraw red
  let d ← nodeDraw red
  return ⟨s,x,d⟩

def worldDraw [Fintype N] (red : Raw → N) (c : Nat) : ProbComp (World N c) := do
  let i ← boundaries red c
  let g ← tables N c
  return (i,g)

def blockDraw [DecidableEq N] (red : Raw → N) (c : Nat) (tw : T → N → N)
    (hit : N → N → Bool) (ts : List T) : ProbComp (Block T N c) := do
  let i ← boundaries red c
  let r ← scan red i.siblings (fun t => tw t i.pad) (hit i.left) pure ts []
  return (i,r)

def recorded (red : Raw → N) {c : Nat} (tw : T → N → N) (hit : N → N → Bool)
    (ts : List T) (w : World N c) : Block T N c :=
  (w.1, replay red w.1.siblings w.2 (fun t => tw t w.1.pad) (hit w.1.left) ts [])

theorem block_law [Fintype N] [DecidableEq N] (red : Raw → N) (c : Nat) (tw : T → N → N)
    (hit : N → N → Bool) (ts : List T) :
    𝒮[blockDraw red c tw hit ts] =
    𝒮[worldDraw red c >>= fun w => pure (recorded red tw hit ts w)] := by
  unfold blockDraw worldDraw
  conv_rhs => rw [bind_assoc]
  apply evalSPMF_bind_congr' _; intro i
  refine (record_law red i.siblings (fun t => tw t i.pad) (hit i.left) ts (fun r => pure (i,r))).trans ?_
  conv_rhs => rw [bind_assoc]
  apply evalSPMF_bind_congr' _; intro g
  simp only [pure_bind, recorded]

/-- The left projection can be the sibling at the addressed column or the
independent left half. Its marginal is all that is needed about that field. -/
theorem fixedTrial_pair_law [Fintype N] [DecidableEq N] (red : Raw → N) {c : Nat}
    (j : Cut c) (tw : N → N)
    (htw : 𝒮[nodeDraw red >>= fun d => pure (tw d)] = 𝒮[nodeDraw red])
    (f : Sibs N c → N → N)
    (hf : ∀ k : N → ProbComp (N × N),
      𝒮[stackDraw (nodeDraw red) c >>= fun s => nodeDraw red >>= fun x => k (f s x)] =
      𝒮[nodeDraw red >>= k]) :
    𝒮[worldDraw red c >>= fun w =>
       pure (f w.1.siblings w.1.left, operand red j w.1.siblings w.2 (tw w.1.pad))] =
    𝒮[nodeDraw red >>= fun x => nodeDraw red >>= fun y => pure (x,y)] := by
  simp only [worldDraw,boundaries,bind_assoc,pure_bind]
  refine Eq.trans ?_ (hf (fun x => nodeDraw red >>= fun y => pure (x,y)))
  apply evalSPMF_bind_congr' _; intro s
  apply evalSPMF_bind_congr' _; intro x
  simpa only [bind_assoc,pure_bind] using fixed_operand_law red j s
    (nodeDraw red >>= fun d => pure (tw d)) htw (fun y => pure (f s x,y))

private theorem iid_pair_atom (m : ProbComp N) (a : ℝ≥0∞) (atom : ∀ z, Pr[= z | m] ≤ a)
    (s z : N) : Pr[fun xy : N × N => xy = (s,z) | m >>= fun x => m >>= fun y => pure (x,y)] ≤ a^2 := by
  classical
  refine (gate_upper m _ (fun x => x = s) _ a ?_ ?_).trans ?_
  · intro x hx
    rw [event_map]
    have empty : (fun y : N => (x,y) = (s,z)) = (fun _ => False) := by
      funext y; exact propext ⟨fun he => hx (congrArg Prod.fst he),False.elim⟩
    rw [empty]; simp
  · intro x _ _
    rw [event_map]
    exact (probEvent_mono fun y _ h => congrArg Prod.snd h).trans
      ((probEvent_eq_eq_probOutput m z).le.trans (atom z))
  · rw [probEvent_eq_eq_probOutput,pow_two]
    exact mul_le_mul' (atom s) le_rfl

private theorem fixed_pair_atom [Fintype N] [DecidableEq N] (red : Raw → N) {c : Nat}
    (j : Cut c) (tw : N → N) (htw : 𝒮[nodeDraw red >>= fun d => pure (tw d)] = 𝒮[nodeDraw red])
    (f : Sibs N c → N → N)
    (hf : ∀ k : N → ProbComp (N × N),
      𝒮[stackDraw (nodeDraw red) c >>= fun s => nodeDraw red >>= fun x => k (f s x)] =
      𝒮[nodeDraw red >>= k])
    (a : ℝ≥0∞) (atom : ∀ z, Pr[= z | nodeDraw red] ≤ a) (s z : N) :
    Pr[fun w : World N c =>
      (f w.1.siblings w.1.left, operand red j w.1.siblings w.2 (tw w.1.pad)) = (s,z)
      | worldDraw red c] ≤ a^2 := by
  have h := event_law (fixedTrial_pair_law red j tw htw f hf) (fun xy => xy = (s,z))
  rw [event_map] at h
  exact h.trans_le (iid_pair_atom _ a atom s z)

def containsKey {c : Nat} (j : Level c) (q : N × N) (b : Block T N c) : Prop :=
  ∃ a ∈ b.2.rev, (coord j a.2).1 = q

/-- A fixed frame identifies just one key and one level. The union is over the
original trials, not the random number reached. -/
theorem stopped_inputs_le [DecidableEq N] [Fintype N] (red : Raw → N) {c : Nat}
    (j : Level c) (tw : T → N → N) (hit : N → N → Bool) (ts : List T)
    (R : Nat) (hR : ts.length ≤ R) (a : ℝ≥0∞) (atom : ∀ z, Pr[= z | nodeDraw red] ≤ a)
    (translate : ∀ t ∈ ts, 𝒮[nodeDraw red >>= fun d => pure (tw t d)] = 𝒮[nodeDraw red])
    (s z : N) :
    Pr[containsKey j (s,z) | blockDraw red c tw hit ts] ≤ (R : ℝ≥0∞) * a^2 := by
  rw [event_law (block_law red c tw hit ts),event_map]
  let E (t : T) (w : World N c) := (coord j w.1.siblings,
    operand red (before j) w.1.siblings w.2 (tw t w.1.pad)) = (s,z)
  trans Pr[fun w => ∃ t ∈ ts, E t w | worldDraw red c]
  · apply probEvent_mono
    rintro w _ ⟨v,hv,hq⟩
    rcases first_source _ _ _ hv with hm | hn
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      exact ⟨t,ht,(key_at red j w.1.siblings w.2 _).symm.trans hq⟩
    · exact (List.not_mem_nil hn).elim
  · refine (union_list _ E ts (a^2) (fun t ht => ?_)).trans (mul_le_mul' (by exact_mod_cast hR) le_rfl)
    apply fixed_pair_atom red (before j) (tw t) (translate t ht) (fun bs _ => coord j bs) _ a atom s z
    intro k
    refine Eq.trans ?_ (sibling_law (nodeDraw red) j k)
    apply evalSPMF_bind_congr' _; intro bs
    exact evalSPMF_bind_const_of_probFailure_zero _ (by simp) _

theorem hidden_input_hit_le [DecidableEq N] [Fintype N] (red : Raw → N) {c : Nat}
    (j : Level c) (tw : T → N → N) (hit : N → N → Bool) (ts : List T)
    (R : Nat) (hR : ts.length ≤ R) (a : ℝ≥0∞) (atom : ∀ z, Pr[= z | nodeDraw red] ≤ a)
    (translate : ∀ t ∈ ts, 𝒮[nodeDraw red >>= fun d => pure (tw t d)] = 𝒮[nodeDraw red])
    (s z : N) :
    Pr[fun b => (recordReplay b.2 j (s,z)).isSome = true | blockDraw red c tw hit ts] ≤
      (R : ℝ≥0∞) * a^2 := by
  refine (probEvent_mono ?_).trans (stopped_inputs_le red j tw hit ts R hR a atom translate s z)
  intro b _ he
  cases hr : recordReplay b.2 j (s,z) with
  | none => rw [hr] at he; cases he
  | some v =>
    obtain ⟨u,hu,hrow⟩ := recordReplay_source b.2 j (s,z) v hr
    exact ⟨u,hu,congrArg Prod.fst hrow⟩

/-- A fresh base answer can be compared to a single arbitrarily distributed
target (including one chosen by stopping). The two draws must be independent. -/
theorem fresh_output_hit_le [DecidableEq N] (red : Raw → N) (m : ProbComp A) (target : A → N) (a : ℝ≥0∞)
    (atom : ∀ z, Pr[= z | nodeDraw red] ≤ a) :
    Pr[fun b => b = true | m >>= fun x => wordDraw >>= fun v =>
      pure (if red v = target x then true else false)] ≤ a := by
  classical
  apply bind_bound; intro x
  rw [event_map]
  have h := atom (target x)
  rw [← probEvent_eq_eq_probOutput,nodeDraw,event_map] at h
  refine (probEvent_mono ?_).trans h
  intro v _ he
  by_contra hn
  rw [if_neg hn] at he
  cases he

/-- On exhaustion take the first chronological row-group, i.e. trial zero.
An empty list has no fallback. No fabricated row or second pair is planted. -/
def selectedTrial (r : Record A) : Option A :=
  match r.winner with
  | some w => some w
  | none => r.rev.reverse.head?

theorem exhausted_uses_zero (ok : A → Bool) (zero : A) (ts : List A)
    (h : (stopAtHit ok (zero::ts) []).winner = none) :
    selectedTrial (stopAtHit ok (zero::ts) []) = some zero := by
  have spec := first_spec ok (zero::ts) []
  rw [h] at spec
  have trace : (stopAtHit ok (zero::ts) []).rev.reverse = zero :: ts := by
    simpa only [List.reverse_nil, List.nil_append] using spec.1
  rw [selectedTrial, h]
  change (stopAtHit ok (zero::ts) []).rev.reverse.head? = some zero
  rw [trace, List.head?_cons]

private theorem mem_of_head {L : List A} {x : A} (h : L.head? = some x) : x ∈ L := by
  cases L with
  | nil => cases h
  | cons y ys => exact List.mem_cons.mpr (.inl (Option.some.inj h).symm)

private theorem selected_source (ok : A → Bool) (ts : List A) {x : A}
    (h : selectedTrial (stopAtHit ok ts []) = some x) : x ∈ ts := by
  cases hw : (stopAtHit ok ts []).winner with
  | some w =>
    rw [selectedTrial,hw] at h
    exact (Option.some.inj h) ▸ (found_source _ _ _ hw).1
  | none =>
    rw [selectedTrial,hw] at h
    rcases first_source ok ts [] (List.mem_reverse.mp (mem_of_head h)) with hm | hn
    · exact hm
    · exact (List.not_mem_nil hn).elim

def selectedPair {c : Nat} (b : Block T N c) : Option (N × N) :=
  (selectedTrial b.2).map fun v => (b.1.left,lastWord v.2)

theorem hidden_pair_hit_le [DecidableEq N] [Fintype N] (red : Raw → N) (c : Nat)
    (tw : T → N → N) (hit : N → N → Bool) (zero : T) (ts : List T) (R : Nat)
    (hR : (zero::ts).length ≤ R) (a : ℝ≥0∞) (atom : ∀ z, Pr[= z | nodeDraw red] ≤ a)
    (translate : ∀ t ∈ zero::ts, 𝒮[nodeDraw red >>= fun d => pure (tw t d)] = 𝒮[nodeDraw red])
    (s z : N) :
    Pr[fun b => selectedPair b = some (s,z) | blockDraw red c tw hit (zero::ts)] ≤ (R : ℝ≥0∞) * a^2 := by
  rw [event_law (block_law red c tw hit (zero::ts)),event_map]
  let L := zero::ts
  let E (t : T) (w : World N c) := (w.1.left,
    operand red (atEnd c) w.1.siblings w.2 (tw t w.1.pad)) = (s,z)
  trans Pr[fun w => ∃ t ∈ L, E t w | worldDraw red c]
  · apply probEvent_mono
    intro w _ hp
    let f := attempt red w.1.siblings w.2 (fun t => tw t w.1.pad)
    let r := stopAtHit (passed (hit w.1.left)) (L.map f) []
    change (selectedTrial r).map (fun v => (w.1.left,lastWord v.2)) = some (s,z) at hp
    cases h : selectedTrial r with
    | none => rw [h] at hp; cases hp
    | some v =>
      rw [h] at hp
      have he : (w.1.left,lastWord v.2) = (s,z) := Option.some.inj hp
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (selected_source _ _ h)
      have endValue : lastWord (f t).2 = operand red (atEnd c) w.1.siblings w.2 (tw t w.1.pad) :=
        value_at_end red c w.1.siblings w.2 (tw t w.1.pad)
      rw [endValue] at he
      exact ⟨t,ht,he⟩
  · refine (union_list _ E L (a^2) (fun t ht => ?_)).trans (mul_le_mul' (by exact_mod_cast hR) le_rfl)
    apply fixed_pair_atom red (atEnd c) (tw t) (translate t ht) (fun _ x => x) _ a atom s z
    intro k; exact evalSPMF_bind_const_of_probFailure_zero _ (by simp) _

/-! For a byte match, expose all columns *except the last*. The remaining
selector chooses a key using only the bytes of the last column. Swapping
two raw words of equal byte everywhere in that column preserves the choice,
including when keys repeat or the scan falls back to trial zero. -/

private theorem winner_map_find (ok : A → Bool) (f : T → A) (ts : List T) (old : List A) :
    (stopAtHit ok (ts.map f) old).winner = (ts.find? (fun t => ok (f t))).map f := by
  induction ts generalizing old with
  | nil => rw [List.map_nil, first_nil] <;> rfl
  | cons t ts ih =>
    rw [List.map_cons, List.find?_cons]
    cases h : ok (f t) with
    | true => rw [first_yes _ _ _ _ h] <;> rfl
    | false =>
      have no : ok (f t) ≠ true := fun yes => Bool.false_ne_true (h.symm.trans yes)
      rw [first_no _ _ _ _ no]
      exact ih (f t :: old)

private theorem selected_map_find (ok : A → Bool) (f : T → A) (zero : T) (ts : List T) :
    selectedTrial (stopAtHit ok ((zero::ts).map f) []) =
      some (f (((zero::ts).find? (fun t => ok (f t))).getD zero)) := by
  have hw := winner_map_find ok f (zero::ts) []
  rw [List.map_cons] at hw ⊢
  cases h : (zero::ts).find? (fun t => ok (f t)) with
  | none =>
    rw [h, Option.map_none] at hw
    rw [Option.getD_none]
    exact exhausted_uses_zero ok (f zero) (ts.map f) hw
  | some t =>
    rw [h, Option.map_some] at hw
    simp only [selectedTrial, hw, Option.getD_some]

private def byteTrial (target : Nat) (zero : T) (ts : List T) (label : T → Nat) : T :=
  ((zero::ts).find? (fun t => label t == target)).getD zero

private def byteResult (byte : N → Nat) (x : N) (zero : T) (ts : List T) (out : T → N) : N :=
  out (byteTrial (byte x) zero ts (fun t => byte (out t)))

private def trialEnds (red : Raw → N) {c : Nat} (s : Sibs N c) (g : Cols N c)
    (start : T → N) (t : T) : N := lastWord (c := c) (path red s g (start t))

private theorem recorded_byte_pair (red : Raw → N) {c : Nat} (tw : T → N → N) (byte : N → Nat)
    (zero : T) (ts : List T) (i : Inputs N c) (g : Cols N c) :
    selectedPair (recorded red tw (fun x y => byte y == byte x) (zero::ts) (i,g)) =
      some (i.left, byteResult byte i.left zero ts
        (trialEnds red i.siblings g (fun t => tw t i.pad))) := by
  let f : T → Attempt T N c := attempt red i.siblings g (fun t => tw t i.pad)
  let ok : Attempt T N c → Bool := passed (fun y => byte y == byte i.left)
  change (selectedTrial (stopAtHit ok ((zero::ts).map f) [])).map
    (fun v => (i.left, lastWord (c := c) v.2)) = _
  rw [selected_map_find]
  rfl

private def relabelColumn (e : Raw ≃ Raw) : Column N ≃ Column N where
  toFun g q := e (g q)
  invFun g q := e.symm (g q)
  left_inv g := funext fun q => e.symm_apply_apply (g q)
  right_inv g := funext fun q => e.apply_symm_apply (g q)

private def chosenRaw (tag : Raw → Nat) (pick : ((N × N) → Nat) → N × N) (g : Column N) : Raw :=
  g (pick (fun q => tag (g q)))

private theorem chosenRaw_relabel (tag : Raw → Nat) (pick : ((N × N) → Nat) → N × N)
    (e : Raw ≃ Raw) (keep : ∀ w, tag (e w) = tag w) (g : Column N) :
    chosenRaw tag pick (relabelColumn e g) = e (chosenRaw tag pick g) := by
  change e (g (pick (fun q => tag (e (g q))))) = e (g (pick (fun q => tag (g q))))
  rw [show (fun q => tag (e (g q))) = (fun q => tag (g q)) from funext fun q => keep (g q)]

/-- The raw word at a key chosen from the byte table has equal atoms
within each byte. The permutation acts on the whole uniform function. -/
private theorem chosenRaw_same_byte [Fintype N] (tag : Raw → Nat)
    (pick : ((N × N) → Nat) → N × N) (u v : Raw) (same : tag u = tag v) :
    Pr[= u | chosenRaw tag pick <$> columnDraw N] =
      Pr[= v | chosenRaw tag pick <$> columnDraw N] := by
  classical
  let e : Raw ≃ Raw := Equiv.swap u v
  let E : Column N ≃ Column N := relabelColumn e
  let f := chosenRaw tag pick
  have keep (w : Raw) : tag (e w) = tag w := by
    change tag (Equiv.swap u v w) = tag w
    by_cases hu : w = u
    · subst w; rw [Equiv.swap_apply_left]; exact same.symm
    by_cases hv : w = v
    · subst w; rw [Equiv.swap_apply_right]; exact same
    rw [Equiv.swap_apply_of_ne_of_ne hu hv]
  have rel (g : Column N) : (v = f (E g)) ↔ (u = f g) := by
    have h : f (E g) = e (f g) := chosenRaw_relabel tag pick e keep g
    have eu : e u = v := Equiv.swap_apply_left _ _
    rw [h, ← eu]
    exact ⟨fun he => e.injective he, fun he => congrArg (fun w => e w) he⟩
  change Pr[= u | f <$> columnDraw N] = Pr[= v | f <$> columnDraw N]
  rw [probOutput_map_eq_tsum_ite, probOutput_map_eq_tsum_ite]
  calc
    _ = ∑' g : Column N, if v = f (E g) then Pr[= E g | columnDraw N] else 0 := by
      apply tsum_congr; intro g
      simp only [rel g, columnDraw, probOutput_uniformSample]
    _ = _ := E.tsum_eq (fun g => if v = f g then Pr[= g | columnDraw N] else 0)

/-- Compare a single raw atom to the entire byte fiber, without conditioning
on the probability of either stopping outcome. -/
private theorem byte_raw_atom_le (m : ProbComp Raw) (tag : Raw → Nat)
    (mass : ∀ r, Pr[fun w => tag w = tag r | wordDraw] = fr 1 256)
    (fiber_eq : ∀ w r, tag w = tag r → Pr[= w | m] = Pr[= r | m]) (r : Raw) :
    Pr[= r | m] ≤ 256 * Pr[= r | wordDraw] := by
  classical
  have balance : Pr[fun w => tag w = tag r | wordDraw] * Pr[= r | m] =
      Pr[fun w => tag w = tag r | m] * Pr[= r | wordDraw] := by
    conv_lhs => rw [probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
    conv_rhs => rw [probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
    apply tsum_congr; intro w
    by_cases hw : tag w = tag r
    · have raw : Pr[= w | wordDraw] = Pr[= r | wordDraw] := by
        simp only [wordDraw, probOutput_uniformSample]
      simp only [if_pos hw, fiber_eq w r hw, raw]
      exact mul_comm _ _
    · simp only [if_neg hw, zero_mul]
  have bound : fr 1 256 * Pr[= r | m] ≤ Pr[= r | wordDraw] := by
    rw [← mass r, balance]
    exact (mul_le_mul' probEvent_le_one le_rfl).trans_eq (one_mul _)
  have cancel : (256 : ℝ≥0∞) * fr 1 256 = 1 := by
    simp only [fr, Nat.cast_one, Nat.cast_ofNat, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp)
  calc
    Pr[= r | m] = (256 * fr 1 256) * Pr[= r | m] := by rw [cancel, one_mul]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl bound

private theorem chosenRaw_event_le [Fintype N] (tag : Raw → Nat)
    (pick : ((N × N) → Nat) → N × N)
    (mass : ∀ r, Pr[fun w => tag w = tag r | wordDraw] = fr 1 256) (P : Raw → Prop) :
    Pr[fun g => P (chosenRaw tag pick g) | columnDraw N] ≤ 256 * Pr[P | wordDraw] := by
  classical
  let m := chosenRaw tag pick <$> columnDraw N
  calc
    _ = Pr[P | m] := by
      simpa only [m, Function.comp_def] using
        (probEvent_map (mx := columnDraw N) (f := chosenRaw tag pick) (q := P)).symm
    _ ≤ _ := by
      rw [probEvent_eq_tsum_ite m, probEvent_eq_tsum_ite wordDraw, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum; intro w
      by_cases hw : P w
      · simp only [if_pos hw]
        exact byte_raw_atom_le m tag mass (chosenRaw_same_byte tag pick) w
      · simp only [if_neg hw, mul_zero, le_refl]

/-- Freeze one earlier column at a time. At the last column the entire
list of potential addresses is fixed; it need not be injective. -/
private theorem last_column_bound [Fintype N] (red : Raw → N) (P : (T → N) → Prop) (b : ℝ≥0∞)
    (one_col : ∀ q : T → N × N, Pr[fun h => P (fun t => red (h (q t))) | columnDraw N] ≤ b)
    (n : Nat) (ss : Sibs N (n+1)) (start : T → N) :
    Pr[fun g => P (trialEnds red ss g start) | tables N (n+1)] ≤ b := by
  revert ss start
  induction n with
  | zero =>
    intro ss start
    change Pr[fun g => P (trialEnds red (c := 1) ss g start) |
      columnDraw N >>= fun h => (pure () : ProbComp Unit) >>= fun rest => pure (h,rest)] ≤ b
    simp only [pure_bind, event_map]
    exact one_col (fun t => (ss.1, start t))
  | succ n ih =>
    intro ss start
    change Pr[fun g => P (trialEnds red (c := (n+1)+1) ss g start) |
      columnDraw N >>= fun h => tables N (n+1) >>= fun rest => pure (h,rest)] ≤ b
    apply bind_bound; intro h
    rw [event_map]
    exact ih ss.2 (fun t => red (h (ss.1, start t)))

private theorem byte_right_le [Fintype N] (red : Raw → N) (byte : N → Nat)
    (bounded : ∀ v, byte v < 256) (zero : T) (ts : List T) (a : ℝ≥0∞)
    (atom : ∀ v, Pr[= v | nodeDraw red] ≤ a)
    (uniform : ∀ i : Fin 256, Pr[fun v => byte v = i.val | nodeDraw red] = fr 1 256)
    (n : Nat) (ss : Sibs N (n+1)) (start : T → N) (x z : N) :
    Pr[fun g => byteResult byte x zero ts (trialEnds red ss g start) = z |
      tables N (n+1)] ≤ 256 * a := by
  let tag (w : Raw) := byte (red w)
  have mass (r : Raw) : Pr[fun w => tag w = tag r | wordDraw] = fr 1 256 := by
    have h := uniform ⟨tag r, bounded (red r)⟩
    rw [nodeDraw, event_map] at h
    exact h
  have hz := atom z
  rw [← probEvent_eq_eq_probOutput, nodeDraw, event_map] at hz
  refine last_column_bound red (fun out => byteResult byte x zero ts out = z) _ ?_ n ss start
  intro q
  let pick (labels : (N × N) → Nat) := q (byteTrial (byte x) zero ts (fun t => labels (q t)))
  exact (chosenRaw_event_le tag pick mass (fun w => red w = z)).trans (mul_le_mul' le_rfl hz)

/-- Matching-byte selected pair in the unconditional block. A terminal
query is present even on exhaustion, where the selected trial is the first. -/
theorem hidden_byte_pair_hit_le [DecidableEq N] [Fintype N] (red : Raw → N) (n : Nat)
    (tw : T → N → N) (byte : N → Nat) (bounded : ∀ v, byte v < 256)
    (zero : T) (ts : List T) (a : ℝ≥0∞) (atom : ∀ v, Pr[= v | nodeDraw red] ≤ a)
    (uniform : ∀ i : Fin 256, Pr[fun v => byte v = i.val | nodeDraw red] = fr 1 256)
    (s z : N) :
    Pr[fun b => selectedPair b = some (s,z) |
      blockDraw red (n+1) tw (fun x y => byte y == byte x) (zero::ts)] ≤ 256 * a^2 := by
  rw [event_law (block_law red (n+1) tw (fun x y => byte y == byte x) (zero::ts)), event_map]
  let E (w : World N (n+1)) := w.1.left = s ∧
    byteResult byte w.1.left zero ts (trialEnds red w.1.siblings w.2 (fun t => tw t w.1.pad)) = z
  trans Pr[E | worldDraw red (n+1)]
  · apply probEvent_mono
    rintro ⟨i,g⟩ _ hp
    rw [recorded_byte_pair red tw byte zero ts i g] at hp
    have pair := Option.some.inj hp
    exact ⟨congrArg Prod.fst pair, congrArg Prod.snd pair⟩
  · simp only [worldDraw, boundaries, bind_assoc, pure_bind]
    apply bind_bound; intro ss
    refine (gate_upper (nodeDraw red) _ (fun x => x = s) _ (256 * a) ?_ ?_).trans ?_
    · intro x hx
      refine le_antisymm ?_ zero_le
      apply bind_bound; intro d
      rw [event_map, nonpos_iff_eq_zero, probEvent_eq_zero_iff]
      intro g _ h; exact hx h.1
    · intro x _ _
      apply bind_bound; intro d
      rw [event_map]
      refine (probEvent_mono ?_).trans
        (byte_right_le red byte bounded zero ts a atom uniform n ss (fun t => tw t d) x z)
      intro g _ h; exact h.2
    · rw [probEvent_eq_eq_probOutput, pow_two]
      exact (mul_le_mul' (atom s) (le_refl (256 * a))).trans_eq (by ac_rfl)

/-! The only randomness required for the next hit is a fresh bottom input,
avoidance of earlier operands at the remaining joins, and a fresh terminal
word. Old rows can be arbitrary, including repeated misses. -/

def rights {n : Nat} (old : List (Path N (n+1))) : List N :=
  old.map fun r => r.1.1.2

private theorem clean_read [DecidableEq N] {n : Nat} (s u : N) (old : List (Path N (n+1)))
    (h : u ∉ rights old) : lookup (s,u) (old.map Prod.fst) = none := by
  induction old with
  | nil => rfl
  | cons r rs ih =>
    have ne : (s,u) ≠ r.1.1 := fun e => h (List.mem_cons.mpr (.inl (congrArg Prod.snd e)))
    simp only [List.map_cons,lookup,if_neg ne]
    exact ih (fun he => h (List.mem_cons_of_mem _ he))

theorem path_bottom_of_support [DecidableEq N] (red : Raw → N) {n : Nat} (s : Sibs N (n+1))
    (old : List (Path N (n+1))) (u : N) {r : Path N (n+1)} (h : r ∈ support (drawPath red s old u)) :
    r.1.1.2 = u := by
  rw [drawPath,mem_support_bind_iff] at h
  obtain ⟨v,_,h⟩ := h
  rw [mem_support_bind_iff] at h
  obtain ⟨p,_,hp⟩ := h
  rw [support_pure,Set.mem_singleton_iff] at hp
  rw [hp]

private theorem head_hit [DecidableEq N] (red : Raw → N) {n : Nat} (s : Sibs N (n+1))
    (old : List (Path N (n+1))) (u : N) (hit : N → Bool) (fresh : u ∉ rights old) :
    Pr[fun r => hit (lastWord r) = true | drawPath red s old u] =
    Pr[fun r => hit (lastWord r) = true |
      nodeDraw red >>= fun v => drawPath red s.2 (old.map Prod.snd) v] := by
  have freshRead : readCell (old.map Prod.fst) (s.1,u) = wordDraw := by
    rw [readCell, clean_read s.1 u old fresh]
  have tailWord (v : Raw) (r : Path N n) :
      lastWord (c := n+1) (((s.1,u),v),r) = lastWord (c := n) r := rfl
  conv_lhs => rw [drawPath, freshRead, probEvent_bind_eq_tsum]
  conv_rhs => rw [nodeDraw,bind_assoc,probEvent_bind_eq_tsum]
  apply tsum_congr; intro v
  simp only [pure_bind, event_map, tailWord]

private theorem avoids_old (m : ProbComp N) (a : ℝ≥0∞)
    (atom : ∀ z, Pr[= z | m] ≤ a) (L : List N) (B : Nat) (size : L.length ≤ B) :
    1 - (B : ℝ≥0∞) * a ≤ Pr[fun v => v ∉ L | m] := by
  rw [complement m (fun v => v ∈ L) (by simp)]
  apply tsub_le_tsub_left
  trans Pr[fun v => ∃ t ∈ L, v = t | m]
  · exact probEvent_mono fun v _ hv => ⟨v,hv,rfl⟩
  · refine (union_list m (fun t v => v = t) L a (fun t _ => ?_)).trans
      (mul_le_mul' (by exact_mod_cast size) le_rfl)
    rw [probEvent_eq_eq_probOutput]; exact atom t

private theorem fresh_path_hit [DecidableEq N] (red : Raw → N) (hit : N → Bool)
    (p₀ a : ℝ≥0∞) (base : p₀ ≤ Pr[fun v => hit v = true | nodeDraw red])
    (atom : ∀ z, Pr[= z | nodeDraw red] ≤ a) (B n : Nat) (s : Sibs N (n+1))
    (old : List (Path N (n+1))) (u : N) (size : old.length ≤ B) (fresh : u ∉ rights old) :
    (1 - (B : ℝ≥0∞) * a)^n * p₀ ≤ Pr[fun r => hit (lastWord r) = true | drawPath red s old u] := by
  revert s old u size fresh
  induction n with
  | zero =>
    intro s old u size fresh
    rw [head_hit red s old u hit fresh,pow_zero,one_mul]
    change p₀ ≤ Pr[fun v => hit v = true | nodeDraw red >>= pure]
    rwa [bind_pure]
  | succ n ih =>
    intro s old u size fresh
    let tail := old.map Prod.snd
    have hs : tail.length ≤ B := by simpa only [tail,List.length_map] using size
    have hb : (rights tail).length ≤ B := by simpa only [rights,List.length_map] using hs
    rw [head_hit red s old u hit fresh,pow_succ',mul_assoc]
    refine (mul_le_mul' (avoids_old _ a atom (rights tail) B hb) le_rfl).trans ?_
    apply gate_lower
    intro v hv
    exact ih s.2 tail v hs hv

/-- Bernoulli's inequality with truncated subtraction. -/
private theorem avoid_linear (x : ℝ≥0∞) (hx : x ≤ 1) (n : Nat) :
    1 - (n : ℝ≥0∞)*x ≤ (1-x)^n := by
  apply tsub_le_iff_right.mpr
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (1-x)^n ≤ 1 := pow_le_one₀ (zero_le) (tsub_le_self)
    calc 1 ≤ (1-x)^n + n*x := ih
         _ = (1-x)^n * ((1-x)+x) + n*x := by rw [tsub_add_cancel_of_le hx,mul_one]
         _ ≤ ((1-x)^n * (1-x) + 1*x) + n*x := by
               rw [mul_add]; exact add_le_add (add_le_add le_rfl (mul_le_mul' hp le_rfl)) le_rfl
         _ = _ := by rw [pow_succ,Nat.cast_succ,add_mul]; ac_rfl

/-- For c=n+1 joins this is exactly SECURITY §5's p(c,m), once p₀ is set
to the fresh residue floor. It is not the isolated terminal hit probability. -/
def hitRate (n R : Nat) (a p₀ : ℝ≥0∞) : ℝ≥0∞ :=
  (1 - (n : ℝ≥0∞) * (((R+1 : Nat) : ℝ≥0∞)*a)) * p₀

private theorem one_miss_le [DecidableEq N] (red : Raw → N) (hit : N → Bool)
    {p₀ a : ℝ≥0∞} (base : p₀ ≤ Pr[fun v => hit v = true | nodeDraw red])
    (atom : ∀ z, Pr[= z | nodeDraw red] ≤ a) (R n : Nat) (small : ((R+1 : Nat) : ℝ≥0∞)*a ≤ 1)
    (s : Sibs N (n+1)) (old : List (Path N (n+1))) (u : N)
    (size : old.length ≤ R+1) (fresh : u ∉ rights old) :
    Pr[fun r => hit (lastWord r) ≠ true | drawPath red s old u] ≤ 1 - hitRate n R a p₀ := by
  rw [complement _ (fun r => hit (lastWord r) = true) (by simp)]
  apply tsub_le_tsub_left
  exact (mul_le_mul' (avoid_linear _ small n) le_rfl).trans
    (fresh_path_hit red hit p₀ a base atom (R+1) n s old u size fresh)

/-- Tail bound conditional on the concrete baseline/previous trials. Clean
future bottom keys and a count at each higher column are sufficient. -/
theorem searchLoss_le [DecidableEq N] (red : Raw → N) (n R : Nat) (s : Sibs N (n+1))
    (start : T → N) (hit : N → Bool) (a p₀ : ℝ≥0∞)
    (atom : ∀ z, Pr[= z | nodeDraw red] ≤ a) (base : p₀ ≤ Pr[fun v => hit v = true | nodeDraw red])
    (small : ((R+1 : Nat) : ℝ≥0∞)*a ≤ 1)
    (ts : List T) (old : List (Attempt T N (n+1))) (cap : old.length + ts.length ≤ R)
    (distinct : (ts.map start).Nodup) (clean : ∀ t ∈ ts, start t ∉ rights (old.map Prod.snd)) :
    Pr[fun r => r.winner = none | scan red s start hit pure ts old] ≤ (1-hitRate n R a p₀)^ts.length := by
  classical
  induction ts generalizing old with
  | nil =>
    rw [scan_nil]
    exact probEvent_le_one.trans_eq (pow_zero _).symm
  | cons t ts ih =>
    have hd := List.nodup_cons.mp (show (start t :: ts.map start).Nodup from distinct)
    have sz : (old.map Prod.snd).length ≤ R+1 := by rw [List.length_map]; dsimp only [List.length_cons] at cap; omega
    have miss := one_miss_le red hit base atom R n small s (old.map Prod.snd) (start t) sz
      (clean t List.mem_cons_self)
    rw [scan_cons,List.length_cons,pow_succ']
    refine (gate_upper _ _ (fun r => hit (lastWord r) ≠ true) _ ((1-hitRate n R a p₀)^ts.length)
      ?_ ?_).trans (mul_le_mul' miss le_rfl)
    · intro r hr
      rw [if_pos (not_not.mp hr),probEvent_pure,if_neg (Option.some_ne_none _)]
    · intro r hr hm
      rw [if_neg hm]
      apply ih ((t,r)::old) (by dsimp only [List.length_cons] at cap ⊢; omega) hd.2
      intro v hv hv'
      rcases List.mem_cons.mp hv' with h | h
      · have eq : start v = start t := h.trans (path_bottom_of_support red s _ _ hr)
        exact hd.1 (List.mem_map.mpr ⟨v,hv,eq⟩)
      · exact clean v (List.mem_cons_of_mem t hv) h

/-- Test the already built zero row before spending any nonzero trials. -/
def afterZero [DecidableEq N] (red : Raw → N) {c : Nat} (s : Sibs N c)
    (start : T → N) (hit : N → Bool) (zero : T) (z : Path N c) (ts : List T) :
    ProbComp (Record (Attempt T N c)) :=
  if hit (lastWord z) then pure ⟨[(zero,z)],some (zero,z)⟩
  else scan red s start hit pure ts [(zero,z)]

theorem zero_then_scan_law [DecidableEq N] (red : Raw → N) {c : Nat} (s : Sibs N c)
    (start : T → N) (hit : N → Bool) (zero : T) (ts : List T)
    (k : Record (Attempt T N c) → ProbComp B) :
    𝒮[scan red s start hit pure (zero::ts) [] >>= k] =
    𝒮[stackDraw wordDraw c >>= fun v =>
       afterZero red s start hit zero (fromTape red s v (start zero)) ts >>= k] := by
  rw [scan_cons,bind_assoc]
  exact zero_path_law red c s (start zero) (fun r => afterZero red s start hit zero r ts >>= k)

def replayAfterZero (red : Raw → N) {c : Nat} (s : Sibs N c) (g : Cols N c)
    (start : T → N) (hit : N → Bool) (zero : T) (z : Path N c) (ts : List T) :
    Record (Attempt T N c) :=
  if hit (lastWord z) then ⟨[(zero,z)],some (zero,z)⟩
  else replay red s g start hit ts [(zero,z)]

theorem afterZero_joint [Fintype N] [DecidableEq N] (red : Raw → N) {c : Nat} (s : Sibs N c)
    (start : T → N) (hit : N → Bool) (zero : T) (z : Path N c) (ts : List T)
    (k : Record (Attempt T N c) → Cols N c → ProbComp B) :
    𝒮[afterZero red s start hit zero z ts >>= fun r => tables N c >>= fun g =>
       k r (fill (r.rev.map Prod.snd) g)] =
    𝒮[tables N c >>= fun g => let h := fill [z] g
       k (replayAfterZero red s h start hit zero z ts) h] := by
  by_cases e : hit (lastWord z) = true
  · rw [afterZero, if_pos e, pure_bind]
    apply evalSPMF_bind_congr' (tables N c); intro g
    let h := fill [z] g
    change 𝒮[k ⟨[(zero,z)],some (zero,z)⟩ h] =
      𝒮[k (replayAfterZero red s h start hit zero z ts) h]
    rw [replayAfterZero, if_pos e]
  · rw [afterZero, if_neg e]
    refine (stopped_completion_joint red s start hit ts [(zero,z)] k).trans ?_
    apply evalSPMF_bind_congr' (tables N c); intro g
    let h := fill [z] g
    change 𝒮[k (replay red s h start hit ts [(zero,z)]) h] =
      𝒮[k (replayAfterZero red s h start hit zero z ts) h]
    rw [replayAfterZero, if_neg e]

theorem replayAfterZero_eq (red : Raw → N) {c : Nat} (s : Sibs N c) (g : Cols N c)
    (start : T → N) (hit : N → Bool) (zero : T) (z : Path N c) (ts : List T)
    (built : path red s g (start zero) = z) :
    replayAfterZero red s g start hit zero z ts = replay red s g start hit (zero::ts) [] :=
  (replay_cons red s g start hit zero ts [] z built).symm

theorem exhaustion_after_zero_le [DecidableEq N] (red : Raw → N) (n R : Nat)
    (s : Sibs N (n+1)) (start : T → N) (hit : N → Bool) (a p₀ : ℝ≥0∞)
    (atom : ∀ z, Pr[= z | nodeDraw red] ≤ a) (base : p₀ ≤ Pr[fun v => hit v = true | nodeDraw red])
    (small : ((R+1 : Nat) : ℝ≥0∞)*a ≤ 1) (zero : T) (ts : List T)
    (count : (zero::ts).length = R) (distinct : ((zero::ts).map start).Nodup)
    (z : Path N (n+1)) (bottom : z.1.1.2 = start zero) :
    Pr[fun r => r.winner = none | afterZero red s start hit zero z ts] ≤ (1-hitRate n R a p₀)^(R-1) := by
  classical
  unfold afterZero
  by_cases h : hit (lastWord z) = true
  · rw [if_pos h,probEvent_pure,if_neg (Option.some_ne_none _)]
    exact zero_le
  · rw [if_neg h]
    have hd := List.nodup_cons.mp (show (start zero :: ts.map start).Nodup from distinct)
    have len : R - 1 = ts.length := by rw [← count,List.length_cons]; omega
    rw [len]
    apply searchLoss_le red n R s start hit a p₀ atom base small _ _ (by
      change 1 + ts.length ≤ R; rw [← count,List.length_cons]; omega) hd.2
    intro v hv hmem
    have eq : start v = z.1.1.2 := List.mem_singleton.mp hmem
    exact hd.1 (List.mem_map.mpr ⟨v,hv,eq.trans bottom⟩)

theorem exhaustion_le [DecidableEq N] (red : Raw → N) (n R : Nat)
    (s : Sibs N (n+1)) (start : T → N) (hit : N → Bool) (a p₀ : ℝ≥0∞)
    (atom : ∀ z, Pr[= z | nodeDraw red] ≤ a) (base : p₀ ≤ Pr[fun v => hit v = true | nodeDraw red])
    (small : ((R+1 : Nat) : ℝ≥0∞)*a ≤ 1) (zero : T) (ts : List T)
    (count : (zero::ts).length = R) (distinct : ((zero::ts).map start).Nodup) :
    Pr[fun r => r.winner = none | scan red s start hit pure (zero::ts) []] ≤ (1-hitRate n R a p₀)^(R-1) := by
  rw [scan_cons]
  let b := (1-hitRate n R a p₀)^(R-1)
  refine (gate_upper _ _ (fun _ => True) _ b (fun _ hf => (hf trivial).elim) ?_).trans ?_
  · intro z hz _
    exact exhaustion_after_zero_le red n R s start hit a p₀ atom base small zero ts count distinct z
      (path_bottom_of_support red s [] (start zero) hz)
  · exact (mul_le_mul' probEvent_le_one le_rfl).trans_eq (one_mul b)

theorem block_exhaustion_le [DecidableEq N] (red : Raw → N) (n R : Nat) (tw : T → N → N)
    (hit : N → N → Bool) (a p₀ : ℝ≥0∞) (atom : ∀ z, Pr[= z | nodeDraw red] ≤ a)
    (base : ∀ x, p₀ ≤ Pr[fun v => hit x v = true | nodeDraw red])
    (small : ((R+1 : Nat) : ℝ≥0∞)*a ≤ 1) (zero : T) (ts : List T)
    (count : (zero::ts).length = R) (distinct : ∀ d, ((zero::ts).map (fun t => tw t d)).Nodup) :
    Pr[fun b => b.2.winner = none | blockDraw red (n+1) tw hit (zero::ts)] ≤
      (1-hitRate n R a p₀)^(R-1) := by
  unfold blockDraw
  apply bind_bound; intro i
  rw [event_map]
  exact exhaustion_le red n R i.siblings (fun t => tw t i.pad) (hit i.left) a p₀ atom (base i.left)
    small zero ts count (distinct i.pad)

/-! Products have dependent fibers: a top key need not even have the same
record type as a lower key. Coordinates already visible are stored in f. -/

variable {K : Type} {V : K → Type}

def tabulate {F : Type} : (c : Nat) → (Level c → F) → Chain F Unit c
  | 0, _ => ()
  | n+1, f => (f .here,tabulate n (fun j => f (.higher j)))

theorem coord_tabulate {F : Type} {c : Nat} (j : Level c) (f : Level c → F) :
    coord j (tabulate c f) = f j := by
  revert f
  induction j with
  | here => intro f; rfl
  | higher j ih => intro f; exact ih (fun k => f (.higher k))

theorem tabulate_coord {F : Type} (c : Nat) (g : Chain F Unit c) :
    tabulate c (fun j => coord j g) = g := by
  induction c with
  | zero => cases g; rfl
  | succ n ih => exact Prod.ext rfl (ih g.2)

/-- Lossless change of representation: the product of column tables is a
single complete function on physical addresses, including unused left operands. -/
def physicalHashEquiv (c : K → Nat) (N : Type) :
    ((i : K) → Cols N (c i)) ≃ ((Sigma fun i : K => Level (c i) × (N × N)) → Raw) where
  toFun gs q := coord q.2.1 (gs q.1) q.2.2
  invFun h i := tabulate (c i) (fun j uv => h ⟨i,j,uv⟩)
  left_inv gs := by funext i; exact tabulate_coord (c i) (gs i)
  right_inv h := by
    funext q
    rcases q with ⟨i,j,uv⟩
    exact congrFun (coord_tabulate j (fun k w => h ⟨i,k,w⟩)) uv

def drawOnto [DecidableEq K] (m : (i : K) → ProbComp (V i)) :
    List K → ((i : K) → V i) → ProbComp ((i : K) → V i)
  | [], f => pure f
  | i::is, f => do
    let v ← m i
    let g ← drawOnto m is f
    return Function.update g i v

theorem product_congr [DecidableEq K] (m n : (i : K) → ProbComp (V i)) (L : List K)
    (f : (i : K) → V i) (h : ∀ i ∈ L, 𝒮[m i] = 𝒮[n i]) :
    𝒮[drawOnto m L f] = 𝒮[drawOnto n L f] := by
  induction L with
  | nil => rfl
  | cons i is ih =>
    rw [drawOnto,drawOnto]
    refine (evalSPMF_bind_left (h i List.mem_cons_self) _).trans ?_
    apply evalSPMF_bind_congr' _; intro v
    exact evalSPMF_bind_left (ih (fun j hj => h j (List.mem_cons_of_mem i hj))) _

private theorem product_append [DecidableEq K] (m : (i : K) → ProbComp (V i)) (L M : List K)
    (f : (i : K) → V i) :
    𝒮[drawOnto m (L ++ M) f] = 𝒮[drawOnto m M f >>= fun f' => drawOnto m L f'] := by
  induction L with
  | nil => simp [drawOnto]
  | cons i is ih =>
    simp only [List.cons_append,drawOnto]
    trans 𝒮[m i >>= fun v => drawOnto m M f >>= fun f' => drawOnto m is f' >>= fun g =>
      pure (Function.update g i v)]
    · apply evalSPMF_bind_congr' _; intro v
      simpa only [bind_assoc,pure_bind] using evalSPMF_bind_left ih (fun g => pure (Function.update g i v))
    · rw [evalSPMF_bind_bind_swap]

private theorem product_perm [DecidableEq K] (m : (i : K) → ProbComp (V i))
    {L M : List K} (perm : L.Perm M) (nd : L.Nodup) (f : (i : K) → V i) :
    𝒮[drawOnto m L f] = 𝒮[drawOnto m M f] := by
  induction perm with
  | nil => rfl
  | cons i _ ih =>
    simp only [drawOnto]
    apply evalSPMF_bind_congr' _; intro v
    exact evalSPMF_bind_left (ih (List.nodup_cons.mp nd).2) _
  | swap i j is =>
    rw [List.nodup_cons,List.nodup_cons] at nd
    have ne : j ≠ i := fun e => nd.1 (e ▸ List.mem_cons_self)
    simp only [drawOnto,bind_assoc,pure_bind]
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr' _; intro _
    apply evalSPMF_bind_congr' _; intro _
    apply evalSPMF_bind_congr' _; intro g
    rw [Function.update_comm ne]
  | trans p _ ih jh => exact (ih nd).trans (jh (p.nodup_iff.mp nd))

private theorem partition_masks (L : List K) (old new : K → Bool)
    (mono : ∀ i, old i = true → new i = true) :
    (L.filter fun i => !old i).Perm
      (L.filter (fun i => !new i) ++ L.filter (fun i => new i && !old i)) := by
  induction L with
  | nil => simp
  | cons i is ih =>
    cases ho : old i <;> cases hn : new i
    · simpa only [List.filter_cons,ho,hn,Bool.not_false,Bool.false_and,↓reduceIte,
        Bool.false_eq_true,List.cons_append] using ih.cons i
    · simp only [List.filter_cons,ho,hn,Bool.not_false,Bool.not_true,Bool.true_and,↓reduceIte,
        Bool.false_eq_true]
      exact (ih.cons i).trans List.perm_middle.symm
    · exact absurd (mono i ho) (by simp [hn])
    · simpa only [List.filter_cons,ho,hn,Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte]
        using ih

/-- Atomic first disclosure. The draw m i includes the boundary coordinates
and their dependent stopped record. A mask chosen from old visible data can
be fixed before invoking the equality. -/
theorem revealPad_sampleRem_law [DecidableEq K] (m : (i : K) → ProbComp (V i))
    (L : List K) (nd : L.Nodup) (old new : K → Bool) (mono : ∀ i, old i = true → new i = true)
    (f : (i : K) → V i) :
    𝒮[drawOnto m (L.filter (fun i => new i && !old i)) f >>= fun f' =>
        drawOnto m (L.filter (fun i => !new i)) f'] =
    𝒮[drawOnto m (L.filter (fun i => !old i)) f] :=
  ((product_perm m (partition_masks L old new mono) (nd.filter _) f).trans
    (product_append m _ _ f)).symm

theorem untouched [DecidableEq K] (m : (i : K) → ProbComp (V i)) (L : List K)
    (f : (i : K) → V i) {i : K} (absent : i ∉ L) {g} (hg : g ∈ support (drawOnto m L f)) :
    g i = f i := by
  induction L generalizing g with
  | nil =>
    rw [drawOnto,support_pure,Set.mem_singleton_iff] at hg
    rw [hg]
  | cons x xs ih =>
    have ne : i ≠ x := fun e => absent (List.mem_cons.mpr (.inl e))
    rw [drawOnto,mem_support_bind_iff] at hg
    obtain ⟨v,_,hg⟩ := hg
    rw [mem_support_bind_iff] at hg
    obtain ⟨g',hs,hg⟩ := hg
    rw [support_pure,Set.mem_singleton_iff] at hg
    rw [hg,Function.update_of_ne ne]
    exact ih (fun hi => absent (List.mem_cons_of_mem _ hi)) hs

theorem hidden_block_marginal [DecidableEq K] (m : (i : K) → ProbComp (V i)) (L : List K)
    (nd : L.Nodup) (f : (i : K) → V i) {i : K} (mem : i ∈ L) (P : V i → Prop) :
    Pr[fun g => P (g i) | drawOnto m L f] = Pr[P | m i] := by
  have h : 𝒮[drawOnto m L f >>= fun g => pure (g i)] = 𝒮[m i] := by
    rw [evalSPMF_bind_left (product_perm m (List.perm_cons_erase mem) nd f) (fun g => pure (g i))]
    simp only [drawOnto,bind_assoc,pure_bind,Function.update_self]
    trans 𝒮[m i >>= pure]
    · apply evalSPMF_bind_congr' _; intro v
      exact evalSPMF_bind_const_of_probFailure_zero _ (by simp) _
    · rw [bind_pure]
  rw [← event_map (drawOnto m L f) (fun g => g i) P,event_law h]

abbrev Joint (T N : Type) (c : Nat) := Block T N c × Cols N c

def lazyJoint [Fintype N] [DecidableEq N] (red : Raw → N) (c : Nat) (tw : T → N → N)
    (hit : N → N → Bool) (ts : List T) : ProbComp (Joint T N c) := do
  let i ← boundaries red c
  let r ← scan red i.siblings (fun t => tw t i.pad) (hit i.left) pure ts []
  let g ← tables N c
  return ((i,r),fill (r.rev.map Prod.snd) g)

def eagerJoint [Fintype N] (red : Raw → N) (c : Nat) (tw : T → N → N)
    (hit : N → N → Bool) (ts : List T) : ProbComp (Joint T N c) := do
  let i ← boundaries red c
  let g ← tables N c
  return ((i,replay red i.siblings g (fun t => tw t i.pad) (hit i.left) ts []),g)

/-- Disjoint domain: the physical query has address (i,level,left,right).
The product of the column functions is a single function on this tagged
domain. No cell is addressed by two distinct physical keys. -/
theorem forest_completion_joint [DecidableEq K] [Fintype N] [DecidableEq N]
    (red : Raw → N) (c : K → Nat) (tw : (i : K) → T → N → N)
    (hit : (i : K) → N → N → Bool) (ts : K → List T) (keys : List K)
    (f : (i : K) → Joint T N (c i)) :
    𝒮[drawOnto (fun i => lazyJoint red (c i) (tw i) (hit i) (ts i)) keys f] =
    𝒮[drawOnto (fun i => eagerJoint red (c i) (tw i) (hit i) (ts i)) keys f] := by
  apply product_congr; intro i _
  unfold lazyJoint eagerJoint
  apply evalSPMF_bind_congr' _; intro inp
  let k (r : Record (Attempt T N (c i))) (g : Cols N (c i)) : ProbComp (Joint T N (c i)) :=
    pure ((inp,r),g)
  refine (stopped_completion_joint red inp.siblings (fun t => tw i t inp.pad)
    (hit i inp.left) (ts i) [] k).trans ?_
  apply evalSPMF_bind_congr' _; intro g
  change 𝒮[k (replay red inp.siblings (fill [] g) _ _ _ []) (fill [] g)] = _
  rw [fill_empty]

/-- Implant with the *actual* baseline already sampled. E i can store all
ordinary raw coordinates, including the reserved full-root raw. They remain
available to each coordinate's continuation k; only missing cells are fresh. -/
theorem forest_preloaded_joint [DecidableEq K] [Fintype N] [DecidableEq N] {E : K → Type}
    (red : Raw → N) (c : K → Nat) (env : (i : K) → ProbComp (E i))
    (siblings : (i : K) → E i → Sibs N (c i)) (start : (i : K) → E i → T → N)
    (hit : (i : K) → E i → N → Bool) (zero : T) (z : (i : K) → E i → Path N (c i))
    (ts : K → List T) (keys : List K) (f : (i : K) → V i)
    (k : (i : K) → E i → Record (Attempt T N (c i)) → Cols N (c i) → ProbComp (V i)) :
    𝒮[drawOnto (fun i => env i >>= fun e =>
       afterZero red (siblings i e) (start i e) (hit i e) zero (z i e) (ts i) >>= fun r =>
       tables N (c i) >>= fun g => k i e r (fill (r.rev.map Prod.snd) g)) keys f] =
    𝒮[drawOnto (fun i => env i >>= fun e => tables N (c i) >>= fun g =>
       let h := fill [z i e] g
       k i e (replayAfterZero red (siblings i e) h (start i e) (hit i e) zero (z i e) (ts i)) h)
       keys f] := by
  apply product_congr; intro i _
  apply evalSPMF_bind_congr' _; intro e
  exact afterZero_joint red _ _ _ zero (z i e) (ts i) (k i e)

/-- The completeness union is taken on fixed physical keys before interaction;
unlike reveal/fill it doesn't even require a product distribution. -/
theorem forest_exhaustion_union (m : ProbComp A) (keys : List K) (bad : K → A → Prop)
    (d : K → ℝ≥0∞) (h : ∀ i ∈ keys, Pr[bad i | m] ≤ d i) :
    Pr[fun w => ∃ i ∈ keys, bad i w | m] ≤ (keys.map d).sum := by
  induction keys with
  | nil => simp
  | cons i is ih =>
    trans Pr[fun w => bad i w ∨ ∃ j ∈ is, bad j w | m]
    · apply probEvent_mono
      rintro w _ ⟨j,hj,hb⟩
      rcases List.mem_cons.mp hj with eq | hm
      · exact Or.inl (eq ▸ hb)
      · exact Or.inr ⟨j,hm,hb⟩
    · exact (probEvent_or_le _ _ _).trans (add_le_add (h i List.mem_cons_self)
        (ih (fun j hj => h j (List.mem_cons_of_mem i hj))))

/-- SPEC §9 risk 1: exact rational check for the permitted R a² fallback at
both consumers. No search or finite table is normalized for this arithmetic. -/
theorem fallback_site_charges :
    let a : ℚ := 1 / (136 * 2^120) + 1 / 2^184
    let cMax : ℚ := 1 / (136 * 2^120) + 1 / 2^179
    a + 32768 * a^2 < cMax ∧ 123361 / 2^144 + 32768 * a^2 < cMax := by
  norm_num

private theorem fr_times {a b c d : Nat} (hb : b ≠ 0) (hd : d ≠ 0) :
    fr a b * fr c d = fr (a*c) (b*d) := by
  rw [fr_eq_coe a hb,fr_eq_coe c hd,fr_eq_coe _ (Nat.mul_ne_zero hb hd),← ENNReal.coe_mul]
  apply congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
  rw [Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

/-- The same upper bounds at the live ENNReal fraction type. -/
theorem fallback_site_charges_fr :
    let a := fr 1 (136*2^120) + fr 1 (2^184)
    let cap := fr 1 (136*2^120) + fr 1 (2^179)
    a + 32768*a^2 ≤ cap ∧ fr 123361 (2^144) + 32768*a^2 ≤ cap := by
  dsimp only
  have trials : (32768 : ℝ≥0∞) = fr 32768 1 := by simp [fr]
  rw [trials,pow_two]
  constructor <;>
    repeat' first
      | rw [fr_add (by positivity) (by positivity)]
      | rw [fr_times (by positivity) (by positivity)]
  all_goals exact fr_le_fr (by positivity) (by positivity) (by norm_num)

end
end ShrincsGolfCandidate.M167_2832.SecCircuit.PadTable
