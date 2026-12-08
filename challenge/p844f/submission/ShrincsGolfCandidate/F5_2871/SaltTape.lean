import ShrincsGolfCandidate.F5_2871.Spec

/-!
# F5_2871 selective-salt tape (`2^25` folded-salt walk)

First-accept swap on an `H_MSG` row, cached fibre coupling, and transplant keeping a fresh row
uniform while honouring a memo.
-/

namespace ShrincsGolfCandidate.F5_2871.Selective
open ShrincsGolf Requests BgsCode Spec OracleComp OracleSpec OracleComp.EvalDist
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024
set_option backward.isDefEq.respectTransparency false

-- gate target of the signer's walk (fixed by the key and the tree answers)
variable {tgt : Nat → Nat}

theorem findCtrAux_spec' (pred : Nat → Bool) :
    ∀ (fuel ctr x : Nat), findCtrAux pred fuel ctr = some x →
      pred x = true ∧ ctr ≤ x ∧ x < ctr + fuel ∧ ∀ y, ctr ≤ y → y < x → pred y = false
  | 0, _, _, h => by simp [findCtrAux] at h
  | fuel + 1, ctr, x, h => by
    unfold findCtrAux at h
    split_ifs at h with hp
    · injection h with hx; subst hx
      exact ⟨hp, le_refl _, by omega, fun y hy hyx => by omega⟩
    · have ih := findCtrAux_spec' pred fuel (ctr + 1) x h
      refine ⟨ih.1, by omega, by omega, fun y hy hyx => ?_⟩
      rcases Nat.eq_or_lt_of_le hy with rfl | hlt
      · simpa using hp
      · exact ih.2.2.2 y hlt hyx

theorem findCtrAux_none' (pred : Nat → Bool) :
    ∀ (fuel ctr : Nat), findCtrAux pred fuel ctr = none → ∀ y, ctr ≤ y → y < ctr + fuel → pred y = false
  | 0, _, _, y, hy, hlt => by omega
  | fuel + 1, ctr, h, y, hy, hlt => by
    unfold findCtrAux at h
    split_ifs at h with hp
    rcases Nat.eq_or_lt_of_le hy with rfl | hlt'
    · simpa using hp
    · exact findCtrAux_none' pred fuel (ctr + 1) h y hlt' (by omega)

abbrev Answer:=BitVec 256
abbrev Counter:=Fin (2^25)
abbrev Answers:=Counter→Answer
variable (tgt) in
abbrev Good:={a:Answer // (hmsgAcceptT tgt) a=true}

variable (tgt) in
noncomputable def first (base:Answers) : Option Counter :=
  (findCtrAux (fun c=>(hmsgAcceptT tgt) (base (Fin.ofNat _ c))) (2^25) 0).map (Fin.ofNat _)

theorem first_good {base:Answers} {k:Counter} (hit:(first tgt) base=some k) : (hmsgAcceptT tgt) (base k)=true := by
  unfold first at hit
  cases h:findCtrAux (fun c=>(hmsgAcceptT tgt) (base (Fin.ofNat _ c))) (2^25) 0 with
  | none=>rw [h] at hit; contradiction
  | some c=>
    simp only [h,Option.map_some,Option.some.injEq] at hit
    rw [←hit];exact (findCtrAux_spec' _ _ _ _ h).1

theorem first_same {a b:Answers} (bits:∀ c:Counter,(hmsgAcceptT tgt) (a c)=(hmsgAcceptT tgt) (b c)) : (first tgt) a=(first tgt) b := by
  unfold first
  congr 2
  funext c;exact bits _

variable (tgt) in
noncomputable def swapRow (base:Answers) (g:(Good tgt)) : Answers×(Good tgt) :=
  match h:(first tgt) base with
  | none=>(base,g)
  | some k=>(Function.update base k g.val,⟨base k,first_good h⟩)

theorem swap_none {base:Answers} (g:(Good tgt)) (h:(first tgt) base=none) : (swapRow tgt) base g=(base,g) := by
  unfold swapRow
  split
  · rfl
  · rename_i k x;rw [h] at x;cases x

theorem swap_some {base:Answers} (g:(Good tgt)) {k:Counter} (h:(first tgt) base=some k) :
    (swapRow tgt) base g=(Function.update base k g.val,⟨base k,first_good h⟩) := by
  unfold swapRow
  split
  · rename_i x;rw [h] at x;cases x
  · rename_i c x;have eq:=Option.some.inj (x.symm.trans h);subst c;rfl

theorem swapRow_accept (base:Answers) (g:(Good tgt)) (c:Counter) :
    (hmsgAcceptT tgt) (((swapRow tgt) base g).1 c)=(hmsgAcceptT tgt) (base c) := by
  classical
  cases h:(first tgt) base with
  | none=>rw [swap_none g h]
  | some k=>
    rw [swap_some g h]
    change (hmsgAcceptT tgt) (Function.update base k g.val c)=_
    by_cases e:c=k
    · subst c;rw [Function.update_self,g.property,first_good h]
    · rw [Function.update_of_ne e]

theorem swapRow_first (base:Answers) (g:(Good tgt)) : (first tgt) ((swapRow tgt) base g).1=(first tgt) base :=
  first_same (swapRow_accept base g)

theorem swapRow_involutive : Function.Involutive (fun v:Answers×(Good tgt)=>(swapRow tgt) v.1 v.2) := by
  classical
  rintro ⟨base,g⟩
  change (swapRow tgt) ((swapRow tgt) base g).1 ((swapRow tgt) base g).2=(base,g)
  cases h:(first tgt) base with
  | none=>rw [swap_none g h];exact swap_none _ h
  | some k=>
    have eq:=swapRow_first base g
    rw [swap_some g h,h] at eq
    rw [swap_some g h,swap_some _ eq]
    apply Prod.ext
    · funext c
      by_cases e:c=k
      · subst c;exact Function.update_self _ _ _
      · simp only [Function.update_of_ne e]
    · apply Subtype.ext;exact Function.update_self _ _ _

variable (tgt) in
noncomputable def rowEquiv : Answers×(Good tgt) ≃ Answers×(Good tgt) where
  toFun v:=(swapRow tgt) v.1 v.2
  invFun v:=(swapRow tgt) v.1 v.2
  left_inv:=swapRow_involutive
  right_inv:=swapRow_involutive

/-- The entire product-uniform law is preserved, even when several counters pass. -/
theorem swapRow_count (event:Answers×(Good tgt)→Prop) :
    Nat.card {v:Answers×(Good tgt) // event ((swapRow tgt) v.1 v.2)} = Nat.card {v:Answers×(Good tgt) // event v} :=
  Nat.card_congr (Equiv.subtypeEquiv (rowEquiv tgt) (fun _=>Iff.rfl))

theorem unchanged_unless_winner (base:Answers) (g:(Good tgt)) (c:Counter) (miss:(first tgt) base≠some c) :
    ((swapRow tgt) base g).1 c=base c := by
  cases h:(first tgt) base with
  | none=>rw [swap_none g h]
  | some k=>
    have neq:c≠k:=by rintro rfl;exact miss h
    rw [swap_some g h];exact Function.update_of_ne neq _ _

theorem cached_negative_unchanged (base:Answers) (g:(Good tgt)) (c:Counter) (reject:(hmsgAcceptT tgt) (base c)=false) :
    ((swapRow tgt) base g).1 c=base c :=
  unchanged_unless_winner base g c (fun h=>Bool.noConfusion (reject.symm.trans (first_good h)))

theorem winner_is_tape (base:Answers) (g:(Good tgt)) (k:Counter) (win:(first tgt) base=some k) :
    ((swapRow tgt) base g).1 k=g.val := by rw [swap_some g win];exact Function.update_self _ _ _

/-- A cache fibre on a single finite H_MSG row. Missing entries are truly unconstrained. -/
abbrev Consistent (cache:Counter→Option Answer) := {t:Answers // ∀ k a, cache k=some a → t k=a}

variable (tgt) in
noncomputable def exposed (cache:Counter→Option Answer) (base:Answers) : Prop :=
  ∃ k,(first tgt) base=some k ∧ (cache k).isSome=true

private theorem swap_respects {cache:Counter→Option Answer} (base:Consistent cache) (g:(Good tgt))
    (fresh:¬(exposed tgt) cache base.val) : ∀ k a,cache k=some a → ((swapRow tgt) base.val g).1 k=a := by
  intro k a seen
  have miss:(first tgt) base.val≠some k:=fun firstK=>fresh ⟨k,firstK,by rw [seen];rfl⟩
  exact (unchanged_unless_winner _ _ _ miss).trans (base.property k a seen)

variable (tgt) in
/-- On an already opened winner the coupling is the identity. On every other fibre
    it exchanges exactly the first accepting answer and the independent good answer. -/
noncomputable def swapCache {cache:Counter→Option Answer} (v:Consistent cache × (Good tgt)) : Consistent cache × (Good tgt) := by
  classical
  exact if h:(exposed tgt) cache v.1.val then v else
    (⟨((swapRow tgt) v.1.val v.2).1,swap_respects v.1 v.2 h⟩,((swapRow tgt) v.1.val v.2).2)

theorem swapCache_involutive (cache:Counter→Option Answer) : Function.Involutive (swapCache tgt (cache:=cache)) := by
  classical
  rintro ⟨r,g⟩
  by_cases e:(exposed tgt) cache r.val
  · simp [swapCache,e]
  · let z:=(swapRow tgt) r.val g
    have same:(first tgt) z.1=(first tgt) r.val:=swapRow_first _ _
    have hidden:¬(exposed tgt) cache z.1:=by unfold exposed;rw [same];exact e
    have twice:(swapRow tgt) z.1 z.2=(r.val,g):=swapRow_involutive (r.val,g)
    have into : (swapCache tgt) (r,g)=(⟨z.1,swap_respects r g e⟩,z.2):=dif_neg e
    rw [into]
    change (if _h:(exposed tgt) cache z.1 then _ else _)=(r,g)
    rw [dif_neg hidden]
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst twice
    · change ((swapRow tgt) z.1 z.2).2=g
      exact congrArg (fun a:Answers×(Good tgt)=>a.2) twice

variable (tgt) in
noncomputable def cacheEquiv (cache:Counter→Option Answer) : Consistent cache × (Good tgt) ≃ Consistent cache × (Good tgt) :=
  ⟨(swapCache tgt),(swapCache tgt),swapCache_involutive cache,swapCache_involutive cache⟩

/-- Equality of the probability of every event on a fixed finite memo, without an independence
    assumption about that memo. This form works for tables with no successful counter. -/
theorem conditional_count (cache:Counter→Option Answer) (E:Consistent cache×(Good tgt)→Prop) :
    Nat.card {x:Consistent cache×(Good tgt) // E ((swapCache tgt) x)}=Nat.card {x:Consistent cache×(Good tgt) // E x} :=
  Nat.card_congr (Equiv.subtypeEquiv ((cacheEquiv tgt) cache) (fun _=>Iff.rfl))

theorem revealed_winner (cache:Counter→Option Answer) (v:Consistent cache×(Good tgt)) (k:Counter)
    (firstK:(first tgt) v.1.val=some k) (hidden:cache k=none) :
    ((swapCache tgt) v).1.val k=v.2.val := by
  classical
  have off:¬(exposed tgt) cache v.1.val:=by
    rintro ⟨c,fc,old⟩
    have eq:=Option.some.inj (fc.symm.trans firstK)
    subst c;rw [hidden] at old;cases old
  unfold swapCache
  rw [dif_neg off]
  exact winner_is_tape _ _ k firstK

/-- Every conflicting memo entry necessarily contains an accepting raw answer. -/
theorem bad_requires_prior_accept {cache:Counter→Option Answer} {r:Consistent cache} (bad:(exposed tgt) cache r.val) :
    ∃ c a,cache c=some a ∧ (hmsgAcceptT tgt) a=true := by
  obtain ⟨c,fc,seen⟩:=bad
  cases he:cache c with
  | none=>rw [he] at seen;cases seen
  | some a=>exact ⟨c,a,he,(congrArg (hmsgAcceptT tgt) (r.property _ _ he)).symm.trans (first_good fc)⟩

abbrev Memo:=Counter→Option Answer
def overlay (memo:Memo) (a:Answers) : Answers := fun c=>(memo c).getD (a c)

private theorem first_exists {a:Answers} {k:Counter} (yes:(hmsgAcceptT tgt) (a k)=true) : ∃ j,(first tgt) a=some j := by
  unfold first
  cases h:findCtrAux (fun c=>(hmsgAcceptT tgt) (a (Fin.ofNat _ c))) (2^25) 0 with
  | some j=>exact ⟨_,rfl⟩
  | none=>
    have hk:=findCtrAux_none' _ _ _ h k.val (Nat.zero_le _) (by exact k.isLt)
    have ident:Fin.ofNat (2^25) k.val=k:=by apply Fin.ext;exact Nat.mod_eq_of_lt k.isLt
    rw [ident,yes] at hk
    cases hk

variable (tgt) in
noncomputable def transplant (memo:Memo) (a:Answers) : Answers :=
  match (first tgt) (overlay memo a),(first tgt) a with
  | some k,some j=> if memo k=none then a ∘ Equiv.swap k j else a
  | _,_=>a

theorem transplant_accept (memo:Memo) (a:Answers) (c:Counter) :
    (hmsgAcceptT tgt) ((transplant tgt) memo a c)=(hmsgAcceptT tgt) (a c) := by
  classical
  cases hk:(first tgt) (overlay memo a) with
  | none=>simp [transplant,hk]
  | some k=>
    cases hj:(first tgt) a with
    | none=>simp [transplant,hk,hj]
    | some j=>
      by_cases unseen:memo k=none
      · have kyes:=first_good hk
        simp only [overlay,unseen,Option.getD_none] at kyes
        have jyes:=first_good hj
        by_cases ck:c=k
        · subst c;simp [transplant,hk,hj,unseen,kyes,jyes]
        · by_cases cj:c=j
          · subst c;simp [transplant,hk,hj,unseen,kyes,jyes]
          · simp [transplant,hk,hj,unseen,Equiv.swap_apply_of_ne_of_ne ck cj]
      · simp [transplant,hk,hj,unseen]

theorem overlay_accept {a b:Answers} (memo:Memo)
    (eq:∀c,(hmsgAcceptT tgt) (a c)=(hmsgAcceptT tgt) (b c)) :
    ∀c,(hmsgAcceptT tgt) (overlay memo a c)=(hmsgAcceptT tgt) (overlay memo b c) := by
  intro c;unfold overlay;cases memo c with
  | none=>exact eq c
  | some _=>rfl

theorem transplant_involutive (memo:Memo) : Function.Involutive ((transplant tgt) memo) := by
  classical
  intro a
  have h₁:=first_same (tgt := tgt) (transplant_accept (tgt := tgt) memo a)
  have h₂:=first_same (tgt := tgt) (overlay_accept memo (transplant_accept (tgt := tgt) memo a))
  unfold transplant at h₁ h₂ ⊢
  cases hk:(first tgt) (overlay memo a) <;> cases hj:(first tgt) a <;> simp only [hk,hj] at h₁ h₂ ⊢
  rename_i k j
  by_cases unseen:memo k=none
  · simp only [unseen,if_true] at h₁ h₂ ⊢
    simp only [h₂,h₁,unseen,if_true]
    funext c;exact congrArg a (Equiv.swap_apply_self _ _ _)
  · simp only [unseen,if_false] at h₁ h₂ ⊢
    simp [hk,hj,unseen]

variable (tgt) in
noncomputable def transplantEquiv (memo:Memo) : Answers ≃ Answers :=
  ⟨(transplant tgt) memo,(transplant tgt) memo,transplant_involutive memo,transplant_involutive memo⟩

/-- Every fresh full table remains exactly uniform after exchanging the two accepting
    coordinates. Cached cells are then read through the ordinary memo overlay. -/
theorem transplant_law (memo:Memo) :
    𝒮[(overlay memo ∘ (transplant tgt) memo) <$> ($ᵗ Answers)] =
    𝒮[overlay memo <$> ($ᵗ Answers)] := by
  have uniform:=evalSPMF_map_bijective_uniform_cross Answers ((transplantEquiv tgt) memo) ((transplantEquiv tgt) memo).bijective
  have mapped:=congrArg (fun d:SPMF Answers=>overlay memo <$> d) uniform
  simpa only [←evalSPMF_map,Functor.map_map,transplantEquiv,Equiv.coe_fn_mk,Function.comp_def] using mapped

variable (tgt) in
noncomputable def conflict (memo:Memo) (a:Answers):Prop := (exposed tgt) memo (overlay memo a)

variable (tgt) in
/-- On the bad branch use the unmodified offline tape. This keeps every actual opening
    below a member of the independent tape's signing history, including bad runs. -/
noncomputable def blindRow (memo:Memo) (a:Answers):Answers := by
  classical
  exact if (conflict tgt) memo a then a else overlay memo ((transplant tgt) memo a)

theorem blindRow_covered (memo:Memo) (a:Answers) (k:Counter) (win:(first tgt) ((blindRow tgt) memo a)=some k) :
    ∃ j, (first tgt) a=some j ∧ (blindRow tgt) memo a k=a j := by
  classical
  by_cases bad:(conflict tgt) memo a
  · exact ⟨k,by simpa [blindRow,bad] using win,by simp [blindRow,bad]⟩
  · rw [blindRow,if_neg bad] at win ⊢
    have kfirst:(first tgt) (overlay memo a)=some k:=(first_same (overlay_accept memo (transplant_accept memo a))).symm.trans win
    have unseen:memo k=none:=by
      cases e:memo k with
      | none=>rfl
      | some v=>exact (bad ⟨k,kfirst,by rw [e];rfl⟩).elim
    have kyes:=first_good kfirst
    simp only [overlay,unseen,Option.getD_none] at kyes
    obtain ⟨j,jfirst⟩:=first_exists kyes
    exact ⟨j,jfirst,by simp [overlay,unseen,transplant,kfirst,jfirst]⟩

theorem overlay_overlay (memo:Memo) (a:Answers) : overlay memo (overlay memo a)=overlay memo a := by
  funext c
  unfold overlay
  cases memo c <;> rfl

/-- The row that the signer installs is predicted exactly when the offline row is. -/
theorem conflict_blindRow (memo:Memo) (a:Answers) : (conflict tgt) memo ((blindRow tgt) memo a) ↔ (conflict tgt) memo a := by
  classical
  by_cases bad:(conflict tgt) memo a
  · simp [blindRow,bad]
  · have eq:(blindRow tgt) memo a=overlay memo ((transplant tgt) memo a):=by simp [blindRow,bad]
    have same:(first tgt) (overlay memo ((transplant tgt) memo a))=(first tgt) (overlay memo a):=
      first_same (overlay_accept memo (transplant_accept memo a))
    rw [eq]
    unfold conflict exposed
    rw [overlay_overlay,same]

/-- Off the bad event the installed row keeps every memoised answer. -/
theorem blindRow_keeps (memo:Memo) (a:Answers) (safe:¬(conflict tgt) memo a) (c:Counter) (v:Answer)
    (seen:memo c=some v) : (blindRow tgt) memo a c=v := by
  classical
  simp [blindRow,safe,overlay,seen]

end ShrincsGolfCandidate.F5_2871.Selective
