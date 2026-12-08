import ShrincsGolfCandidate.Enum15.Full.Root20.RootDigits
namespace ShrincsGolfCandidate.Enum15.Full.Root20
open ShrincsGolfCandidate.Enum15
open ShrincsGolfCandidate.Enum15.Language

theorem rank_bound20 {C N t r : Nat} {a : Answer} (h : selected C N t a=some r) : r<N := by
  obtain ⟨_,hi,_,he⟩:=select_info h
  omega

theorem other_reject20 {C N t u r : Nat} {a : Answer} (h : selected C N t a=some r)
    (ne : t≠u) : selected C N u a=none := by
  cases hh:selected C N u a with
  | none => rfl
  | some s => exact False.elim (ne ((select_info h).2.2.1.symm.trans (select_info hh).2.2.1))

/-- Only accepted answers of the two indicated labels are exchanged. All rejects,
including the all-zero digest, and answers of every other label stay bit for bit identical. -/
def swap20 (C N t u : Nat) (a : Answer) :=
  match selected C N t a with
  | some r => emit20 C u r (upper a) (tag C a)
  | none => match selected C N u a with
    | some r => emit20 C t r (upper a) (tag C a)
    | none => a

theorem swap_keeps_others {C N t u : Nat} {a : Answer}
    (ht : selected C N t a=none) (hu : selected C N u a=none) :
    swap20 C N t u a=a := by simp [swap20,ht,hu]

theorem swap_zero (C N t u : Nat) : swap20 C N t u (0 : Answer)=0 := by
  apply swap_keeps_others <;> simp [selected,lower]

theorem selected_swap {C N : Nat} (room : C*(489*N+1)≤2^136) (t u : Fin C) (a : Answer) :
    selected C N u.val (swap20 C N t.val u.val a)=selected C N t.val a := by
  cases ht:selected C N t.val a with
  | some r =>
    simp only [swap20,ht]
    exact (emit_reads room (rank_bound20 ht) u.isLt _ _).1
  | none =>
    cases hu:selected C N u.val a with
    | none => simp [swap20,ht,hu]
    | some r =>
      have ne : t.val≠u.val := by intro e;rw [e,hu] at ht;contradiction
      simp only [swap20,ht,hu]
      exact other_reject20 (emit_reads room (rank_bound20 hu) t.isLt _ _).1 ne

theorem swap_twice {C N : Nat} (room : C*(489*N+1)≤2^136) (t u : Fin C) (a : Answer) :
    swap20 C N t.val u.val (swap20 C N t.val u.val a)=a := by
  by_cases eq : t.val=u.val
  · rw [←eq]
    have id : ∀ x,swap20 C N t.val t.val x=x := by
      intro x;cases h:selected C N t.val x with
      | none => simp [swap20,h]
      | some r => simpa [swap20,h] using restore_selected h
    rw [id,id]
  · cases ht:selected C N t.val a with
    | some r =>
      let b:=emit20 C u.val r (upper a) (tag C a)
      have h1:=emit_reads room (rank_bound20 ht) u.isLt (upper a) (tag C a)
      have h2:=low_read room (rank_bound20 ht) u.isLt (upper a) (tag C a)
      have h3:=other_reject20 h1.1 (Ne.symm eq)
      have s : swap20 C N t.val u.val a=b := by simp [swap20,ht,b]
      rw [s];simp only [b,swap20,h3,h1.1,h1.2,h2.2.2]
      exact restore_selected ht
    | none =>
      cases hu:selected C N u.val a with
      | none => rw [swap_keeps_others ht hu,swap_keeps_others ht hu]
      | some r =>
        let b:=emit20 C t.val r (upper a) (tag C a)
        have h1:=emit_reads room (rank_bound20 hu) t.isLt (upper a) (tag C a)
        have h2:=low_read room (rank_bound20 hu) t.isLt (upper a) (tag C a)
        have s : swap20 C N t.val u.val a=b := by simp [swap20,ht,hu,b]
        rw [s];simp only [b,swap20,h1.1,h1.2,h2.2.2]
        exact restore_selected hu

/-- Index and rank of the first target hit in the supplied ordered tape; repeated answers
are allowed. No fresh-independence or distinct-address assumption is made here. -/
def first20 (C N t : Nat) : List Answer → Option (Nat×Nat)
  | [] => none
  | a::xs => match selected C N t a with
    | some r => some (0,r)
    | none => (first20 C N t xs).map (fun p=>(p.1+1,p.2))

theorem first_swap {C N : Nat} (room : C*(489*N+1)≤2^136) (t u : Fin C) (xs : List Answer) :
    first20 C N u.val (xs.map (swap20 C N t.val u.val))=first20 C N t.val xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,first20,selected_swap room t u,ih]

/-- A disclosed table is kept at its original answers; subsequent accesses at the same
address always return the same value, including when the tape repeats addresses. -/
def patch20 {κ : Type} (f : κ → Answer → Answer) (seen : κ → Bool) (table : κ → Answer) (k : κ) :=
  if seen k then table k else f k (table k)

theorem patch_seen {κ : Type} (f : κ → Answer → Answer) (seen : κ → Bool) (table : κ → Answer)
    {k : κ} (h : seen k=true) : patch20 f seen table k=table k := by simp [patch20,h]

theorem patch_twice {κ : Type} (f : κ → Answer → Answer) (inv : ∀ k x,f k (f k x)=x)
    (seen : κ → Bool) (table : κ → Answer) : patch20 f seen (patch20 f seen table)=table := by
  funext k; cases h:seen k <;> simp [patch20,h,inv]

/-- The condition for a *disclosed* answer cannot be removed: its two target
decoders must already agree. Unseen addresses are relabelled once regardless of repeats. -/
theorem first_patch {κ : Type} {C N : Nat} (room : C*(489*N+1)≤2^136) (t u : Fin C)
    (seen : κ → Bool) (table : κ → Answer) (ks : List κ)
    (agree : ∀ k∈ks,seen k=true → selected C N u.val (table k)=selected C N t.val (table k)) :
    first20 C N u.val (ks.map (patch20 (fun _=>swap20 C N t.val u.val) seen table))=
      first20 C N t.val (ks.map table) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have h : selected C N u.val (patch20 (fun _=>swap20 C N t.val u.val) seen table k)=
        selected C N t.val (table k) := by
      cases e:seen k with
      | false => simp [patch20,e,selected_swap room t u]
      | true => simpa [patch20,e] using agree k List.mem_cons_self e
    simp only [List.map_cons,first20,h,ih (fun x hx=>agree x (List.mem_cons_of_mem _ hx))]

end ShrincsGolfCandidate.Enum15.Full.Root20
