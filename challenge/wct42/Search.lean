import ShrincsGolfCandidate.CounterRank.Fields

namespace ShrincsGolfCandidate.CounterRank
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Wire ShrincsGolfCandidate.Wct5.Scheme

theorem first_before42 {β : Type} (h : Hash) (q : Nat → Query) (dec : BitVec 256 → Option β)
    (fuel start hit : Nat) (hs : start≤hit) (he : hit<start+fuel)
    (yes : (dec (h (q hit))).isSome=true) :
    ∃ i v, evalWithAnswerFn h (searchLoop q dec fuel start)=some (i,v) ∧ i≤hit := by
  induction fuel generalizing start with
  | zero => omega
  | succ n ih =>
    rw [searchLoop,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]
    cases hd : dec (h (q start)) with
    | some v => exact ⟨start,v,evalWithAnswerFn_pure _ _,hs⟩
    | none =>
      have hn : start≠hit := by intro eq; subst start; rw [hd] at yes; contradiction
      exact ih (start+1) (by omega) (by omega)

theorem first_in_cap42 {β : Type} (h : Hash) (q : Nat → Query) (dec : BitVec 256 → Option β)
    (cap fuel : Nat) (bound : cap≤fuel) (existsHit : ∃ i<cap,(dec (h (q i))).isSome=true) :
    ∃ i v, evalWithAnswerFn h (searchLoop q dec fuel 0)=some (i,v) ∧ i<cap := by
  obtain ⟨i,hi,ok⟩ := existsHit
  obtain ⟨j,v,hj,hji⟩ := first_before42 h q dec fuel 0 i (Nat.zero_le _) (by omega) ok
  exact ⟨j,v,hj,by omega⟩

def capsFrom (stage : Nat) : List (BitVec 24) → Prop
  | [] => True
  | c::cs => c.toNat<htCap stage ∧ capsFrom (stage+1) cs

theorem caps_append42 {stage : Nat} {cs : List (BitVec 24)} {v : BitVec 24}
    (a : capsFrom stage cs) (b : v.toNat<htCap (stage+cs.length)) : capsFrom stage (cs++[v]) := by
  induction cs generalizing stage with
  | nil => exact ⟨b,trivial⟩
  | cons c cs ih =>
    exact ⟨a.1,ih a.2 (by simpa only [List.length_cons,Nat.add_succ,Nat.succ_add] using b)⟩

theorem caps_index42 {stage : Nat} {cs : List (BitVec 24)} (a : capsFrom stage cs) {i : Nat}
    (hi : i<cs.length) : (cs.getD i 0).toNat<htCap (stage+i) := by
  induction cs generalizing stage i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero => exact a.1
    | succ i =>
      have h := ih a.2 (i:=i) (by simpa using hi)
      simpa only [List.getD_cons_succ,Nat.succ_add,Nat.add_succ] using h

def frame42 (l pos : Nat) (root : Node) (c : Nat) : Query :=
  wireHWots l (pos/2^htHeight l) (pos%2^htHeight l) c root
def next42 (h : Hash) (seed : BitVec 128) (l pos : Nat) (v : WotsDigits) : Node :=
  let vf := fun ci : Nat => if hc : ci<HT_L then (v ⟨ci,hc⟩).val else 0
  (evalWithAnswerFn h (treehashM false seed l (pos/2^htHeight l) (some (pos%2^htHeight l))
    (some vf) (htHeight l) 0)).1

/-- The caller chooses Reach. In the finite-table proof it is the canonical low-tag root
at a valid (layer,position). No condition on unreachable arbitrary roots is needed. -/
theorem ht_early42 (h : Hash) (seed : BitVec 128) (Reach : Nat → Nat → Node → Prop)
    (early : ∀ l pos root, l<D_LAYERS → Reach l pos root →
      ∃ c<htCap l,(decodeWots (h (frame42 l pos root c))).isSome=true)
    (step : ∀ l pos root, l+1<D_LAYERS → Reach l pos root → ∀ v,
      Reach (l+1) (pos/2^htHeight l) (next42 h seed l pos v)) :
    ∀ rem pos root nodes cs, rem≤D_LAYERS → cs.length=D_LAYERS-rem →
      capsFrom 0 cs.reverse → (0<rem → Reach (D_LAYERS-rem) pos root) →
      ∃ out finalCs, evalWithAnswerFn h (signHtLoop seed rem pos root nodes cs)=some (out,finalCs) ∧
        finalCs.length=D_LAYERS ∧ capsFrom 0 finalCs := by
  intro rem
  induction rem with
  | zero =>
    intro pos root nodes cs hr len cap hreach
    exact ⟨nodes,cs.reverse,evalWithAnswerFn_pure _ _,(List.length_reverse.trans len),cap⟩
  | succ rem ih =>
    intro pos root nodes cs hr len cap hreach
    let l := D_LAYERS-(rem+1)
    have hl : l<D_LAYERS := by dsimp [l]; omega
    have here : Reach l pos root := hreach (by omega)
    obtain ⟨ctr,v,hsearch,bnd⟩ := first_in_cap42 h (frame42 l pos root) decodeWots
      (htCap l) M_WOTS (cap_ranges l).2.1 (early l pos root hl here)
    have hs : evalWithAnswerFn h (searchLoop
        (fun c => wireHWots (D_LAYERS-(rem+1)) (pos/2^htHeight (D_LAYERS-(rem+1)))
          (pos%2^htHeight (D_LAYERS-(rem+1))) c root) decodeWots M_WOTS 0)=some (ctr,v) := hsearch
    unfold signHtLoop
    dsimp only
    rw [evalWithAnswerFn_bind]
    rw [hs]
    dsimp only
    rw [evalWithAnswerFn_bind]
    let vf := fun ci : Nat => if hc : ci<HT_L then (v ⟨ci,hc⟩).val else 0
    generalize htree : evalWithAnswerFn h (treehashM false seed l (pos/2^htHeight l)
      (some (pos%2^htHeight l)) (some vf) (htHeight l) 0)=t
    rcases t with ⟨newRoot,auth,chains⟩
    have atroot : next42 h seed l pos v=newRoot := congrArg Prod.fst htree
    have hnext : D_LAYERS-rem=l+1 := by dsimp [l]; omega
    apply ih
    · omega
    · simp only [List.length_cons,len]; omega
    · rw [List.reverse_cons]
      apply caps_append42 cap
      have hb : (BitVec.ofNat 24 ctr).toNat<htCap l :=
        Nat.lt_of_le_of_lt (Nat.mod_le _ _) bnd
      simpa only [List.length_reverse,Nat.zero_add,len] using hb
    · intro has
      rw [hnext,←atroot]
      exact step l pos root (by omega) here v

end ShrincsGolfCandidate.CounterRank
