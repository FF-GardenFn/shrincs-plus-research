import ShrincsGolfCandidate.Sparse.Spec
import ShrincsGolfCandidate.Sparse.FirstSuccess
import ShrincsGolfCandidate.Sparse.Fields

namespace ShrincsGolfCandidate.Sparse
open ShrincsGolf OracleComp ShrincsGolfCandidate.W2.Spec

theorem sparse_ite_false {α : Type} (x y : α) : (if false = true then x else y) = y := rfl

def powDigestAt (H : Hash) (m : Message) (r : Bytes 17) (i : Nat) : BitVec 256 :=
  evalWithAnswerFn H (hashHmsg (BitVec.ofNat 32 i) m r)

def powAccepts (H : Hash) (m : Message) (r : Bytes 17) (i : Nat) : Bool :=
  powGood (powDigestAt H m r i)

/-- Evaluate the actual public decoder scan with a fixed oracle. -/
theorem eval_scan (H : Hash) (m : Message) (r : Bytes 17) (fuel start : Nat) :
    evalWithAnswerFn H (scan m r fuel start) = PackedFirst.scan (powAccepts H m r) fuel start := by
  induction fuel generalizing start with
  | zero => simp only [scan, PackedFirst.scan, evalWithAnswerFn_pure]
  | succ fuel ih =>
    cases flag : powGood (evalWithAnswerFn H (hashHmsg (BitVec.ofNat 32 start) m r)) with
    | false =>
      simpa only [scan, evalWithAnswerFn_bind, PackedFirst.scan, powAccepts, powDigestAt,
        flag, sparse_ite_false] using ih (start+1)
    | true =>
      simp only [scan, evalWithAnswerFn_bind, PackedFirst.scan, powAccepts, powDigestAt,
        flag, ite_true, evalWithAnswerFn_pure]

/-- Project the *first component* of the original bounded signing loop, not just its
    validity predicate. A later success on the same message is not interchangeable. -/
theorem original_pow_result (H : Hash) (m : Message) (r : Bytes 17) (fuel start : Nat) :
    (evalWithAnswerFn H (powGrindLoop m r fuel start)).1 =
    (PackedFirst.scan (powAccepts H m r) fuel start).map
      (fun i => (BitVec.ofNat 32 i, powDigestAt H m r i)) := by
  induction fuel generalizing start with
  | zero => simp only [powGrindLoop, evalWithAnswerFn_pure, PackedFirst.scan, Option.map]
  | succ fuel ih =>
    cases flag : powGood (evalWithAnswerFn H (hashHmsg (BitVec.ofNat 32 start) m r)) with
    | false =>
      simpa only [powGrindLoop, evalWithAnswerFn_bind, evalWithAnswerFn_pure, PackedFirst.scan,
        powAccepts, powDigestAt, flag, sparse_ite_false] using ih (start+1)
    | true =>
      simp only [powGrindLoop, evalWithAnswerFn_bind, evalWithAnswerFn_pure, PackedFirst.scan,
        powAccepts, powDigestAt, flag, ite_true, Option.map]

theorem scan_lt_end (g : Nat → Bool) (fuel start v : Nat)
    (ok : PackedFirst.scan g fuel start = some v) : v < start+fuel := by
  induction fuel generalizing start with
  | zero => cases ok
  | succ fuel ih =>
    cases flag : g start with
    | true =>
      rw [PackedFirst.scan,flag] at ok
      cases Option.some.inj ok
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.succ_le_succ (Nat.le_add_right _ _))
    | false =>
      rw [PackedFirst.scan,flag] at ok
      have t := ih (start+1) ok
      rwa [Nat.succ_add] at t

/-- For any successful original PoW, the received block's scan outputs its literal
    natural counter, and the saved field fits the honest cutoff, for every H. -/
theorem original_pow_block (H : Hash) (m : Message) (r : Bytes 17)
    (p : Bytes 4) (d : BitVec 256)
    (ok : (evalWithAnswerFn H (powGrind m r)).1 = some (p,d)) :
    Exists fun i => i < T_POW ∧ p = BitVec.ofNat 32 i ∧ d = powDigestAt H m r i ∧
      (∀ b, b ≤ i → i < b+32 → evalWithAnswerFn H (scan m r 32 b) = some i) := by
  change (evalWithAnswerFn H (powGrindLoop m r T_POW 0)).1 = some (p,d) at ok
  rw [original_pow_result] at ok
  cases found : PackedFirst.scan (powAccepts H m r) T_POW 0 with
  | none => rw [found] at ok; cases ok
  | some i =>
    rw [found] at ok
    have paired := Option.some.inj ok
    have bound := scan_lt_end _ _ _ _ found
    rw [Nat.zero_add] at bound
    refine ⟨i,bound,(congrArg Prod.fst paired).symm,(congrArg Prod.snd paired).symm,?_⟩
    intro b lo hi
    rw [eval_scan]
    exact PackedFirst.recover _ _ _ _ _ found lo hi

/-- The real WOTS loop returns a counter that originates within its particular
    invocation's half-open interval; no property of digests or tree roots is assumed. -/
theorem original_wots_interval (H : Hash) (l : Fin 5) (t leaf : Nat) (root : Bytes 16)
    (fuel start : Nat) (c : Bytes 3) (d : BitVec 256)
    (ok : (evalWithAnswerFn H (wotsGrindLoop l t leaf root fuel start)).1 = some (c,d)) :
    Exists fun k => start ≤ k ∧ k < start+fuel ∧ c = BitVec.ofNat 24 k := by
  induction fuel generalizing start with
  | zero => simp only [wotsGrindLoop, evalWithAnswerFn_pure] at ok; cases ok
  | succ fuel ih =>
    cases flag : wotsDigestGood (evalWithAnswerFn H (hashDigestC l t leaf root (BitVec.ofNat 24 start))) with
    | true =>
      simp only [wotsGrindLoop, evalWithAnswerFn_bind, flag, ite_true, evalWithAnswerFn_pure] at ok
      exact ⟨start,Nat.le_refl _,Nat.succ_le_succ (Nat.le_add_right _ _),
        (congrArg Prod.fst (Option.some.inj ok)).symm⟩
    | false =>
      simp only [wotsGrindLoop, evalWithAnswerFn_bind, flag, sparse_ite_false,
        evalWithAnswerFn_pure] at ok
      cases ih (start+1) ok with
      | intro k claim =>
        have hi := claim.2.1
        rw [Nat.succ_add] at hi
        exact ⟨k,Nat.le_of_succ_le claim.1,hi,claim.2.2⟩

theorem honest_wots_width (H : Hash) (l : Fin 5) (t leaf : Nat) (root : Bytes 16)
    (c : Bytes 3) (d : BitVec 256)
    (ok : (evalWithAnswerFn H (wotsGrind l t leaf root)).1 = some (c,d)) :
    c.toNat < 2^23 := by
  cases original_wots_interval H l t leaf root T_WOTS 0 c d ok with
  | intro k claim =>
    have hi := claim.2.1
    rw [claim.2.2]
    rw [Nat.zero_add] at hi
    have w23 : k < 2^23 := Nat.lt_trans hi (by decide : T_WOTS < 2^23)
    have w24 : k < 2^24 := Nat.lt_trans w23 (by decide : 2^23 < 2^24)
    change k % 2^24 < 2^23
    rw [Nat.mod_eq_of_lt w24]
    exact w23

/-- A successful original PoW and the honest wire bounds imply successful recovery
    by the actual public decode function, using the actual BitVec start and nonce. -/
theorem decode_original (H : Hash) (m : Message) (y : Bytes 4228) (dig : BitVec 256)
    (sm : SparseWire.small y.getLsbD)
    (found : (evalWithAnswerFn H (powGrind m (y.extractLsb' 0 136))).1 =
      some (y.extractLsb' 136 32,dig)) :
    evalWithAnswerFn H (decode m (pack y)) = some y := by
  cases original_pow_block H m _ _ _ found with
  | intro i success =>
    have lim : i < 2^32 := Nat.lt_trans success.1 (by decide : T_POW < 2^32)
    have cp := congrArg BitVec.toNat success.2.1
    change powField y = i % 2^32 at cp
    rw [Nat.mod_eq_of_lt lim] at cp
    have br := honest_block_range y sm
    rw [cp] at br
    have hit := success.2.2.2 _ br.2.1 br.2.2
    simp only [decode, evalWithAnswerFn_bind, pack_nonce, evalWithAnswerFn_pure]
    change (evalWithAnswerFn H (scan m (y.extractLsb' 0 136) 32 (powField (fill (pack y) 0#5)))).map _ = some y
    rw [hit]
    change some (fill (pack y) (BitVec.ofNat 5 i)) = some y
    rw [←cp,original_low_of_nat,fill_pack_original_low y sm]

/-- Arbitrary compact inputs, including beyond the honest cutoff. This is the
    exact inverse direction needed by same-message strong unforgeability. -/
theorem decoded_reencodes (H : Hash) (m : Message) (x : Bytes 4226) (y : Bytes 4228)
    (ok : evalWithAnswerFn H (decode m x) = some y) : pack y=x := by
  simp only [decode,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at ok
  cases found : evalWithAnswerFn H (scan m (x.extractLsb' 0 136) 32 (powField (fill x 0#5))) with
  | none =>
    change (evalWithAnswerFn H (scan m (x.extractLsb' 0 136) 32 (powField (fill x 0#5)))).map _ = some y at ok
    rw [found] at ok; cases ok
  | some k =>
    change (evalWithAnswerFn H (scan m (x.extractLsb' 0 136) 32 (powField (fill x 0#5)))).map _ = some y at ok
    rw [found] at ok
    have eq : fill x (BitVec.ofNat 5 k) = y := Option.some.inj ok
    exact eq ▸ pack_fill x (BitVec.ofNat 5 k)

end ShrincsGolfCandidate.Sparse
