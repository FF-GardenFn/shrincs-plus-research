import ShrincsGolfCandidate.M167_2832.BudgetsQueries

/-!
# `M167_2832` SIGN Compression Moment Budget (`BudgetsSign.lean`)

Proves `V_signIdeal_le : ∀ sk msg, V zSign (signIdeal sk msg) ∅ ≤ 2 ^ 16`, i.e.,
`E_RO[2^(16 · N_sign / BUDGET_SIGN)] ≤ 2^16` for `signIdeal` (`MemoPR` on `badL3`, `badL2`
with `REJ_CAP = 19`).

The twentieth rejection terminates the loop with `Ujt 20 = 1`. The two attempt
bounds give `Ujt 0 = 20357` for the retry loop. Including the top search and
salt, `V_signIdeal_millionths` bounds the moment by `65189516609 / 1000000 < 2^16`.
-/

namespace ShrincsGolfCandidate.M167_2832.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.BudgetWitnesses
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
-- the 1/1024-bit `zSign_pow_le` witnesses carry exponents up to 1024 (Nat literal folding during unification)
set_option exponentiation.threshold 2048
set_option linter.constructorNameAsVariable false

/-! ### Cache history of the bounded retry loop -/

attribute [local irreducible] searchLoop searchPadM padNonzeroM ordinaryL3HeapM buildL3HeapM
  htSubtreeM htSubtreeCapM htLeafSkipM bgsSignFtsM signHtLayerM

/-- Cache growth during one signing attempt at `pos` up to layer `L`: only `tag < 2` or `covL l' pos` (`l' < L`). -/
def Sub (c0 : RCache) (pos L : Nat) (c : RCache) : Prop :=
  ∀ q, c0 q = none → ¬ (queryTag q < 2 ∨ ∃ l', l' < L ∧ covL l' pos q) → c q = none

theorem Sub_refl (c0 : RCache) (pos L : Nat) : Sub c0 pos L c0 := fun _ h _ => h

theorem Sub_mono {c0 : RCache} {pos L L' : Nat} {c : RCache} (hLL : L ≤ L') (hs : Sub c0 pos L c) :
    Sub c0 pos L' c := by
  intro q h0 hn
  refine hs q h0 fun hh => hn ?_
  rcases hh with h | ⟨l', hl', hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨l', by omega, hc⟩

theorem Sub_run {α : Type} {P : Query → Prop} {oa : OracleComp HashSpec α} (hoa : OnlyQueries P oa)
    {c0 : RCache} {pos L : Nat} (hP : ∀ q, P q → queryTag q < 2 ∨ ∃ l', l' < L ∧ covL l' pos q)
    {c : RCache} (hs : Sub c0 pos L c) : ∀ x ∈ support (roRun oa c), Sub c0 pos L x.2 :=
  fun x hx q h0 hn => roRun_preserves_fresh hoa (fun hq => hn (hP q hq)) c (hs q h0 hn) x hx

theorem Sub_cache {c0 : RCache} {pos L : Nat} {c : RCache} (hs : Sub c0 pos L c) {q0 : Query}
    (hq0 : queryTag q0 < 2 ∨ ∃ l', l' < L ∧ covL l' pos q0) (u : BitVec 256) :
    Sub c0 pos L (c.cacheQuery q0 u) := by
  intro q h0 hn
  rw [QueryCache.cacheQuery_of_ne]
  · exact hs q h0 hn
  · intro heq; subst heq; exact hn hq0


/-- A completed tree at b occupies the physical prefix of the WOTS leaf at b+1. -/
def Owned (l pos : Nat) (q : Query) : Prop :=
  covL l pos q ∨ ∃ b < 2, l = b+1 ∧ joinKey q = some (b, htTree b pos)

private theorem tag_of_joinKey {q : Query} {p : Nat × Nat} (hp : joinKey q = some p) :
    queryTag q = TAG_CIRCUIT := by
  by_contra htag
  have he : (none : Option (Nat × Nat)) = some p :=
    (joinKey_none_of_tag htag).symm.trans hp
  cases he

theorem Owned.not_msg {l p : Nat} {q : Query} (hc : Owned l p q) :
    queryTag q ≠ TAG_H_MSG := by
  rcases hc with hw | ⟨b, _, _, hk⟩
  · rw [queryTag_of_covL hw]; decide
  · rw [tag_of_joinKey hk]; decide

private theorem owned_inj {l l' pos pos' : Nat} {q : Query} (hl : l < D_LAYERS)
    (hl' : l' < D_LAYERS) (hp : pos < 2^38) (hp' : pos' < 2^38)
    (a : Owned l pos q) (b : Owned l' pos' q) :
    l = l' ∧ pos / 2^htBitOffset l = pos' / 2^htBitOffset l := by
  rcases a with a | ⟨i,hi,rfl,ha⟩ <;> rcases b with b | ⟨j,hj,rfl,hb⟩
  · exact covL_inj hl hl' hp hp' a b
  · have e := (queryTag_of_covL a).symm.trans (tag_of_joinKey hb); contradiction
  · have e := (queryTag_of_covL b).symm.trans (tag_of_joinKey ha); contradiction
  · obtain ⟨eq,he⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans hb))
    subst j
    refine ⟨rfl, ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact he

/-- L WOTS tapes may have been touched; B lower trees may have been built.
    Immediately after a WOTS miss at l these limits are l+1 and l, respectively. -/
structure Visit (c0 : RCache) (pos L B : Nat) (c : RCache) : Prop where
  wots : Sub c0 pos L c
  builds : ∀ b u q, b < 2 → joinKey q = some (b,u) → c0 q = none →
    (b < B ∧ u = htTree b pos) ∨ c q = none

theorem Visit.start (c : RCache) (pos : Nat) : Visit c pos 0 0 c :=
  ⟨Sub_refl c pos 0, fun _ _ _ _ _ h => Or.inr h⟩

theorem Visit.widen {c0 pos L B c L' B'} (v : Visit c0 pos L B c)
    (hL : L ≤ L') (hB : B ≤ B') : Visit c0 pos L' B' c := by
  refine ⟨Sub_mono hL v.wots, ?_⟩
  intro b u q hb hq h0
  exact (v.builds b u q hb hq h0).imp (fun h => ⟨lt_of_lt_of_le h.1 hB,h.2⟩) id

theorem Visit.leaf {c0 pos L B c} (v : Visit c0 pos L B c)
    {α : Type} {p : OracleComp HashSpec α} (hf : OnlyQueries LeafFrame p)
    (x : α × RCache) (hx : x ∈ support (roRun p c)) : Visit c0 pos L B x.2 := by
  refine ⟨Sub_run hf (fun _ h => Or.inl h.1) v.wots x hx, ?_⟩
  intro b u q hb hq h0
  apply (v.builds b u q hb hq h0).imp id
  intro hc; exact roRun_preserves_fresh hf (fun h => by rw [h.2] at hq; contradiction) _ hc x hx

theorem Visit.tree {c0 pos L B c l} (v : Visit c0 pos L B c)
    (hl : l < D_LAYERS) (hbuilt : l < B) (hp : pos < 2^38)
    {α : Type} {p : OracleComp HashSpec α} (hf : OnlyQueries (TreeFrame l (htTree l pos)) p)
    (x : α × RCache) (hx : x ∈ support (roRun p c)) : Visit c0 pos L B x.2 := by
  refine ⟨Sub_run hf (fun _ h => Or.inl h.1) v.wots x hx, ?_⟩
  intro b u q hb hq h0
  by_cases hit : b < B ∧ u = htTree b pos
  · exact Or.inl hit
  · refine Or.inr (roRun_preserves_fresh hf (fun h => ?_) _ ((v.builds _ _ _ hb hq h0).resolve_left hit) x hx)
    rcases h.2 with hn | he
    · rw [hn] at hq; contradiction
    · rw [Nat.mod_eq_of_lt (show l < 16 by unfold D_LAYERS at hl; omega),
          Nat.mod_eq_of_lt (htTree_lt hp)] at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans he))
      exact hit ⟨hbuilt,rfl⟩

theorem Visit.counter {c0 pos L B c l q} (v : Visit c0 pos L B c)
    (hl : l < L) (hc : covL l pos q) (a : BitVec 256) :
    Visit c0 pos L B (c.cacheQuery q a) := by
  refine ⟨Sub_cache v.wots (Or.inr ⟨l,hl,hc⟩) a, ?_⟩
  intro b u r hb hr h0
  have hne : r ≠ q := by
    rintro rfl
    have := (queryTag_of_covL hc).symm.trans (tag_of_joinKey hr); contradiction
  rw [QueryCache.cacheQuery_of_ne _ _ hne]
  exact v.builds _ _ _ hb hr h0

theorem Visit.afterMiss {c0 pos l c} (v : Visit c0 pos (l+1) l c)
    {j p q} (hq : Owned j p q) (h0 : c0 q = none)
    (hn : ∀ i ≤ l, ¬ Owned i pos q) : c q = none := by
  rcases hq with hw | ⟨b,hb,rfl,he⟩
  · refine v.wots _ h0 ?_
    rintro (ht | ⟨i,hi,hw'⟩)
    · rw [queryTag_of_covL hw] at ht; contradiction
    · exact hn i (by omega) (Or.inl hw')
  · rcases v.builds _ _ _ hb he h0 with ⟨hi,ht⟩ | h
    · exact (hn (b+1) (by omega) (Or.inr ⟨b,hb,rfl,by simpa only [ht] using he⟩)).elim
    · exact h

private theorem gd_posNat_lt_pow38 (gd : GoodDigest) : gd.posNat < 2 ^ 38 := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htN] at h0 h1 h2 h3 ⊢
  omega

private theorem gd_htLeafAt_lt' (gd : GoodDigest) {ly : Nat} (hly : ly < 4) :
    gd.htLeafAt ly < htN ly := by
  have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact gd.lf0.isLt
  · exact gd.lf1.isLt
  · exact gd.lf2.isLt
  · exact gd.lf3.isLt

private theorem gd_sib_lt_htN (gd : GoodDigest) {ly : Nat} (hly : ly < 4) :
    gd.htLeafAt ly ^^^ 1 < htN ly := by
  have hlt := gd_htLeafAt_lt' gd hly
  have hev : htN ly % 2 = 0 := by
    have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hnat : ∀ n k, n % 2 = 0 → k < n → k ^^^ 1 < n := by
    intro n k hn hk
    by_cases hpar : k % 2 = 0
    · have hx : k ^^^ 1 = k + 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_zero]; omega
        | succ i =>
          have h1 : (1 : Nat).testBit (i + 1) = false := by simp [Nat.testBit_succ]
          have h2 : (k + 1).testBit (i + 1) = k.testBit (i + 1) := by
            rw [Nat.testBit_succ, Nat.testBit_succ, show (k + 1) / 2 = k / 2 by omega]
          rw [Nat.testBit_xor, h1, Bool.xor_false, h2]
      omega
    · have hx : k ^^^ 1 = k - 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_zero]; omega
        | succ i =>
          have h1 : (1 : Nat).testBit (i + 1) = false := by simp [Nat.testBit_succ]
          have h2 : (k - 1).testBit (i + 1) = k.testBit (i + 1) := by
            rw [Nat.testBit_succ, Nat.testBit_succ, show (k - 1) / 2 = k / 2 by omega]
          rw [Nat.testBit_xor, h1, Bool.xor_false, h2]
      omega
  exact hnat _ _ hev hlt


/-- Loop invariant for `signTryLoopMemo` at step `(trial, rejCnt, badL3, badL2)` and cache `c`. -/
structure LoopInv (r0 : RVal) (msg : Message) (trial rejCnt : Nat)
    (badL3 : List Nat) (badL2 : List (Nat × Nat)) (c : RCache) : Prop where
  hMsgFresh : ∀ s, trial ≤ s → s < M_FTS → c (wireHMsg (rAt r0 s) msg) = none
  hL3Fresh  : ∀ gd : GoodDigest, ¬ badL3.contains gd.lf3.val →
      ∀ q, Owned 3 gd.posNat q → c q = none
  hL2Fresh  : ∀ gd : GoodDigest, ¬ (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) →
      ∀ q, Owned 2 gd.posNat q → c q = none
  hDanger   : ∃ dangerL1 : List (Nat × Nat × Nat),
      dangerL1.length ≤ rejCnt ∧
      ∀ gd : GoodDigest,
        ¬ (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) →
        ¬ dangerL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) →
        ∀ ly < 2, ∀ q, Owned ly gd.posNat q → c q = none
  hSkipLen  : badL3.length + badL2.length ≤ rejCnt

private theorem gd_prefix_eq_of_lf3 (gd gd' : GoodDigest) (h : gd.posNat / 2 ^ htBitOffset 3 = gd'.posNat / 2 ^ htBitOffset 3) :
    gd.lf3.val = gd'.lf3.val := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  have h0' := gd'.lf0.isLt; have h1' := gd'.lf1.isLt; have h2' := gd'.lf2.isLt; have h3' := gd'.lf3.isLt
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htBitOffset, htN] at h h0 h1 h2 h3 h0' h1' h2' h3'
  omega

private theorem gd_prefix_eq_of_lf2 (gd gd' : GoodDigest) (h : gd.posNat / 2 ^ htBitOffset 2 = gd'.posNat / 2 ^ htBitOffset 2) :
    gd.lf3.val = gd'.lf3.val ∧ gd.lf2.val = gd'.lf2.val := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  have h0' := gd'.lf0.isLt; have h1' := gd'.lf1.isLt; have h2' := gd'.lf2.isLt; have h3' := gd'.lf3.isLt
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htBitOffset, htN] at h h0 h1 h2 h3 h0' h1' h2' h3'
  omega

private theorem gd_prefix_eq_of_lf1 (gd gd' : GoodDigest) (h : gd.posNat / 2 ^ htBitOffset 1 = gd'.posNat / 2 ^ htBitOffset 1) :
    gd.lf3.val = gd'.lf3.val ∧ gd.lf2.val = gd'.lf2.val ∧ gd.lf1.val = gd'.lf1.val := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  have h0' := gd'.lf0.isLt; have h1' := gd'.lf1.isLt; have h2' := gd'.lf2.isLt; have h3' := gd'.lf3.isLt
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htBitOffset, htN] at h h0 h1 h2 h3 h0' h1' h2' h3'
  omega

private theorem rAt_inj {r0 : RVal} {s s' : Nat} (hs : s < M_FTS) (hs' : s' < M_FTS)
    (heq : rAt r0 s = rAt r0 s') : s = s' := by
  unfold rAt at heq
  have h297 : s < 2 ^ R_BITS := lt_trans hs (by decide)
  have h297' : s' < 2 ^ R_BITS := lt_trans hs' (by decide)
  have hsub : BitVec.ofNat R_BITS s = BitVec.ofNat R_BITS s' := add_left_cancel heq
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h297, Nat.mod_eq_of_lt h297'] at hnat
  exact hnat

private theorem LoopInv.cacheHMsg {r0 : RVal} {msg : Message} {trial rejCnt : Nat}
    {badL3 : List Nat} {badL2 : List (Nat × Nat)} {c : RCache}
    (hinv : LoopInv r0 msg trial rejCnt badL3 badL2 c) (ht : trial < M_FTS) (u : BitVec 256) :
    LoopInv r0 msg (trial + 1) rejCnt badL3 badL2 (c.cacheQuery (wireHMsg (rAt r0 trial) msg) u) := by
  have hneMsg : ∀ s, trial + 1 ≤ s → s < M_FTS → wireHMsg (rAt r0 s) msg ≠ wireHMsg (rAt r0 trial) msg := by
    intro s hs hsb heq
    have := rAt_inj hsb ht (wireHMsg_inj heq).1; omega
  have hneWots : ∀ l pos q, Owned l pos q → q ≠ wireHMsg (rAt r0 trial) msg := by
    intro l pos q hq heq
    exact hq.not_msg ((congrArg queryTag heq).trans (queryTag_wireHMsg _ _))
  refine ⟨fun s hs hsb => by rw [QueryCache.cacheQuery_of_ne _ _ (hneMsg s hs hsb)]; exact hinv.hMsgFresh s (by omega) hsb,
    fun gd h3 q hq => by rw [QueryCache.cacheQuery_of_ne _ _ (hneWots _ _ _ hq)]; exact hinv.hL3Fresh gd h3 q hq,
    fun gd h23 q hq => by rw [QueryCache.cacheQuery_of_ne _ _ (hneWots _ _ _ hq)]; exact hinv.hL2Fresh gd h23 q hq,
    ?_, hinv.hSkipLen⟩
  obtain ⟨dL1, hdLen, hdFr⟩ := hinv.hDanger
  exact ⟨dL1, hdLen, fun gd h23 hd ly hly q hq => by
    rw [QueryCache.cacheQuery_of_ne _ _ (hneWots _ _ _ hq)]; exact hdFr gd h23 hd ly hly q hq⟩

private theorem LoopInv.afterReject {r0 : RVal} {msg : Message} {trial rejCnt : Nat}
    {badL3 : List Nat} {badL2 : List (Nat × Nat)} {c0 c : RCache}
    (hinv : LoopInv r0 msg (trial + 1) rejCnt badL3 badL2 c0)
    (gd : GoodDigest) {ly : Nat} (hly : ly < D_LAYERS) (hsub : Visit c0 gd.posNat (ly + 1) ly c) :
    let badL3' := if ly = 3 then gd.lf3.val :: badL3 else badL3
    let badL2' := if ly = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
    LoopInv r0 msg (trial + 1) (rejCnt + 1) badL3' badL2' c := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hsb
    apply hsub.wots _ (hinv.hMsgFresh s hs hsb)
    rintro (ht | ⟨_,_,hw⟩)
    · rw [queryTag_wireHMsg] at ht; contradiction
    · exact (Owned.not_msg (Or.inl hw)) (queryTag_wireHMsg ..)
  · intro gd' hnot3 q hq
    have hnot3_old : ¬ badL3.contains gd'.lf3.val := by
      split_ifs at hnot3 with h3
      · intro hm; exact hnot3 (by simp [List.contains_eq_mem] at hm ⊢; exact Or.inr hm)
      · exact hnot3
    refine hsub.afterMiss hq (hinv.hL3Fresh gd' hnot3_old q hq) fun l' hl' hcov => ?_
    have hinj := owned_inj (by decide) (by unfold D_LAYERS at hly ⊢; omega) (gd_posNat_lt_pow38 gd')
      (gd_posNat_lt_pow38 gd) hq hcov
    have hl'3 : l' = 3 := hinj.1.symm
    have hly3 : ly = 3 := by unfold D_LAYERS at hly; omega
    subst hly3
    have heq3 := gd_prefix_eq_of_lf3 gd' gd hinj.2
    simp only [↓reduceIte, List.contains_eq_mem, List.mem_cons, decide_eq_true_eq] at hnot3
    exact hnot3 (Or.inl heq3)
  · intro gd' hnot23 q hq
    have hnot23_old : ¬ (badL3.contains gd'.lf3.val || badL2.contains (gd'.lf3.val, gd'.lf2.val)) := by
      intro hm; apply hnot23
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hm ⊢
      rcases hm with h3 | h2
      · left; split_ifs <;> simp [h3]
      · right; split_ifs <;> simp [h2]
    refine hsub.afterMiss hq (hinv.hL2Fresh gd' hnot23_old q hq) fun l' hl' hcov => ?_
    have hinj := owned_inj (by decide) (by unfold D_LAYERS at hly ⊢; omega) (gd_posNat_lt_pow38 gd')
      (gd_posNat_lt_pow38 gd) hq hcov
    have hl'2 : l' = 2 := hinj.1.symm
    have ⟨heq3, heq2⟩ := gd_prefix_eq_of_lf2 gd' gd hinj.2
    have hge2 : ly = 2 ∨ ly = 3 := by unfold D_LAYERS at hly; omega
    rcases hge2 with rfl | rfl
    · simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte, Bool.or_eq_true, List.contains_eq_mem,
        List.mem_cons, decide_eq_true_eq, Prod.mk.injEq] at hnot23
      exact hnot23 (Or.inr (Or.inl ⟨heq3, heq2⟩))
    · simp only [↓reduceIte, show (3 : Nat) ≠ 2 by decide, Bool.or_eq_true, List.contains_eq_mem,
        List.mem_cons, decide_eq_true_eq] at hnot23
      exact hnot23 (Or.inl (Or.inl heq3))
  · obtain ⟨dL1, hdLen, hdFr⟩ := hinv.hDanger
    let dL1' := if ly < 2 then (gd.lf3.val, gd.lf2.val, gd.lf1.val) :: dL1 else dL1
    have hdLen' : dL1'.length ≤ rejCnt + 1 := by
      dsimp only [dL1']
      split_ifs
      · simp only [List.length_cons]; omega
      · exact Nat.le_succ_of_le hdLen
    refine ⟨dL1', hdLen', ?_⟩
    intro gd' hnot23 hnotD ly' hly' q hq
    have hnot23_old : ¬ (badL3.contains gd'.lf3.val || badL2.contains (gd'.lf3.val, gd'.lf2.val)) := by
      intro hm; apply hnot23
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hm ⊢
      rcases hm with h3 | h2
      · left; split_ifs <;> simp [h3]
      · right; split_ifs <;> simp [h2]
    have hnotD_old : ¬ dL1.contains (gd'.lf3.val, gd'.lf2.val, gd'.lf1.val) := by
      intro hm; apply hnotD
      dsimp only [dL1']
      split_ifs
      · simp only [List.contains_eq_mem, List.mem_cons, decide_eq_true_eq] at hm ⊢; exact Or.inr hm
      · exact hm
    refine hsub.afterMiss hq (hdFr gd' hnot23_old hnotD_old ly' hly' q hq) fun l' hl' hcov => ?_
    have hinj := owned_inj (by unfold D_LAYERS; omega) (by unfold D_LAYERS at hly ⊢; omega)
      (gd_posNat_lt_pow38 gd') (gd_posNat_lt_pow38 gd) hq hcov
    have heqL : l' = ly' := hinj.1.symm
    have hpref1 := prefix_mono (by omega : ly' ≤ 1) (by decide) hinj.2
    have ⟨heq3, heq2, heq1⟩ := gd_prefix_eq_of_lf1 gd' gd hpref1
    by_cases hlt2 : ly < 2
    · simp only [dL1', hlt2, ↓reduceIte, List.contains_eq_mem, List.mem_cons, decide_eq_true_eq,
        Prod.mk.injEq] at hnotD
      exact hnotD (Or.inl ⟨heq3, heq2, heq1⟩)
    · have h23 : ly = 2 ∨ ly = 3 := by unfold D_LAYERS at hly; omega
      rcases h23 with rfl | rfl
      · simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte, Bool.or_eq_true, List.contains_eq_mem,
          List.mem_cons, decide_eq_true_eq, Prod.mk.injEq] at hnot23
        exact hnot23 (Or.inr (Or.inl ⟨heq3, heq2⟩))
      · simp only [↓reduceIte, show (3 : Nat) ≠ 2 by decide, Bool.or_eq_true, List.contains_eq_mem,
          List.mem_cons, decide_eq_true_eq] at hnot23
        exact hnot23 (Or.inl (Or.inl heq3))
  · have := hinv.hSkipLen
    split_ifs <;> simp <;> omega

/-! ### Numeric Rational Upper Bounds from `BudgetWitnesses` -/

noncomputable def zL3r : ℝ := ((zL3Pre_SN : ℝ) / zL3Pre_SD * 2 ^ zL3Pre_IP) * zrR
noncomputable def zFr : ℝ := (zFr_SN : ℝ) / zFr_SD * 2 ^ zFr_IP

noncomputable def zSibR (l : Nat) : ℝ := if l < 3 then (5017 : ℝ) / 5000 else 1

noncomputable def zTr : Nat → ℝ
  | 0 => (zTr0_SN : ℝ) / zTr0_SD * 2 ^ zTr0_IP
  | 1 => (zTr1_SN : ℝ) / zTr1_SD * 2 ^ zTr1_IP
  | 2 => (zTr2_SN : ℝ) / zTr2_SD * 2 ^ zTr2_IP
  | _ => (zTr3_SN : ℝ) / zTr3_SD * 2 ^ zTr3_IP

noncomputable def zRr : Nat → ℝ
  | 0 => (zRr0_SN : ℝ) / zRr0_SD * 2 ^ zRr0_IP
  | 1 => (zRr1_SN : ℝ) / zRr1_SD * 2 ^ zRr1_IP
  | 2 => (zRr2_SN : ℝ) / zRr2_SD * 2 ^ zRr2_IP
  | _ => (zRr3_SN : ℝ) / zRr3_SD * 2 ^ zRr3_IP

noncomputable def Sr : Nat → ℝ
  | 2 => (SR2_NUM : ℝ) / SR2_DEN
  | _ => (SR0_NUM : ℝ) / SR0_DEN

noncomputable def htSf (l : Nat) : ENNReal := ENNReal.ofReal (Sr l)

theorem zL3r_nonneg : 0 ≤ zL3r := by unfold zL3r; have := zrR_nonneg; positivity
theorem zFr_nonneg : 0 ≤ zFr := by unfold zFr; positivity
theorem zSibR_nonneg (l : Nat) : 0 ≤ zSibR l := by unfold zSibR; split_ifs <;> positivity
theorem zTr_nonneg (l : Nat) : 0 ≤ zTr l := by rcases l with _ | _ | _ | k <;> simp only [zTr] <;> positivity
theorem zRr_nonneg (l : Nat) : 0 ≤ zRr l := by rcases l with _ | _ | _ | k <;> simp only [zRr] <;> positivity
theorem Sr_nonneg (l : Nat) : 0 ≤ Sr l := by rcases l with _ | _ | _ | k <;> simp only [Sr] <;> positivity

private theorem price_names {l : Nat} (hl : l < 4) :
    (PadRow.srQ l : ℝ) = Sr l ∧ (PadRow.zTrQ l : ℝ) = zTr l ∧
    (PadRow.sibQ l : ℝ) = zSibR l ∧ (PadRow.zRrQ l : ℝ) = zRr l := by
  interval_cases l <;> norm_num [PadRow.srQ,PadRow.zTrQ,PadRow.sibQ,PadRow.zRrQ,Sr,zTr,zSibR,zRr,
    PadRow.cast_gridQ,PadRow.cast_fracQ,BudgetWitnesses.zSib_IP,BudgetWitnesses.zSib_SN,BudgetWitnesses.zSib_SD]

theorem zL3_le : zSign ^ (392638 + 1) ≤ ENNReal.ofReal zL3r :=
  PadRow.sign_prefix_price_le

theorem zF_le : zSign ^ BGS_SIGN_BLOCKS ≤ ENNReal.ofReal zFr :=
  PadRow.bgs_price_le

theorem zSib_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htSibCost l ≤ ENNReal.ofReal (zSibR l) := by
  rw [← (price_names hl).2.2.1, show htSibCost l = PadRow.sibBlocks l by
    have h : l < 4 := hl; interval_cases l <;> decide]
  exact PadRow.sib_price_le hl

theorem zSibTree_le {l : Nat} (hl : l < D_LAYERS) :
    zSign ^ (htSibCost l + htTreeCost l) ≤ ENNReal.ofReal (zTr l) := by
  rw [← (price_names hl).2.1, show htSibCost l + htTreeCost l = PadRow.sibBlocks l + PadRow.treeBlocks l by
    have h : l < 4 := hl; interval_cases l <;> decide]
  exact PadRow.tree_price_le hl

theorem zR_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htMaxCtr l ≤ ENNReal.ofReal (zRr l) := by
  rw [← (price_names hl).2.2.2]
  exact PadRow.counter_price_le hl

noncomputable def fmR (l : Nat) : ℝ := ((2 ^ 144 - N_ACC l : Nat) : ℝ) / 2 ^ 144

theorem fmR_nonneg (l : Nat) : 0 ≤ fmR l := by unfold fmR; positivity

theorem failMass_decodeHWotsTarget_eq (l : Nat) :
    failMass (decodeHWotsTarget l 0) = ENNReal.ofReal (fmR l) := by
  rw [failMass_decodeHWotsTarget_zero, fmR, ENNReal.ofReal_div_of_pos (by positivity)]
  simp

/-- Transport the rational WOTS certificate using the actual 144-bit hit count. -/
private theorem htSf_real_step {l : Nat} (hl : l < D_LAYERS)
    (hsum : (N_ACC l : ℝ) / 2 ^ 144 + fmR l = 1) :
    zrR * ((N_ACC l : ℝ) / 2 ^ 144 + fmR l * Sr l) ≤ Sr l := by
  have hhit : (PadRow.wotsHitQ l : ℝ) = (N_ACC l : ℝ) / 2 ^ 144 := by
    simp only [PadRow.wotsHitQ, PadRow.cast_fracQ, N_ACC, Nat.cast_pow, Nat.cast_ofNat]
  have hmiss : 1 - (N_ACC l : ℝ) / 2 ^ 144 = fmR l := by linarith only [hsum]
  have hbase : (PadRow.fracQ ZR_NUM ZR_DEN : ℝ) = zrR :=
    PadRow.cast_fracQ ZR_NUM ZR_DEN
  have lift_le {a b : ℚ} (hab : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hrow := lift_le (PadRow.wots_geo_step hl)
  simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_one,
    hbase, hhit, hmiss, (price_names hl).1] using hrow

theorem htSf_step {l : Nat} (hl : l < D_LAYERS) :
    zSign * ((1 - failMass (decodeHWotsTarget l 0)) + failMass (decodeHWotsTarget l 0) * htSf l) ≤ htSf l := by
  have hsum : (N_ACC l : ℝ) / 2 ^ 144 + fmR l = 1 := by
    rw [fmR, Nat.cast_sub (N_ACC_le l), Nat.cast_pow, Nat.cast_ofNat]
    ring
  have h1 : 1 - failMass (decodeHWotsTarget l 0) = ENNReal.ofReal ((N_ACC l : ℝ) / 2 ^ 144) := by
    rw [failMass_decodeHWotsTarget_eq]
    symm
    refine ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ?_
    rw [← ENNReal.ofReal_add (by positivity) (fmR_nonneg l)]
    rw [hsum, ENNReal.ofReal_one]
  rw [h1, failMass_decodeHWotsTarget_eq, htSf]
  refine (mul_le_mul' zSign_le_zr le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (fmR_nonneg l), ← ENNReal.ofReal_add (by positivity) (mul_nonneg (fmR_nonneg l) (Sr_nonneg l)),
    ← ENNReal.ofReal_mul zrR_nonneg]
  exact ENNReal.ofReal_le_ofReal (htSf_real_step hl hsum)

theorem Fl_le {l : Nat} (hl : l < D_LAYERS) :
    zSign ^ htSibCost l * (zSign * failMass (decodeHWotsTarget l 0)) ^ htMaxCtr l ≤
      ENNReal.ofReal (zSibR l * zRr l * (1 / 2) ^ htPrBits l) := by
  rw [mul_pow, ENNReal.ofReal_mul (mul_nonneg (zSibR_nonneg l) (zRr_nonneg l)),
    ENNReal.ofReal_mul (zSibR_nonneg l), failMass_decodeHWotsTarget_eq,
    ← ENNReal.ofReal_pow (fmR_nonneg l), ← mul_assoc]
  exact mul_le_mul' (mul_le_mul' (zSib_le hl) (zR_le hl)) (ENNReal.ofReal_le_ofReal (ht_range_fail l hl))

/-! ### The two affine attempt bounds and their retry potential -/

open PadRow (a0R b0R a2R b2R hbRec hb4 one_le_Ujt hb4_0_le hb4_2_le levelOK_real)
noncomputable def fmMsgR : ℝ := ((HMSG_DEN_174 - HMSG_PASS_174 : Nat) : ℝ) / HMSG_DEN_174
noncomputable def pAccR : ℝ := (HMSG_PASS_174 : ℝ) / HMSG_DEN_174
theorem a0R_nonneg : 0 ≤ a0R := by unfold PadRow.a0R; positivity
theorem b0R_nonneg : 0 ≤ b0R := by unfold PadRow.b0R; positivity
theorem a2R_nonneg : 0 ≤ a2R := by unfold PadRow.a2R; positivity
theorem b2R_nonneg : 0 ≤ b2R := by unfold PadRow.b2R; positivity
theorem fmMsgR_nonneg : 0 ≤ fmMsgR := by unfold fmMsgR; positivity
theorem pAccR_nonneg : 0 ≤ pAccR := by unfold pAccR; positivity

/-! ### One layer and four-layer attempt moments -/

private def siblingM (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (l : Nat) :
    OracleComp HashSpec Node :=
  if l = 3 then pure (hp.auth0 (gd.htLeafAt l))
  else do let (a,_) ← htLeafM s l (htTree l gd.posNat) (gd.htLeafAt l ^^^ 1) none; pure (merkleNodeOf a)

private def hitM (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (l ctr : Nat)
    (a : Node) (ds : WotsDigits) : OracleComp HashSpec (PadResult (Option HtOut)) := do
  let f := gd.htLeafAt l
  let u := htTree l gd.posNat
  let rem := (auth0Strip l a).1
  if l < 3 then
    let pair ← walkPair s l u f ds a
    let ((x,ax,sx),_) := pair.1
    let ((y,ay,sy),_) := pair.2
    let k := htHeight l - 1
    let left := f < 2^k
    let (s1,chs) := splitStep1Chain l ds ((if left then sx else sy).getD [])
    let auth := (if left then ax else ay) ++ [if left then y else x]
    if padEnabled l then
      match ← searchPadM l u (walkInputs l pair) with
      | .exhausted => pure .exhausted
      | .found w =>
        let p := auth.mapIdx fun h nd => w.lookup h ((f / 2^h) ^^^ 1) nd
        pure (.found (some (ctr,rem,s1,chs,p.drop 1,x,w.lookup k 1 y)))
    else pure (.found (some (ctr,rem,s1,chs,auth.drop 1,x,y)))
  else
    let chs ← htLeafSkipM s 3 0 f ds
    let (s1,rest) := splitStep1Chain 3 ds chs
    pure (.found (some (ctr,rem,s1,rest,hp.authMid f,0,0)))

private theorem bind_cont {α β : Type} (p : OracleComp HashSpec α) {f g : α → OracleComp HashSpec β}
    (eq : ∀ a, f a = g a) : (p >>= f) = (p >>= g) :=
  congrArg (p >>= ·) (funext eq)

private theorem layer_factor (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (l : Nat) (x y : Node) :
    signHtLayerM s hp gd l x y =
      (siblingM s hp gd l >>= fun a =>
        searchLoop (fun j => wireHWots l (htTree l gd.posNat) (gd.htLeafAt l) j x y)
          (decodeHWotsTarget l (auth0Strip l a).2) (htMaxCtr l) 0 >>= fun r =>
        match r with
        | none => pure (.found none)
        | some (ctr,ds) => hitM s hp gd l ctr a ds) := by
  let u := htTree l gd.posNat
  let f := gd.htLeafAt l
  have half : walkHalf = halfWalkM := rfl
  rw [signHtLayerM, signHtLayerWith_eq, layerChoiceM_eq, bind_assoc]
  apply bind_cont (auth0M s hp l u f)
  intro a
  rw [bind_assoc]
  apply bind_cont (htWotsProgram l u f x y a)
  rintro (_ | ⟨ctr,ds⟩)
  · simp only [afterCounterM, pure_bind, LayerChoice.fold]
  · by_cases low : l < 3
    · simp only [afterCounterM, hitM, if_pos low, walkPair, half, bind_assoc, pure_bind]
      apply bind_cont (halfWalkM s l u f ds a 0)
      rintro ⟨⟨nx,ax,sx⟩,cx⟩
      apply bind_cont (halfWalkM s l u f ds a (2^(htHeight l-1)))
      rintro ⟨⟨ny,ay,sy⟩,cy⟩
      by_cases en : padEnabled l = true
      · simp only [afterWalkM, if_pos en, bind_assoc, pure_bind]
        apply bind_cont (searchPadM l u (PadInputs.ofNodes l (fun k i => ((cx++cy).lookup (k,i)).getD 0)))
        intro r
        cases r <;> rfl
      · simp only [afterWalkM, if_neg en, pure_bind, LayerChoice.fold, plainLowerOut]
    · simp only [afterCounterM, hitM, if_neg low, bind_assoc, pure_bind, LayerChoice.fold]

private theorem one_le_g (h l : Nat) : 1 ≤ PadRow.g h l := by
  unfold PadRow.g; split_ifs
  · rw [PadRow.dirty_price_eq]; norm_num
  · exact padFactor_lower_bounds.1
  · exact le_rfl

private theorem one_le_Sr (l : Nat) : 1 ≤ Sr l := by
  have h0 : (1 : ℝ) ≤ (SR0_NUM : ℝ) / SR0_DEN := by norm_num [SR0_NUM, SR0_DEN]
  have h2 : (1 : ℝ) ≤ (SR2_NUM : ℝ) / SR2_DEN := by norm_num [SR2_NUM, SR2_DEN]
  rcases l with _ | _ | _ | l
  · exact h0
  · exact h0
  · exact h2
  · exact h0

private theorem one_le_sign_price {n : Nat} {v : ℝ} (hv : 0 ≤ v)
    (hp : zSign ^ n ≤ ENNReal.ofReal v) : 1 ≤ v := by
  have hpow : (1 : ENNReal) ≤ zSign ^ n := one_le_pow₀ one_le_zSign
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpow.trans hp)
  simpa only [ENNReal.toReal_one, ENNReal.toReal_ofReal hv] using hr

private theorem one_le_hbRec {h l : Nat} (hl : l < 4) {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    1 ≤ hbRec h l a x := by
  obtain ⟨hsr, htr, hsib, hrr⟩ := price_names hl
  have ht := one_le_sign_price (zTr_nonneg l) (zSibTree_le hl)
  have hr := one_le_sign_price (zRr_nonneg l) (zR_le hl)
  have hm := mul_nonneg (zSibR_nonneg l) (zRr_nonneg l)
  have mult {u v : ℝ} (U : 1 ≤ u) (V : 1 ≤ v) : 1 ≤ u*v := by
    simpa only [one_mul] using mul_le_mul U V zero_le_one (zero_le_one.trans U)
  have hit {v : ℝ} (hv : 1 ≤ v) : 1 ≤ v * zTr l * PadRow.g h l * a :=
    mult (mult (mult hv ht) (one_le_g h l)) ha
  by_cases hf : h ≤ l
  · rw [PadRow.hbRec_fresh hf, hsr, htr, hsib, hrr]
    have htape : 0 ≤ (1 / 2 : ℝ) ^ htPrBits l := pow_nonneg (by norm_num) _
    exact (hit (one_le_Sr l)).trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hm htape) hx))
  · rw [PadRow.hbRec_dirty hf, htr, hsib, hrr]
    exact (hit hr).trans (le_add_of_nonneg_right (mul_nonneg hm hx))

private theorem hit_price {γ : Type} (skSeed : BitVec 128) (hp : L3Heap) (gd : GoodDigest)
    {ly L0 : Nat} (hly : ly < D_LAYERS) (ctr : Nat) (a : Node) (ds : WotsDigits) (hv : wotsValidX ly ds)
    (c0 c : RCache) (vc : Visit c0 gd.posNat (ly+1) ly c)
    (hpad : ly < 2 → ¬ (L0 = 2 ∧ ly = 0) →
      ∀ q, joinKey q = some (ly, htTree ly gd.posNat) → c0 q = none)
    (k : PadResult (Option HtOut) → OracleComp HashSpec γ) {Xs : ℝ} (hXs : 1 ≤ Xs)
    (hs : ∀ res c', Visit c0 gd.posNat (ly+1) (ly+1) c' → V zSign (k (.found (some res))) c' ≤ ENNReal.ofReal Xs)
    (he : ∀ c', V zSign (k .exhausted) c' ≤ 1) :
    V zSign (hitM skSeed hp gd ly ctr a ds >>= k) c ≤
      zSign^htTreeCost ly * ENNReal.ofReal (PadRow.g L0 ly * Xs) := by
  let u := htTree ly gd.posNat
  let f := gd.htLeafAt ly
  have hp38 := gd_posNat_lt_pow38 gd
  have hg := zero_le_one.trans (one_le_g L0 ly)
  have vwide := vc.widen le_rfl (Nat.le_succ ly)
  unfold hitM
  by_cases hl : ly < 3
  · rw [if_pos hl, bind_assoc, ENNReal.ofReal_mul hg]
    refine (V_bind_le zSign (walkPair skSeed ly u f ds a) _ c
        (ENNReal.ofReal (PadRow.g L0 ly) * ENNReal.ofReal Xs) ?_).trans
      (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ (fun h =>
        (walk_cost h skSeed hl u f ds hv (gd_sib_lt_htN gd hly) a).le) _) le_rfl)
    rintro ⟨⟨⟨⟨nx,ax,sx⟩,cx⟩,⟨⟨ny,ay,sy⟩,cy⟩⟩,cache⟩ hpair
    let pair : (WalkOut × WalkOut) × RCache := ( ( ((nx,ax,sx),cx), ((ny,ay,sy),cy) ), cache )
    have vpair := vwide.tree hly (Nat.lt_succ_self _) hp38 (walk_frames skSeed ly u f ds a) pair hpair
    -- Expose the guard by reducing just the matches on the two walk outputs and the chain pair.
    dsimp only [splitStep1Chain]
    by_cases hen : padEnabled ly = true
    · simp only [if_pos hen, bind_assoc]
      have hl2 : ly < 2 := by
        have ne : ly ≠ 2 := fun e => (by decide : padEnabled 2 ≠ true) (e ▸ hen)
        omega
      have price : V zSign (searchPadM ly u (walkInputs ly pair.1)) pair.2 ≤ ENNReal.ofReal (PadRow.g L0 ly) := by
        have enabled : ly < 3 ∧ padEnabled ly = true := ⟨hl, hen⟩
        rw [PadRow.g, if_pos enabled]
        by_cases hd : L0 = 2 ∧ ly = 0
        · rw [if_pos hd]
          have dirty : zSign ^ (padJoins ly * (PAD_TRIALS-1)) ≤ ENNReal.ofReal (PadRow.dirtyQ : ℝ) := by
            rw [hd.2]
            exact PadRow.dirty_price_le
          exact (V_of_compBlocks_le zSign one_le_zSign (searchPadM ly u (walkInputs ly pair.1)) _
            (fun h => search_blocks_le h ly u (walkInputs ly pair.1)) pair.2).trans dirty
        · rw [if_neg hd]
          have fresh q (hq : joinKey q = some (ly,u)) : c q = none := by
            rcases vc.builds ly u q hl2 hq (hpad hl2 hd q hq) with ⟨hh,_⟩ | h
            · omega
            · exact h
          have clean := walk_clean skSeed hl2 hen (htTree_lt hp38) (gd_htLeafAt_lt' gd hly) ds a c fresh pair hpair
          have site (j : Nat) (hj : j < 2) : (padJoins j, padMod j) = (4,256) := by
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
            · exact pad_sites.2.1
            · exact pad_sites.2.2
          obtain ⟨d,m⟩ := Prod.mk.inj (site ly hl2)
          have hP : padHit 4 256 ≤ 1 := padHit_lower_bounds.2.le.trans (by norm_num)
          have step := geo_budget_step zSign_le_zr zrR_nonneg hP padFactor_lower_bounds.1 padFactor_lower_denom_pos
          refine (search_bounds hly (htTree_lt hp38) clean (by omega) (Or.inr m) zSign _
            padFactor_lower_bounds.1 ?_ ?_).1
          · rw [d,m]; exact hP
          · rw [d,m]; exact step
      refine (V_bind_le zSign _ _ pair.2 (ENNReal.ofReal Xs) ?_).trans (mul_le_mul' price le_rfl)
      intro y hy
      have vy := vpair.tree hly (Nat.lt_succ_self _) hp38 (frames_search ly u _) y hy
      rcases y with ⟨(_ | w),c'⟩
      · rw [pure_bind]
        have hXsE := ENNReal.ofReal_le_ofReal hXs
        rw [ENNReal.ofReal_one] at hXsE
        exact (he c').trans hXsE
      · rw [pure_bind]; exact hs _ _ vy
    · have disabled : ¬ (ly < 3 ∧ padEnabled ly = true) := fun h => hen h.2
      simp only [if_neg hen, pure_bind]
      rw [PadRow.g, if_neg disabled, ENNReal.ofReal_one, one_mul]
      exact hs _ _ vpair
  · have h3 : ly = 3 := by unfold D_LAYERS at hly; omega
    subst ly
    rw [if_neg hl, bind_assoc, PadRow.g, if_neg (by omega : ¬ (3 < 3 ∧ padEnabled 3 = true)), one_mul]
    refine (V_bind_le zSign _ _ c (ENNReal.ofReal Xs) ?_).trans
      (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => (compBlocks_htLeafSkipM_3 h _ _ _ _ hv).le) c) le_rfl)
    intro x hx; rw [pure_bind]; exact hs _ _ (vwide.leaf (frames_htLeafSkipM ..) x hx)

/-- One-layer `V` bound for `signHtLayerM` followed by a continuation `k`. -/

theorem V_signHtLayerM_cont (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest)
    (ly : Nat) (hly : ly < D_LAYERS) (curL curR : Node) (c0 : RCache) (L0 : Nat)
    (hfr : L0 ≤ ly → ∀ q, covL ly gd.posNat q → c0 q = none)
    (hpad : ly < 2 → ¬ (L0 = 2 ∧ ly = 0) → ∀ q, joinKey q = some (ly,htTree ly gd.posNat) → c0 q = none)
    {γ : Type} (k : PadResult (Option HtOut) → OracleComp HashSpec γ)
    (Xs Xf : ℝ) (hXs1 : 1 ≤ Xs) (hXf0 : 0 ≤ Xf)
    (hks : ∀ res c, Visit c0 gd.posNat (ly+1) (ly+1) c → V zSign (k (.found (some res))) c ≤ ENNReal.ofReal Xs)
    (hkf : ∀ c, Visit c0 gd.posNat (ly+1) ly c → V zSign (k (.found none)) c ≤ ENNReal.ofReal Xf)
    (hke : ∀ c, V zSign (k .exhausted) c ≤ 1)
    (c : RCache) (hsub : Visit c0 gd.posNat ly ly c) :
    V zSign (signHtLayerM skSeed l3Heap gd ly curL curR >>= k) c ≤
      ENNReal.ofReal (hbRec L0 ly Xs Xf) := by
  let tree := htTree ly gd.posNat
  let lf := gd.htLeafAt ly
  have hlfEq : lf = htLeaf ly gd.posNat := (gd.htLeaf_posNat hly).symm
  let authM := siblingM skSeed l3Heap gd ly
  have hauth0 : OnlyQueries LeafFrame authM ∧ ∀ h : Hash, compBlocks h authM ≤ htSibCost ly := by
    dsimp only [authM,siblingM]
    split_ifs with h3
    · subst ly; exact ⟨onlyQueries_pure ..,fun h => (compBlocks_pure ..).le⟩
    · refine ⟨onlyQueries_bind (frames_htLeafM ..) fun _ => onlyQueries_pure _ _, fun h => ?_⟩
      rw [compBlocks_bind, compBlocks_htLeafM _ _ _ _ _ none (fun _ hc => by cases hc),
        compBlocks_pure, Nat.add_zero]
      have hl : ly < 3 := by unfold D_LAYERS at hly; omega
      interval_cases ly <;> decide
  let gCont (a : Node) : Option (Nat × WotsDigits) → OracleComp HashSpec γ := fun found =>
    match found with
    | none => k (.found none)
    | some (ctr,ds) => hitM skSeed l3Heap gd ly ctr a ds >>= k
  let contM (a : Node) := searchLoop (fun ctr => wireHWots ly tree lf ctr curL curR)
    (decodeHWotsTarget ly (auth0Strip ly a).2) (htMaxCtr ly) 0 >>= gCont a
  have hsignEq : signHtLayerM skSeed l3Heap gd ly curL curR >>= k = authM >>= contM := by
    rw [layer_factor, bind_assoc]
    apply bind_cont authM
    intro a
    rw [bind_assoc]
    apply bind_cont (htWotsProgram ly tree lf curL curR a)
    rintro (_ | ⟨_,_⟩)
    · exact pure_bind ..
    · rfl
  rw [hsignEq]
  have hsubAfter : ∀ x ∈ support (roRun authM c), Visit c0 gd.posNat ly ly x.2 :=
    hsub.leaf hauth0.1
  let Y := PadRow.g L0 ly * Xs
  have hXs0 : 0 ≤ Y := mul_nonneg (zero_le_one.trans (one_le_g ..)) (zero_le_one.trans hXs1)
  have hVauth : V zSign authM c ≤ zSign ^ htSibCost ly :=
    V_of_compBlocks_le zSign one_le_zSign authM (htSibCost ly) hauth0.2 c
  let boundCont : ENNReal :=
    if L0 ≤ ly then
      htSf ly * (zSign ^ htTreeCost ly * ENNReal.ofReal Y) +
        (zSign * failMass (decodeHWotsTarget ly 0)) ^ htMaxCtr ly * ENNReal.ofReal Xf
    else
      zSign ^ htMaxCtr ly * (zSign ^ htTreeCost ly * ENNReal.ofReal Y + ENNReal.ofReal Xf)
  have hcont : ∀ auth0 c1, Visit c0 gd.posNat ly ly c1 → V zSign (contM auth0) c1 ≤ boundCont := by
    intro auth0 c1 hsub1
    dsimp only [contM, boundCont]
    have hTgtLt : (auth0Strip ly auth0).2 < htCarryT ly := by
      unfold auth0Strip; exact Nat.mod_lt _ (htCarryT_pos ly)
    have hfmEq : failMass (decodeHWotsTarget ly (auth0Strip ly auth0).2) =
        failMass (decodeHWotsTarget ly 0) :=
      failMass_decodeHWotsTarget_eq_zero ly _ hTgtLt
    have hcov : ∀ s, s < htMaxCtr ly → covL ly gd.posNat (wireHWots ly tree lf s curL curR) := by
      intro s hs
      exact ⟨s, curL, curR, lt_trans hs (htMaxCtr_lt_pow24 ly), by rw [hlfEq]⟩
    have hR : ∀ c' s u, s < htMaxCtr ly → Visit c0 gd.posNat (ly + 1) ly c' →
        Visit c0 gd.posNat (ly + 1) ly (c'.cacheQuery (wireHWots ly tree lf s curL curR) u) := by
      intro c' s u hs hsc
      exact hsc.counter (by omega) (hcov s hs) u
    have hhinj : ∀ s s', s < htMaxCtr ly → s' < htMaxCtr ly →
        wireHWots ly tree lf s curL curR = wireHWots ly tree lf s' curL curR → s = s' := by
      intro s s' hs hs' heq
      have h16 : ly < 16 := lt_of_lt_of_le hly (by unfold D_LAYERS; decide)
      have htr : tree < 2 ^ 64 := htTree_lt (gd_posNat_lt_pow38 gd)
      have hlfl : lf < 4096 := by rw [hlfEq]; exact htLeaf_lt hly
      exact (wireHWots_inj h16 h16 htr htr hlfl hlfl
        (lt_trans hs (htMaxCtr_lt_pow24 ly)) (lt_trans hs' (htMaxCtr_lt_pow24 ly)) heq).2.2.2.1

    have hgs : ∀ c' ctr wdigs u, Visit c0 gd.posNat (ly+1) ly c' →
        decodeHWotsTarget ly (auth0Strip ly auth0).2 u = some wdigs →
        V zSign (gCont auth0 (some (ctr,wdigs))) c' ≤ zSign^htTreeCost ly * ENNReal.ofReal Y := by
      intro c' ctr wdigs u hv hd
      exact hit_price skSeed l3Heap gd hly ctr auth0 wdigs
        ((decodeHWotsCarry_some_iff ..).mp ((decodeHWotsTarget_some_iff ..).mp hd)).1
        c0 c' hv hpad k hXs1 hks hke
    change V zSign (searchLoop (fun ctr => wireHWots ly tree lf ctr curL curR)
        (decodeHWotsTarget ly (auth0Strip ly auth0).2) (htMaxCtr ly) 0 >>= gCont auth0) c1 ≤ _
    split_ifs with hL0
    · have hfresh : ∀ s, 0 ≤ s → s < htMaxCtr ly → c1 (wireHWots ly tree lf s curL curR) = none := by
        intro s _ hs
        have hq := hcov s hs
        refine hsub1.wots _ (hfr hL0 _ hq) ?_
        rintro (ht | ⟨l', hl', hc'⟩)
        · have := queryTag_of_covL hq; simp [TAG_H_WOTS] at this; omega
        · exact covL_layer_ne hly hl' (gd_posNat_lt_pow38 gd) hq hc'
      have hv := V_searchLoop_cont zSign (htSf ly) (fun ctr => wireHWots ly tree lf ctr curL curR)
        (decodeHWotsTarget ly (auth0Strip ly auth0).2) (htMaxCtr ly)
        (fun c _ => blocks_wireHWots _ _ _ _ _ _) hhinj (gCont auth0)
        (zSign ^ htTreeCost ly * ENNReal.ofReal Y) (ENNReal.ofReal Xf)
        (Visit c0 gd.posNat (ly + 1) ly) hR hgs hkf
        (by rw [hfmEq]; exact htSf_step hly) (htMaxCtr ly) 0 (by omega) c1 (hsub1.widen (by omega) le_rfl) hfresh
      rwa [hfmEq] at hv
    · have hgs2 : ∀ c' ctr wdigs u, Visit c0 gd.posNat (ly + 1) ly c' →
          decodeHWotsTarget ly (auth0Strip ly auth0).2 u = some wdigs →
          V zSign (gCont auth0 (some (ctr, wdigs))) c' ≤
            zSign ^ htTreeCost ly * ENNReal.ofReal Y + ENNReal.ofReal Xf :=
        fun c' ctr wdigs u hsc hdec => (hgs c' ctr wdigs u hsc hdec).trans le_self_add
      have hkf2 : ∀ c', Visit c0 gd.posNat (ly + 1) ly c' →
          V zSign (gCont auth0 none) c' ≤
            zSign ^ htTreeCost ly * ENNReal.ofReal Y + ENNReal.ofReal Xf :=
        fun c' hsc => (hkf c' hsc).trans le_add_self
      exact V_searchLoop_crude zSign one_le_zSign (fun ctr => wireHWots ly tree lf ctr curL curR)
        (decodeHWotsTarget ly (auth0Strip ly auth0).2) (htMaxCtr ly)
        (fun c _ => blocks_wireHWots _ _ _ _ _ _) (gCont auth0)
        (zSign ^ htTreeCost ly * ENNReal.ofReal Y + ENNReal.ofReal Xf)
        (Visit c0 gd.posNat (ly + 1) ly) hR hgs2 hkf2
        (htMaxCtr ly) 0 (by omega) c1 (hsub1.widen (by omega) le_rfl)
  -- Combine outer auth0 cost `zSign ^ htSibCost ly` with `hcont` and convert to `ENNReal.ofReal (hbRec L0 ly Xs Xf)`!
  refine (V_bind_le zSign authM contM c boundCont fun x hx => hcont x.1 x.2 (hsubAfter x hx)).trans ?_
  refine (mul_le_mul' hVauth le_rfl).trans ?_
  dsimp only [boundCont]
  obtain ⟨hsr,htr,hsib,hrr⟩ := price_names hly
  split_ifs with hL0
  · rw [PadRow.hbRec_fresh hL0,hsr,htr,hsib,hrr, show Sr ly * zTr ly * PadRow.g L0 ly * Xs = Sr ly * zTr ly * Y by dsimp only [Y]; ring]
    have hLHS : zSign ^ htSibCost ly * (htSf ly * (zSign ^ htTreeCost ly * ENNReal.ofReal Y) +
        (zSign * failMass (decodeHWotsTarget ly 0)) ^ htMaxCtr ly * ENNReal.ofReal Xf) =
        htSf ly * (zSign ^ (htSibCost ly + htTreeCost ly) * ENNReal.ofReal Y) +
        (zSign ^ htSibCost ly * (zSign * failMass (decodeHWotsTarget ly 0)) ^ htMaxCtr ly) * ENNReal.ofReal Xf := by
      rw [pow_add]; ring
    have hgain : 0 ≤ Sr ly * zTr ly := mul_nonneg (Sr_nonneg ly) (zTr_nonneg ly)
    have htape : 0 ≤ (1 / 2 : ℝ) ^ htPrBits ly := pow_nonneg (by norm_num) _
    have hmiss : 0 ≤ zSibR ly * zRr ly * (1 / 2 : ℝ) ^ htPrBits ly :=
      mul_nonneg (mul_nonneg (zSibR_nonneg ly) (zRr_nonneg ly)) htape
    rw [hLHS, ENNReal.ofReal_add (mul_nonneg hgain hXs0) (mul_nonneg hmiss hXf0)]
    apply add_le_add
    · rw [ENNReal.ofReal_mul hgain, ENNReal.ofReal_mul (Sr_nonneg ly),
          mul_assoc (ENNReal.ofReal (Sr ly)) (ENNReal.ofReal (zTr ly)) (ENNReal.ofReal Y)]
      exact mul_le_mul' le_rfl (mul_le_mul' (zSibTree_le hly) le_rfl)
    · rw [ENNReal.ofReal_mul hmiss]
      exact mul_le_mul' (Fl_le hly) le_rfl
  · rw [PadRow.hbRec_dirty hL0,htr,hsib,hrr, show zRr ly * zTr ly * PadRow.g L0 ly * Xs + zSibR ly * zRr ly * Xf = zRr ly * (zTr ly * Y + zSibR ly * Xf) by dsimp only [Y]; ring]
    have hLHS : zSign ^ htSibCost ly * (zSign ^ htMaxCtr ly * (zSign ^ htTreeCost ly * ENNReal.ofReal Y + ENNReal.ofReal Xf)) =
        zSign ^ htMaxCtr ly * (zSign ^ (htSibCost ly + htTreeCost ly) * ENNReal.ofReal Y + zSign ^ htSibCost ly * ENNReal.ofReal Xf) := by
      rw [pow_add]; ring
    rw [hLHS]
    rw [ENNReal.ofReal_mul (zRr_nonneg ly),
      ENNReal.ofReal_add (mul_nonneg (zTr_nonneg ly) hXs0) (mul_nonneg (zSibR_nonneg ly) hXf0),
      ENNReal.ofReal_mul (zTr_nonneg ly), ENNReal.ofReal_mul (zSibR_nonneg ly)]
    exact mul_le_mul' (zR_le hly) (add_le_add (mul_le_mul' (zSibTree_le hly) le_rfl)
      (mul_le_mul' (zSib_le hly) le_rfl))

/-- Full 4-layer attempt bound (`bgsSignFtsM` + HT layers `0..3`) followed by continuation `k`. -/
theorem V_signAttemptM_cont (skSeed : BitVec 128) (l3Heap : L3Heap) (r : RVal) (gd : GoodDigest)
    (c0 : RCache) (L0 : Nat) (hmode : L0 ≤ 2)
    (hfr : ∀ ly, L0 ≤ ly → ly < D_LAYERS → ∀ q, Owned ly gd.posNat q → c0 q = none)
    {γ : Type} (k : PadResult (Sum Nat CompactSig) → OracleComp HashSpec γ)
    (X : ℝ) (hX0 : 0 ≤ X)
    (hkf : ∀ ly c, ly < D_LAYERS → Visit c0 gd.posNat (ly+1) ly c → V zSign (k (.found (.inl ly))) c ≤ ENNReal.ofReal X)
    (hks : ∀ sig c, V zSign (k (.found (.inr sig))) c ≤ 1) (hke : ∀ c, V zSign (k .exhausted) c ≤ 1) :
    V zSign (signAttemptM skSeed l3Heap r gd >>= k) c0 ≤ ENNReal.ofReal (zFr * hb4 L0 X) := by
  have hb3_nn := one_le_hbRec (h := L0) (l := 3) (by decide) (a := (1:ℝ)) le_rfl hX0
  have hb2_nn := one_le_hbRec (h := L0) (l := 2) (by decide) hb3_nn hX0
  have hb1_nn := one_le_hbRec (h := L0) (l := 1) (by decide) hb2_nn hX0
  have W l (hl : l < 4) (ha : L0 ≤ l) q (hw : covL l gd.posNat q) := hfr l ha hl q (Or.inl hw)
  have P l (hl : l < 2) (hd : ¬ (L0 = 2 ∧ l = 0)) q (hp : joinKey q = some (l,htTree l gd.posNat)) :=
    hfr (l+1) (by omega) (by unfold D_LAYERS; omega) q (Or.inr ⟨l,hl,rfl,hp⟩)
  unfold signAttemptM signAttemptWith
  dsimp only
  rw [bind_assoc]
  have hVbgs : V zSign (bgsSignFtsM skSeed gd) c0 ≤ ENNReal.ofReal zFr :=
    (V_of_compBlocks_le zSign one_le_zSign (bgsSignFtsM skSeed gd) BGS_SIGN_BLOCKS
      (fun h => le_of_eq (compBlocks_bgsSignFtsM h skSeed gd)) c0).trans zF_le
  rw [ENNReal.ofReal_mul zFr_nonneg]
  refine (V_bind_le zSign (bgsSignFtsM skSeed gd) _ c0 (ENNReal.ofReal (hb4 L0 X)) ?_).trans
    (mul_le_mul' hVbgs le_rfl)
  intro bgsRes hbgsMem
  have hsub0 := (Visit.start c0 gd.posNat).leaf (frames_bgsSignFtsM skSeed gd) bgsRes hbgsMem
  rcases bgsRes with ⟨⟨⟨bgsL, bgsR⟩, step1Guard, bgsEdges, bgsMerkle⟩, c1⟩
  dsimp only at hsub0 ⊢
  rw [bind_assoc]
  -- Layer 0
  apply V_signHtLayerM_cont skSeed l3Heap gd 0 (by decide) bgsL bgsR c0 L0 (W 0 (by decide)) (P 0) _
    (hbRec L0 1 (hbRec L0 2 (hbRec L0 3 1 X) X) X) X hb1_nn hX0 _ _ _ c1 hsub0
  · rintro ⟨r0, a0, s0, c0l, m0, l0, r0n⟩ c2 hsub1
    dsimp only
    rw [bind_assoc]
    -- Layer 1
    apply V_signHtLayerM_cont skSeed l3Heap gd 1 (by decide) l0 r0n c0 L0 (W 1 (by decide)) (P 1) _
      (hbRec L0 2 (hbRec L0 3 1 X) X) X hb2_nn hX0 _ _ _ c2 hsub1
    · rintro ⟨r1, a1, s1, c1l, m1, l1, r1n⟩ c3 hsub2
      dsimp only
      rw [bind_assoc]
      -- Layer 2
      apply V_signHtLayerM_cont skSeed l3Heap gd 2 (by decide) l1 r1n c0 L0 (W 2 (by decide)) (P 2) _
        (hbRec L0 3 1 X) X hb3_nn hX0 _ _ _ c3 hsub2
      · rintro ⟨r2, a2, s2, c2l, m2, l2, r2n⟩ c4 hsub3
        dsimp only
        rw [bind_assoc]
        -- Layer 3
        apply V_signHtLayerM_cont skSeed l3Heap gd 3 (by decide) l2 r2n c0 L0 (W 3 (by decide)) (P 3) _
          1 X le_rfl hX0 _ _ _ c4 hsub3
        · rintro ⟨r3, a3, s3, c3l, m3, _, _⟩ c5 _
          dsimp only; rw [pure_bind, ENNReal.ofReal_one]; exact hks _ c5
        · intro c' hc'; dsimp only; rw [pure_bind]; exact hkf 3 c' (by decide) hc'
        · intro c'; dsimp only; rw [pure_bind]; exact hke c'
      · intro c' hc'; dsimp only; rw [pure_bind]; exact hkf 2 c' (by decide) hc'
      · intro c'; dsimp only; rw [pure_bind]; exact hke c'
    · intro c' hc'; dsimp only; rw [pure_bind]; exact hkf 1 c' (by decide) hc'
    · intro c'; dsimp only; rw [pure_bind]; exact hke c'
  · intro c' hc'; dsimp only; rw [pure_bind]; exact hkf 0 c' (by decide) hc'
  · intro c'; dsimp only; rw [pure_bind]; exact hke c'

/-! ### Counting veto and danger prefixes -/

/-- Exact fraction counting over `GoodDigest` (`HTPos × BgsChoice`). -/
private theorem sum_goodDigest_indicator_lf3 (x : Nat) :
    ((Finset.univ.filter fun gd : GoodDigest => gd.lf3.val = x).card : Nat) * 416 ≤ Fintype.card GoodDigest := by
  by_cases hx : x < 416
  · let e : {gd : GoodDigest // gd.lf3.val = x} ≃
        Fin (htN 0) × Fin (htN 1) × Fin (htN 2) × BgsChoice := {
      toFun := fun ⟨gd, _⟩ => (gd.lf0, gd.lf1, gd.lf2, gd.bgs)
      invFun := fun ⟨l0, l1, l2, b⟩ =>
        ⟨⟨l0, l1, l2, ⟨x, hx⟩, b.uInit, b.leaves0, b.leaf11, b.rk0, b.rkM, b.rk11⟩, rfl⟩
      left_inv := fun ⟨gd, hgd⟩ => by
        apply Subtype.ext
        rcases gd with ⟨l0, l1, l2, l3, u, ls, l11, r0, rM, r11⟩
        have h3 : (⟨x, hx⟩ : Fin (htN 3)) = l3 := Fin.ext hgd.symm
        simp only [GoodDigest.bgs, h3]
      right_inv := fun ⟨_, _, _, _⟩ => rfl
    }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, card_bgsChoice,
      card_goodDigest]
    unfold HT_INST htN; ring_nf; exact le_rfl
  · have hemp : Finset.univ.filter (fun gd : GoodDigest => gd.lf3.val = x) = ∅ := by
      ext gd; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; have := gd.lf3.isLt; simp [htN] at this; omega
    rw [hemp, Finset.card_empty, Nat.zero_mul]; exact Nat.zero_le _

private theorem sum_goodDigest_indicator_lf321 (x y z : Nat) :
    ((Finset.univ.filter fun gd : GoodDigest => gd.lf3.val = x ∧ gd.lf2.val = y ∧ gd.lf1.val = z).card : Nat) *
        (416 * 512 * 992) ≤ Fintype.card GoodDigest := by
  by_cases hxyz : x < 416 ∧ y < 512 ∧ z < 992
  · obtain ⟨hx, hy, hz⟩ := hxyz
    let e : {gd : GoodDigest // gd.lf3.val = x ∧ gd.lf2.val = y ∧ gd.lf1.val = z} ≃
        Fin (htN 0) × BgsChoice := {
      toFun := fun ⟨gd, _⟩ => (gd.lf0, gd.bgs)
      invFun := fun ⟨l0, b⟩ =>
        ⟨⟨l0, ⟨z, hz⟩, ⟨y, hy⟩, ⟨x, hx⟩, b.uInit, b.leaves0, b.leaf11, b.rk0, b.rkM, b.rk11⟩,
         ⟨rfl, rfl, rfl⟩⟩
      left_inv := fun ⟨gd, h3, h2, h1⟩ => by
        apply Subtype.ext
        rcases gd with ⟨l0, l1, l2, l3, u, ls, l11, r0, rM, r11⟩
        have h1' : (⟨z, hz⟩ : Fin (htN 1)) = l1 := Fin.ext h1.symm
        have h2' : (⟨y, hy⟩ : Fin (htN 2)) = l2 := Fin.ext h2.symm
        have h3' : (⟨x, hx⟩ : Fin (htN 3)) = l3 := Fin.ext h3.symm
        simp only [GoodDigest.bgs, h1', h2', h3']
      right_inv := fun ⟨_, _⟩ => rfl
    }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin,
      card_bgsChoice, card_goodDigest]
    unfold HT_INST htN; ring_nf; exact le_rfl
  · have hemp : Finset.univ.filter (fun gd : GoodDigest => gd.lf3.val = x ∧ gd.lf2.val = y ∧ gd.lf1.val = z) = ∅ := by
      ext gd; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h3, h2, h1⟩
      have := gd.lf3.isLt; have := gd.lf2.isLt; have := gd.lf1.isLt; simp [htN] at *; omega
    rw [hemp, Finset.card_empty, Nat.zero_mul]; exact Nat.zero_le _

private theorem card_filter_contains_le {α β : Type} [Fintype α] [DecidableEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (M N : Nat) (h1 : ∀ x : β, (Finset.univ.filter fun a : α => f a == x).card * M ≤ N)
    (xs : List β) :
    (Finset.univ.filter fun a : α => xs.contains (f a)).card * M ≤ xs.length * N := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hsub : Finset.univ.filter (fun a : α => (x :: rest).contains (f a)) ⊆
        Finset.univ.filter (fun a : α => f a == x) ∪
        Finset.univ.filter (fun a : α => rest.contains (f a)) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.contains_eq_mem, decide_eq_true_eq,
        List.mem_cons, beq_iff_eq, Finset.mem_union] at ha ⊢
      exact ha
    have hcu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hm := Nat.mul_le_mul_right M hcu
    rw [Nat.add_mul] at hm
    have hx := h1 x
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem card_filter_mono {α : Type} [Fintype α]
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ a, p a → q a) :
    (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card :=
  Finset.card_le_card fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a (Finset.mem_filter.mp ha).2⟩

private theorem card_filter_or_le {α : Type} [Fintype α] [DecidableEq α]
    (p q : α → Bool) :
    (Finset.univ.filter fun a : α => p a || q a).card ≤
      (Finset.univ.filter fun a : α => p a).card + (Finset.univ.filter fun a : α => q a).card := by
  have hsub : Finset.univ.filter (fun a : α => p a || q a) ⊆
      Finset.univ.filter (fun a : α => p a) ∪ Finset.univ.filter (fun a : α => q a) := by
    intro a h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, Finset.mem_union] at h ⊢
    exact h
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem card_skip_le (badL3 : List Nat) (badL2 : List (Nat × Nat)) :
    (Finset.univ.filter fun gd : GoodDigest =>
        badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)).card * 416 ≤
      (badL3.length + badL2.length) * Fintype.card GoodDigest := by
  have hcu := card_filter_or_le
    (fun gd : GoodDigest => badL3.contains gd.lf3.val)
    (fun gd : GoodDigest => badL2.contains (gd.lf3.val, gd.lf2.val))
  have h1 := card_filter_contains_le (fun gd : GoodDigest => gd.lf3.val) 416 (Fintype.card GoodDigest)
    (fun x => (Nat.mul_le_mul_right 416
        (card_filter_mono (fun gd : GoodDigest => (gd.lf3.val == x) = true)
          (fun gd : GoodDigest => gd.lf3.val = x) (fun _ h => beq_iff_eq.mp h))).trans
      (sum_goodDigest_indicator_lf3 x)) badL3
  have h2 := card_filter_contains_le (fun gd : GoodDigest => (gd.lf3.val, gd.lf2.val)) 416 (Fintype.card GoodDigest)
    (fun p => (Nat.mul_le_mul_right 416
        (card_filter_mono (fun gd : GoodDigest => ((gd.lf3.val, gd.lf2.val) == p) = true)
          (fun gd : GoodDigest => gd.lf3.val = p.1) (fun _ h => congrArg Prod.fst (beq_iff_eq.mp h)))).trans
      (sum_goodDigest_indicator_lf3 p.1)) badL2
  have hm := Nat.mul_le_mul_right 416 hcu
  rw [Nat.add_mul] at hm
  rw [Nat.add_mul]
  exact Nat.le_trans hm (Nat.add_le_add h1 h2)

private theorem card_danger_le (dangerL1 : List (Nat × Nat × Nat)) :
    (Finset.univ.filter fun gd : GoodDigest =>
        dangerL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val)).card * (416 * 512 * 992) ≤
      dangerL1.length * Fintype.card GoodDigest :=
  card_filter_contains_le (fun gd : GoodDigest => (gd.lf3.val, gd.lf2.val, gd.lf1.val))
    (416 * 512 * 992) (Fintype.card GoodDigest)
    (fun p => (Nat.mul_le_mul_right (416 * 512 * 992)
        (card_filter_mono (fun gd : GoodDigest => ((gd.lf3.val, gd.lf2.val, gd.lf1.val) == p) = true)
          (fun gd : GoodDigest => gd.lf3.val = p.1 ∧ gd.lf2.val = p.2.1 ∧ gd.lf1.val = p.2.2)
          (fun _ h => by
            have h' := beq_iff_eq.mp h
            exact ⟨congrArg Prod.fst h', congrArg (fun q => q.2.1) h', congrArg (fun q => q.2.2) h'⟩))).trans
      (sum_goodDigest_indicator_lf321 p.1 p.2.1 p.2.2)) dangerL1

/-! ### Main Loop Induction & Final `V_signIdeal_le` (`≤ 2^16`) -/

theorem V_signTryLoopMemo_le (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (r0 : RVal) :
    ∀ fuel trial rejCnt badL3 badL2 c,
      trial + fuel ≤ M_FTS → rejCnt ≤ REJ_CAP →
      LoopInv r0 msg trial rejCnt badL3 badL2 c →
      V zSign (signTryLoopMemo skSeed msg l3Heap r0 fuel trial rejCnt badL3 badL2) c ≤
        (Ujt rejCnt : ENNReal) := by
  intro fuel
  induction fuel with
  | zero =>
    intro trial rejCnt badL3 badL2 c _ _ _
    simp only [signTryLoopMemo, V_pure]
    exact_mod_cast one_le_Ujt rejCnt
  | succ fuel ih =>
    intro trial rejCnt badL3 badL2 c htb hrej hinv
    have hrej20 : rejCnt < 20 := by unfold REJ_CAP at hrej; omega
    let targetFn : Nat → Nat := fun lf3 => (authTopStrip (l3Heap.topSib lf3)).2
    have htf : ∀ lf3 < htN 3, targetFn lf3 < HMSG_T_MSG := fun _ _ => by
      unfold targetFn authTopStrip; exact Nat.mod_lt _ (by decide)
    unfold signTryLoopMemo
    rw [V_query, blocks_wireHMsg, pow_one, expectedValue_ro_fresh _ _ (hinv.hMsgFresh trial le_rfl (by omega))]
    -- Split uniform `BitVec 256` expectation into `none` (`failMass`) + sum over `GoodDigest`!
    obtain ⟨dL1, hdLen, hdFr⟩ := hinv.hDanger
    let c' (u : BitVec 256) : RCache := c.cacheQuery (wireHMsg (rAt r0 trial) msg) u
    let step (u : BitVec 256) : ENNReal :=
      V zSign (match decodeHMsgTarget targetFn u with
        | none => signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt badL3 badL2
        | some gd =>
          if badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val) then
            signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt badL3 badL2
          else
            signAttemptM skSeed l3Heap (rAt r0 trial) gd >>= fun res =>
              match res with
              | .exhausted => pure none
              | .found (.inr sig) => pure (some sig)
              | .found (.inl failedLayer) =>
                let badL3' := if failedLayer = 3 then gd.lf3.val :: badL3 else badL3
                let badL2' := if failedLayer = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
                let rejCnt' := rejCnt + 1
                if rejCnt' > REJ_CAP then pure none
                else signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt' badL3' badL2') (c' u)
    let gdBnd (gd : GoodDigest) : ENNReal :=
      if badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val) then
        (Ujt rejCnt : ENNReal)
      else if dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) then
        ENNReal.ofReal (zFr * (a2R + b2R * (Ujt (rejCnt + 1) : ℝ)))
      else
        ENNReal.ofReal (zFr * (a0R + b0R * (Ujt (rejCnt + 1) : ℝ)))
    have hstepLe : ∀ u : BitVec 256, step u ≤
        (if decodeHMsgTarget targetFn u = none then (Ujt rejCnt : ENNReal) else 0) +
        (match decodeHMsgTarget targetFn u with | some gd => gdBnd gd | none => 0) := by
      intro u
      have hinv' := hinv.cacheHMsg (by omega) u
      cases hdec : decodeHMsgTarget targetFn u with
      | none =>
        simp only [step, hdec, ↓reduceIte, add_zero]
        exact ih (trial + 1) rejCnt badL3 badL2 (c' u) (by omega) hrej hinv'
      | some gd =>
        simp only [step, hdec, reduceCtorEq, ↓reduceIte, zero_add]
        by_cases hskip : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
        · simp only [gdBnd, hskip, ↓reduceIte]
          exact ih (trial + 1) rejCnt badL3 badL2 (c' u) (by omega) hrej hinv'
        · have hnotSkip : ¬ (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) := by
            simpa using hskip
          simp only [gdBnd, hskip, Bool.false_eq_true, ↓reduceIte]
          let kAtt : PadResult (Sum Nat CompactSig) → OracleComp HashSpec (Option CompactSig) := fun res =>
            match res with
            | .exhausted => pure none
            | .found (.inr sig) => pure (some sig)
            | .found (.inl failedLayer) =>
              let badL3' := if failedLayer = 3 then gd.lf3.val :: badL3 else badL3
              let badL2' := if failedLayer = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
              let rejCnt' := rejCnt + 1
              if rejCnt' > REJ_CAP then pure none
              else signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt' badL3' badL2'
          have hcontFail : ∀ ly c1, ly < D_LAYERS → Visit (c' u) gd.posNat (ly+1) ly c1 →
              V zSign (kAtt (.found (.inl ly))) c1 ≤ ENNReal.ofReal (Ujt (rejCnt + 1) : ℝ) := by
            intro ly c1 hly hsub1
            dsimp only [kAtt]
            rw [ENNReal.ofReal_natCast]
            by_cases hcap : rejCnt + 1 > REJ_CAP
            · rw [if_pos hcap]; simp only [V_pure]; exact_mod_cast one_le_Ujt (rejCnt + 1)
            · rw [if_neg hcap]
              exact ih (trial + 1) (rejCnt + 1) _ _ c1 (by omega) (by omega)
                (hinv'.afterReject gd hly hsub1)
          have hcontSucc : ∀ sig c1, V zSign (kAtt (.found (.inr sig))) c1 ≤ 1 := fun _ _ => by simp [kAtt]
          by_cases hdang : dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) = true
          · simp only [hdang, ↓reduceIte]
            have hfr2 : ∀ ly, 2 ≤ ly → ly < D_LAYERS → ∀ q, Owned ly gd.posNat q → c' u q = none := by
              intro ly h2 hly q hq
              have h23 : ly = 2 ∨ ly = 3 := by unfold D_LAYERS at hly; omega
              rcases h23 with rfl | rfl
              · exact hinv'.hL2Fresh gd hnotSkip q hq
              · exact hinv'.hL3Fresh gd (fun h => hnotSkip (by rw [h]; rfl)) q hq
            refine (V_signAttemptM_cont skSeed l3Heap (rAt r0 trial) gd (c' u) 2 (by decide) hfr2 kAtt
              (Ujt (rejCnt + 1) : ℝ) (Nat.cast_nonneg _) hcontFail hcontSucc (fun _ => (V_pure ..).le)).trans ?_
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb4_2_le (Nat.cast_nonneg _)) zFr_nonneg)
          · simp only [hdang, Bool.false_eq_true, ↓reduceIte]
            have hnotD : ¬ dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) := by simpa using hdang
            have hfr0 : ∀ ly, 0 ≤ ly → ly < D_LAYERS → ∀ q, Owned ly gd.posNat q → c' u q = none := by
              intro ly _ hly q hq
              have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by unfold D_LAYERS at hly; omega
              rcases hcases with rfl | rfl | rfl | rfl
              · have hneW : q ≠ wireHMsg (rAt r0 trial) msg := by
                  intro heq; exact hq.not_msg ((congrArg queryTag heq).trans (queryTag_wireHMsg _ _))
                dsimp only [c']
                rw [QueryCache.cacheQuery_of_ne _ _ hneW]
                exact hdFr gd hnotSkip hnotD 0 (by decide) q hq
              · have hneW : q ≠ wireHMsg (rAt r0 trial) msg := by
                  intro heq; exact hq.not_msg ((congrArg queryTag heq).trans (queryTag_wireHMsg _ _))
                dsimp only [c']
                rw [QueryCache.cacheQuery_of_ne _ _ hneW]
                exact hdFr gd hnotSkip hnotD 1 (by decide) q hq
              · exact hinv'.hL2Fresh gd hnotSkip q hq
              · exact hinv'.hL3Fresh gd (fun h => hnotSkip (by rw [h]; rfl)) q hq
            refine (V_signAttemptM_cont skSeed l3Heap (rAt r0 trial) gd (c' u) 0 (by decide) hfr0 kAtt
              (Ujt (rejCnt + 1) : ℝ) (Nat.cast_nonneg _) hcontFail hcontSucc (fun _ => (V_pure ..).le)).trans ?_
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb4_0_le (Nat.cast_nonneg _)) zFr_nonneg)
    -- Sum `hstepLe` over uniform `u : BitVec 256`
    have hev : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) step ≤
        failMass (decodeHMsgTarget targetFn) * (Ujt rejCnt : ENNReal) +
        ((HMSG_MULT : ENNReal) / 2 ^ 256) * ∑ gd : GoodDigest, gdBnd gd := by
      refine (expectedValue_mono _ hstepLe).trans ?_
      rw [expectedValue_add]
      refine add_le_add ?_ ?_
      · rw [expectedValue_def, tsum_fintype]
        simp only [probOutput_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat,
          mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, failMass, div_eq_mul_inv]
        ring_nf; exact le_rfl
      · rw [expectedValue_def, tsum_fintype]
        simp only [probOutput_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]
        rw [← Finset.mul_sum,
          show (∑ i : BitVec 256, match decodeHMsgTarget targetFn i with | some gd => gdBnd gd | none => 0) =
            HMSG_MULT • ∑ gd : GoodDigest, gdBnd gd from sum_decodeHMsgTarget_eq targetFn htf gdBnd,
          nsmul_eq_mul, div_eq_mul_inv, mul_comm ((2 : ENNReal) ^ 256)⁻¹, mul_assoc]
        ring_nf; exact le_rfl
    -- Bound `∑ gd : GoodDigest, gdBnd gd` by `(card_skip / 416) * U_j + |GD| * HB0 + (card_danger / (416*512*992)) * HB2`!
    let A0 : ENNReal := ENNReal.ofReal (zFr * (a0R + b0R * (Ujt (rejCnt + 1) : ℝ)))
    let A2 : ENNReal := ENNReal.ofReal (zFr * (a2R + b2R * (Ujt (rejCnt + 1) : ℝ)))
    have hsumGd : ∑ gd : GoodDigest, gdBnd gd ≤
        ((Finset.univ.filter fun gd : GoodDigest =>
            badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)).card : ENNReal) * (Ujt rejCnt : ENNReal) +
        (Fintype.card GoodDigest : ENNReal) * A0 +
        ((Finset.univ.filter fun gd : GoodDigest =>
            dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val)).card : ENNReal) * A2 := by
      have hpt : ∀ gd : GoodDigest, gdBnd gd ≤
          (if badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val) then (Ujt rejCnt : ENNReal) else 0) +
          A0 +
          (if dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) then A2 else 0) := by
        intro gd; unfold gdBnd
        split_ifs
        · exact le_self_add.trans le_self_add
        · simp only [add_zero]; exact le_self_add
        · simp only [zero_add]; exact le_add_self
        · simp only [zero_add, add_zero]; exact le_rfl
      refine (Finset.sum_le_sum fun gd _ => hpt gd).trans ?_
      simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact le_rfl
    -- Convert everything to `ENNReal.ofReal` and close with `levelOK_real hrej20`!
    have hgdCard : ((HMSG_MULT : ENNReal) / 2 ^ 256) * (Fintype.card GoodDigest : ENNReal) =
        ENNReal.ofReal pAccR := by
      rw [card_goodDigest, div_eq_mul_inv, mul_comm ((HMSG_MULT : ENNReal)), mul_assoc,
        ← Nat.cast_mul, mul_comm HMSG_MULT, hmsg_pass_factor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h256 : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 82 * (HMSG_DEN_174 : ENNReal) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
      rw [h256, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), mul_left_comm,
        ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp),
        one_mul, mul_comm, ← div_eq_mul_inv, pAccR, ENNReal.ofReal_div_of_pos (by unfold HMSG_DEN_174; positivity)]
      simp
    have hskipReal : ((HMSG_MULT : ENNReal) / 2 ^ 256) *
        ((Finset.univ.filter fun gd : GoodDigest =>
            badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)).card : ENNReal) ≤
        ENNReal.ofReal (pAccR * ((rejCnt : ℝ) / 416)) := by
      have hc := (card_skip_le badL3 badL2).trans (Nat.mul_le_mul_right _ hinv.hSkipLen)
      have hcE : ((Finset.univ.filter fun gd : GoodDigest =>
            badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)).card : ENNReal) ≤
          ((rejCnt : ENNReal) / 416) * (Fintype.card GoodDigest : ENNReal) := by
        rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        exact_mod_cast hc
      refine (mul_le_mul' le_rfl hcE).trans ?_
      rw [mul_left_comm, hgdCard, ENNReal.ofReal_mul pAccR_nonneg,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_comm]
    have hdangReal : ((HMSG_MULT : ENNReal) / 2 ^ 256) *
        ((Finset.univ.filter fun gd : GoodDigest =>
            dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val)).card : ENNReal) ≤
        ENNReal.ofReal (pAccR * ((rejCnt : ℝ) / (416 * 512 * 992))) := by
      have hc := (card_danger_le dL1).trans (Nat.mul_le_mul_right _ hdLen)
      have hcE : ((Finset.univ.filter fun gd : GoodDigest =>
            dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val)).card : ENNReal) ≤
          ((rejCnt : ENNReal) / (416 * 512 * 992)) * (Fintype.card GoodDigest : ENNReal) := by
        rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        exact_mod_cast hc
      refine (mul_le_mul' le_rfl hcE).trans ?_
      rw [mul_left_comm, hgdCard, ENNReal.ofReal_mul pAccR_nonneg,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast,
        show ENNReal.ofReal (416 * 512 * 992 : ℝ) = (416 * 512 * 992 : ENNReal) by norm_num, mul_comm]
    have hfmMsg : failMass (decodeHMsgTarget targetFn) = ENNReal.ofReal fmMsgR := by
      rw [failMass_decodeHMsgTarget targetFn htf, fmMsgR,
        ENNReal.ofReal_div_of_pos (by unfold HMSG_DEN_174; positivity)]
      simp
    calc zSign * expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) step
        ≤ ENNReal.ofReal zrR * (failMass (decodeHMsgTarget targetFn) * (Ujt rejCnt : ENNReal) +
            ((HMSG_MULT : ENNReal) / 2 ^ 256) * ∑ gd : GoodDigest, gdBnd gd) :=
          mul_le_mul' zSign_le_zr hev
      _ ≤ ENNReal.ofReal zrR * (ENNReal.ofReal fmMsgR * ENNReal.ofReal (Ujt rejCnt : ℝ) +
            (ENNReal.ofReal (pAccR * ((rejCnt : ℝ) / 416)) * ENNReal.ofReal (Ujt rejCnt : ℝ) +
             ENNReal.ofReal pAccR * A0 +
             ENNReal.ofReal (pAccR * ((rejCnt : ℝ) / (416 * 512 * 992))) * A2)) := by
          refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
          · rw [hfmMsg, ENNReal.ofReal_natCast]
          · refine (mul_le_mul' le_rfl hsumGd).trans ?_
            rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hgdCard, ENNReal.ofReal_natCast]
            exact add_le_add (add_le_add (mul_le_mul' hskipReal le_rfl) le_rfl) (mul_le_mul' hdangReal le_rfl)
      _ = ENNReal.ofReal (zrR * (fmMsgR * (Ujt rejCnt : ℝ) + pAccR * (
            ((rejCnt : ℝ) / 416) * (Ujt rejCnt : ℝ) +
            zFr * (a0R + b0R * (Ujt (rejCnt + 1) : ℝ)) +
            ((rejCnt : ℝ) / (416 * 512 * 992)) * (zFr * (a2R + b2R * (Ujt (rejCnt + 1) : ℝ)))))) := by
          dsimp only [A0, A2]
          have hA0nn : 0 ≤ zFr * (a0R + b0R * (Ujt (rejCnt + 1) : ℝ)) := by
            have := zFr_nonneg; have := a0R_nonneg; have := b0R_nonneg; positivity
          have hA2nn : 0 ≤ zFr * (a2R + b2R * (Ujt (rejCnt + 1) : ℝ)) := by
            have := zFr_nonneg; have := a2R_nonneg; have := b2R_nonneg; positivity
          rw [← ENNReal.ofReal_mul fmMsgR_nonneg,
            ← ENNReal.ofReal_mul (mul_nonneg pAccR_nonneg (by positivity)),
            ← ENNReal.ofReal_mul pAccR_nonneg,
            ← ENNReal.ofReal_mul (mul_nonneg pAccR_nonneg (by positivity)),
            ← ENNReal.ofReal_add (by have := pAccR_nonneg; positivity) (mul_nonneg pAccR_nonneg hA0nn),
            ← ENNReal.ofReal_add (by have := pAccR_nonneg; positivity) (by have := pAccR_nonneg; positivity),
            ← ENNReal.ofReal_add (by have := fmMsgR_nonneg; positivity) (by have := pAccR_nonneg; positivity),
            ← ENNReal.ofReal_mul zrR_nonneg]
          congr 1; ring
      _ ≤ ENNReal.ofReal (Ujt rejCnt : ℝ) := ENNReal.ofReal_le_ofReal (levelOK_real hrej20)
      _ = (Ujt rejCnt : ENNReal) := ENNReal.ofReal_natCast _


theorem V_signIdealWithFuel_product (fuel : Nat) (hf : fuel ≤ M_FTS) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealWithFuel fuel sk msg) ∅ ≤
      zSign^(392638+1) * ENNReal.ofReal (padFactor (padHit 2 161) PadRow.Z 2) * (Ujt 0 : ENNReal) := by
  let G := ENNReal.ofReal (padFactor (padHit 2 161) PadRow.Z 2)
  let U := (Ujt 0 : ENNReal)
  have hU : 1 ≤ U := by
    change (1 : ENNReal) ≤ (Ujt 0 : ENNReal)
    have hcast : ((1 : Nat) : ENNReal) ≤ (Ujt 0 : ENNReal) := Nat.cast_le.mpr (one_le_Ujt 0)
    rw [Nat.cast_one] at hcast
    exact hcast
  have build := V_build_geometric zSign_le_zr one_le_zSign zrR_nonneg
    padFactor_top_bounds.1 padFactor_top_denom_pos (skSeedOf sk) false
  unfold signIdealWithFuel withSigningHeap
  refine (V_bind_le zSign _ _ ∅ (zSign * U) ?_).trans ?_
  · intro x hx
    have fr (q : Query) (forbid : ¬ TreeFrame 3 0 q) : x.2 q = none :=
      roRun_preserves_fresh (frames_buildL3 ..) forbid ∅ rfl x hx
    have high (q : Query) (ht : 3 ≤ queryTag q) : x.2 q = none := fr q fun h => by have := h.1; omega
    have own {l p : Nat} {q : Query} (hq : Owned l p q) : x.2 q = none := by
      rcases hq with hw | ⟨b,hb,_,hj⟩
      · exact high _ (by rw [queryTag_of_covL hw]; decide)
      · apply fr; intro h; rcases h.2 with e | e <;> rw [hj] at e
        · contradiction
        · have e' := congrArg Prod.fst (Option.some.inj e)
          change b = 3 at e'; omega
    rcases x with ⟨(_ | ⟨heap,_⟩),c⟩
    · rw [V_pure]; simpa only [one_mul] using mul_le_mul' one_le_zSign hU
    · rw [V_query, blocks_wirePrfMsg, pow_one]
      apply mul_le_mul' le_rfl
      apply expectedValue_le_of_support
      intro y hy
      have keep {q : Query} (hne : queryTag q ≠ TAG_PRF_MSG) (hc : c q = none) : y.2 q = none := by
        rcases mem_support_ro _ _ _ hy with ⟨_,e⟩ | ⟨_,e⟩
        · rwa [e]
        · rw [e, QueryCache.cacheQuery_of_ne _ _ (fun eq =>
            hne ((congrArg queryTag eq).trans (queryTag_wirePrfMsg _ _)))]
          exact hc
      have ow {l p q} (h : Owned l p q) : y.2 q = none := by
        refine keep ?_ (own h)
        rcases h with hw | ⟨_,_,_,hj⟩
        · rw [queryTag_of_covL hw]; decide
        · rw [tag_of_joinKey hj]; decide
      have msgFresh (r : RVal) : y.2 (wireHMsg r msg) = none := by
        have tag := queryTag_wireHMsg r msg
        have ne : TAG_H_MSG ≠ TAG_PRF_MSG := by decide
        exact keep (fun e => ne (tag.symm.trans e)) (high _ tag.ge)
      exact V_signTryLoopMemo_le _ _ _ _ fuel 0 0 [] [] y.2 (by omega) (by decide)
        ⟨fun _ _ _ => msgFresh _,
         fun _ _ _ h => ow h, fun _ _ _ h => ow h,
         ⟨[],le_rfl,fun _ _ _ _ _ _ h => ow h⟩,le_rfl⟩
  · have H : V zSign (buildL3HeapM (skSeedOf sk) false) ∅ ≤ zSign^392638 * G := build
    refine (mul_le_mul' H le_rfl).trans ?_
    rw [pow_succ zSign 392638]
    exact (show zSign^392638 * G * (zSign * U) = zSign^392638 * zSign * G * U by ac_rfl).le

theorem V_signIdeal_millionths (sk : SecretKey) (msg : Message) :
    V zSign (signIdeal sk msg) ∅ ≤ ENNReal.ofReal (65189516609/1000000 : ℝ) := by
  refine (V_signIdealWithFuel_product M_FTS le_rfl sk msg).trans ?_
  rw [← ENNReal.ofReal_natCast (Ujt 0)]
  refine (mul_le_mul' (mul_le_mul' PadRow.sign_prefix_price_le le_rfl) le_rfl).trans ?_
  have h0 : 0 ≤ PadRow.zL3r := zL3r_nonneg
  have hg : 0 ≤ padFactor (padHit 2 161) PadRow.Z 2 := zero_le_one.trans padFactor_top_bounds.1
  rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 hg)]
  exact ENNReal.ofReal_le_ofReal PadRow.sign_product_le

theorem V_signIdealWithFuel_le (fuel : Nat) (hf : fuel ≤ M_FTS) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealWithFuel fuel sk msg) ∅ ≤ (2 : ENNReal)^16 := by
  have hbase : PadRow.signBase = zSign := PadRow.signBase_eq_ofReal.trans zSign_eq_ofReal.symm
  have bound := PadRow.sign_prefix_factor_U0_le
  rw [hbase, ENNReal.ofReal_natCast (Ujt 0)] at bound
  exact (V_signIdealWithFuel_product fuel hf sk msg).trans bound

/-- **SIGN compression moment bound:** `E_RO[2^(16 · N_sign / BUDGET_SIGN)] ≤ 2^16` for every `sk, msg`. -/
theorem V_signIdeal_le (sk : SecretKey) (msg : Message) :
    V zSign (signIdeal sk msg) ∅ ≤ (2 : ENNReal) ^ 16 :=
  V_signIdealWithFuel_le M_FTS le_rfl sk msg

end ShrincsGolfCandidate.M167_2832.Budgets
