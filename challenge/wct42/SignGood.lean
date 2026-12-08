import ShrincsGolfCandidate.CounterRank.Search

namespace ShrincsGolfCandidate.CounterRank
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Wire ShrincsGolfCandidate.Wct5.Scheme

def nonce42 (h : Hash) (sk : SecretKey) (m : Message) : BitVec 128 :=
  (h (wirePrfMsg (skPrfOf sk) m)).extractLsb' 0 128
def seedRoot42 (h : Hash) (seed : BitVec 128) (pos : Nat) (coords : Fin 5 → Fin 512 × Fin WCT_M) : Node :=
  ansNode (h (wireForestRoot pos (evalWithAnswerFn h (signWctLoop seed pos coords WCT_K [] [])).1))

/-- Deterministic half of completeness. The two probabilistic premises only mention
the original public FTS/HT frames. The remaining premises concern the low-tag tree
values; no claim about the distribution of an adaptively chosen root is assumed. -/
theorem sign_early42 (h : Hash) (sk : SecretKey) (m : Message) (Reach : Nat → Nat → Node → Prop)
    (fts : ∃ c<ftsCap,(decodeHMsg (h (wireHMsg c (nonce42 h sk m) m))).isSome=true)
    (rootReach : ∀ (pos : BitVec 42) coords, Reach 0 pos.toNat (seedRoot42 h (skSeedOf sk) pos.toNat coords))
    (early : ∀ l pos root, l<D_LAYERS → Reach l pos root →
      ∃ c<htCap l,(decodeWots (h (frame42 l pos root c))).isSome=true)
    (step : ∀ l pos root, l+1<D_LAYERS → Reach l pos root → ∀ v,
      Reach (l+1) (pos/2^htHeight l) (next42 h (skSeedOf sk) l pos v)) :
    ∃ y x, evalWithAnswerFn h (signIdeal (sk,m))=some y ∧ pack y=some x := by
  obtain ⟨c,⟨pos,coords⟩,hfts,cb⟩ := first_in_cap42 h
    (fun i => wireHMsg i (nonce42 h sk m) m) decodeHMsg ftsCap M_FTS (cap_ranges 0).1 fts
  unfold signIdeal
  dsimp only
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_bind]
  unfold nonce42 at hfts
  rw [hfts]
  dsimp only
  rw [evalWithAnswerFn_bind]
  generalize hforest : evalWithAnswerFn h (signWctLoop (skSeedOf sk) pos.toNat coords WCT_K [] [])=fs
  rcases fs with ⟨roots,leaves⟩
  dsimp only
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_bind]
  let root := ansNode (h (wireForestRoot pos.toNat roots))
  have hr : Reach 0 pos.toNat root := by
    have hh := rootReach pos coords
    unfold seedRoot42 at hh
    rw [hforest] at hh
    exact hh
  obtain ⟨allNodes,cs,res,len,caps⟩ := ht_early42 h (skSeedOf sk) Reach early step
    D_LAYERS pos.toNat root leaves [] (Nat.le_refl _) (by simp) trivial (by simpa using fun _ => hr)
  rw [res]
  dsimp only
  let p : ParsedSig := {r:=nonce42 h sk m,nodes:=fun k => allNodes.getD k.val 0,
                         ctrFts:=BitVec.ofNat 28 c,ctrsHt:=fun l => cs.getD l.val 0}
  have fits := encoded_fits p (Nat.lt_of_le_of_lt (Nat.mod_le _ _) cb) (by
    intro l
    have hi : l.val<cs.length := len.symm ▸ l.isLt
    simpa only [p,Nat.zero_add] using caps_index42 caps hi)
  cases hp : pack (encodeSig p) with
  | none => rw [hp] at fits; contradiction
  | some x => exact ⟨encodeSig p,x,evalWithAnswerFn_pure _ _,hp⟩

end ShrincsGolfCandidate.CounterRank
