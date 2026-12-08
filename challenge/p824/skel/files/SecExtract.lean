import ShrincsGolfCandidate.M167_2832.SecExtractBgs

/-!
# `M167_2832` Backward Verifier Extraction — Part 2: Hypertree, `localize_forgery`, and `no_forgery_when_good` (`SecExtract.lean`)

Zero dependency on `Bgs4.Scheme`. Exports:
- `htChainM_backward`, `htVerifyChainsM_backward`, `htVerifyClimbM_backward`,
  `verifyHtLayerM_core_backward`, `verifyHtLayerM_lt3_backward`, `verifyHtLayerM_3_backward`
- `localize_forgery`
- `queriedOn`, `evalWithAnswerFn_congr_queriedOn`, `not_matchesSite_xor`,
  `decodeHWotsTarget_allOnes`, `trial_index_unique`, `no_forgery_when_good`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecExtract

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccComplete (KnownList bgsCoveredList)
open ShrincsGolfCandidate.M167_2832.SecCircuit
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

variable {f : PadRecords}

/-! ### 1. Hypertree Backward Extraction -/

theorem htChainM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRunZ h v sd sw f)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (ci : Fin (htL l.val)) :
    ∀ steps start (hst : start + steps ≤ htW l.val - 1) (nd : Node),
      evalWithAnswerFn h (htChainM l.val tr.val lf.val ci.val start steps nd) =
        labelNode v (htChainLabel l tr lf ci (start + steps) hst) →
      Disclosed sd sw (htChainLabel l tr lf ci (start + steps) hst) →
      nd = labelNode v (htChainLabel l tr lf ci start (by omega)) ∧
      Disclosed sd sw (htChainLabel l tr lf ci start (by omega)) := sorry

theorem htVerifyChainsM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRunZ h v sd sw f)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (wdigs : WotsDigits) (hval : wotsValid l.val wdigs) (p : ParsedSig) (chainOff : Nat) :
    let s1i := step1Idx l.val wdigs
    ∀ rem c off acc,
      c + rem = htL l.val →
      off = chainOff + (if c ≤ s1i then c else c - 1) →
      evalWithAnswerFn h (htVerifyChainsM l.val tr.val lf.val s1i chainOff wdigs p rem c off acc) =
        (List.finRange (htL l.val)).map (fun ci => labelNode v (htChainLabel l tr lf ci (htW l.val - 1) le_rfl)) →
      (∀ ci : Fin (htL l.val), Disclosed sd sw (htChainLabel l tr lf ci (htW l.val - 1) le_rfl)) →
      ∀ ci : Fin (htL l.val), c ≤ ci.val →
        let mid := if ci.val = s1i then p.step1 ⟨1 + l.val, by have := l.isLt; unfold D_LAYERS N_STEP1 at *; omega⟩
          else if h : chainOff + (if ci.val < s1i then ci.val else ci.val - 1) < N_CHAINS then
            p.chains ⟨chainOff + (if ci.val < s1i then ci.val else ci.val - 1), h⟩ else 0
        mid = labelNode v (htChainLabel l tr lf ci ((htW l.val - 1) - wotsNat wdigs ci.val) (Nat.sub_le _ _)) ∧
        Disclosed sd sw (htChainLabel l tr lf ci ((htW l.val - 1) - wotsNat wdigs ci.val) (Nat.sub_le _ _)) := sorry

/-- A backward step concerns the site on the live path. Its sibling may
be the adjustable interval even though the path itself cannot enter it. -/
def ClimbBinding (h : Hash) (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (value : Label → Node) (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) : Prop :=
  ∀ (k : Nat) (hk : k + 1 < htHeight l.val) (hi : lf.val / 2 ^ (k+1) < 2 ^ (htHeight l.val - 1 - k))
    (left right : Node),
    let s := Site.htH l tr ⟨k, by omega⟩ ⟨lf.val / 2 ^ (k+1), hi⟩
    merkleNodeOf (h (wireH l.val tr.val (lf.val / 2 ^ (k+1)) k left right)) = value (.inr s) →
    [left, right] = (parents s).map value ∧ ∀ u ∈ parents s, Disclosed sd sw u

/-- Only one ordered list can bind at a physical site, even when the
dictionary can serve other queries at the very same frame. -/
def OpeningBindingZ (h : Hash) (v : CircuitVals) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (f : PadRecords) : Prop :=
  ∀ q s xs, frame q = some (s,xs) → matchesOpeningSiteZ v f s (h q) →
    xs = (parents s).map (openingLabel v f) ∧ ∀ u ∈ parents s, Disclosed sd sw u

abbrev OpeningBinding := OpeningBindingZ

private theorem ordinary_parent_values (v : CircuitVals) (f : PadRecords)
    (s : Site) (hs : OrdinaryBindSite s) :
    (parents s).map (openingLabel v f) = (parents s).map (labelNode v) := sorry

private theorem ordinary_match (v : CircuitVals) (f : PadRecords) (s : Site) (hs : OrdinaryBindSite s)
    (raw : BitVec 256) : matchesOpeningSiteZ v f s raw ↔ matchesSite v s raw := sorry

/-- A signed path cannot enter [992,1024) or [448,512). At D only the
consumer is tweaked: it would be wrong to bind a hash producing D xor t. -/
theorem live_ne_pad (l : Fin D_LAYERS) {lf k : Nat} (live : lf < htN l.val)
    (en : padEnabled l.val = true) : ¬ (k = padBase l.val ∧ lf / 2^k = padIndex l.val k) := sorry

private theorem liveClimbBinding {h : Hash} {v : CircuitVals} {sd sw} {f : PadRecords}
    (hv : ValidForest v f) (binding : OpeningBindingZ h v sd sw f)
    (l : Fin D_LAYERS) (tr : Fin (2^htTreeBits l.val)) (lf : Fin (2^htHeight l.val))
    (reachable : ∃ p : HTPos, htTree l.val (htPosToNat p) = tr.val)
    (live : lf.val < htN l.val) : ClimbBinding h sd sw (openingLabel v f) l tr lf := sorry

theorem htVerifyClimbM_backward {h : Hash} (value : Label → Node)
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (authList : List Node)
    (lf : Fin (2 ^ htHeight l.val)) (bindRow : ClimbBinding h sd sw value l tr lf) :
    ∀ rem k (hkr : k + rem < htHeight l.val) (cur : Node) (lastRaw : BitVec 256),
      (evalWithAnswerFn h (htVerifyClimbM l.val tr.val authList rem k (lf.val / 2 ^ k) cur lastRaw)).1 =
        value (.inr (htTreeLabel l tr (k + rem) (lf.val / 2 ^ (k + rem)) (Nat.le_of_lt hkr) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hkr)]; exact lf.isLt))) →
      Disclosed sd sw (.inr (htTreeLabel l tr (k + rem) (lf.val / 2 ^ (k + rem)) (Nat.le_of_lt hkr) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hkr)]; exact lf.isLt))) →
      cur = value (.inr (htTreeLabel l tr k (lf.val / 2 ^ k) (by omega) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt))) ∧
      Disclosed sd sw (.inr (htTreeLabel l tr k (lf.val / 2 ^ k) (by omega) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt))) ∧
      ∀ j (hj : j < rem),
        authList.getD (k + j) 0 = value (.inr (htTreeLabel l tr (k + j)
          (siblingIdx (lf.val / 2 ^ (k + j))) (by omega) (by
            have hlt : lf.val / 2 ^ (k + j) < 2 ^ (htHeight l.val - (k + j)) := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt
            exact siblingIdx_lt_pow (by omega) hlt))) := sorry

/-- Extract the actual computed half and the restored opposite half from the
ordered final query. No ninth climb or pre-restored authentication field is assumed. -/
private theorem htVerifyClimbM_l3_top {h : Hash} {v : CircuitVals} {sd sw} {f : PadRecords}
    (hv : ValidForest v f) (bindTop : OpeningBindingZ h v sd sw f) (authList : List Node)
    (lf3 : Fin (2 ^ htHeight 3)) (live : lf3.val < 416) (leafM y : Node)
    (hpk : let x := (evalWithAnswerFn h (htVerifyClimbM 3 0 authList 8 0 lf3.val leafM 0)).1
           let pair := if (lf3.val / 256) % 2 = 0 then (x,y) else (y,x)
           pkRootOf (h (wireH 3 0 0 8 pair.1 pair.2)) = pkRootOf (v.av topRootSite)) :
    let value := openingLabel v f
    leafM = labelNode v (.inr (.htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩ lf3)) ∧
    Disclosed sd sw (.inr (.htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩ lf3)) ∧
    authList.getD 0 0 = labelNode v (.inr (.htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩
      ⟨siblingIdx lf3.val, siblingIdx_lt_pow (by decide) lf3.isLt⟩)) ∧
    (∀ j : Fin 7, authList.getD (j.val + 1) 0 = value (.inr (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩
      (j.val + 1) (siblingIdx (lf3.val / 2 ^ (j.val + 1))) (by have := j.isLt; simp [htHeight]; omega)
      (htMidSib_lt (l := 3) (by decide) lf3.isLt (by exact j.isLt))))) ∧
    y = oppositeTop v f lf3.val := sorry

private theorem splitStep1Chain_of_extract {ly : Nat} {wdigs : WotsDigits}
    (p : ParsedSig) (hly5 : 1 + ly < N_STEP1) (hoff : htChainOff ly + (htL ly - 1) ≤ N_CHAINS)
    (chs : List Node) (hlen : chs.length = htL ly)
    (heq : ∀ ci : Fin (htL ly),
      (if ci.val = step1Idx ly wdigs then p.step1 ⟨1 + ly, hly5⟩
       else if h : htChainOff ly + (if ci.val < step1Idx ly wdigs then ci.val else ci.val - 1) < N_CHAINS then
         p.chains ⟨htChainOff ly + (if ci.val < step1Idx ly wdigs then ci.val else ci.val - 1), h⟩ else 0) =
      chs.getD ci.val 0) :
    p.step1 ⟨1 + ly, hly5⟩ = (splitStep1Chain ly wdigs chs).1 ∧
    sliceChains p (htChainOff ly) (htL ly - 1) = (splitStep1Chain ly wdigs chs).2 := sorry

/-- Extract one verified HT layer `l : Fin D_LAYERS` from its leaf node and auth path. -/
theorem verifyHtLayerM_core_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRunZ h v sd sw f) (gd : GoodDigest) (p : ParsedSig)
    (hpEnc : NormalizedEncodable p) (l : Fin D_LAYERS) (curLeft curRight : Node)
    {wdigs : WotsDigits} {tDec : Nat} {auth0 : Node}
    (hdecW : decodeHWotsCarry l.val (h (wireHWots l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val) (p.rHt l) curLeft curRight)) = some (wdigs, tDec))
    (hrec0 : auth0Reconstruct l.val (p.auth0Rem l) tDec = some auth0)
    (hleafEq : merkleNodeOf (h (wireWotsLeaf l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val)
        (evalWithAnswerFn h (htVerifyChainsM l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val)
          (step1Idx l.val wdigs) (htChainOff l.val) wdigs p (htL l.val) 0 (htChainOff l.val) [])))) =
      labelNode v (.inr (.htLeaf l (wotsLeafOfPos l (htPosToFin gd.htPos)).tree (wotsLeafOfPos l (htPosToFin gd.htPos)).leaf)))
    (hauth0Eq : auth0 = labelNode v (.inr (auth0Site (wotsLeafOfPos l (htPosToFin gd.htPos))))) :
    let pos := htPosToFin gd.htPos
    let wl := wotsLeafOfPos l pos
    ∃ ctr0,
      sw wl = some (ctr0, wdigs) ∧
      p.rHt l = ctr0 ∧
      (curLeft, curRight) = selMsgPairZ v f wl ∧
      p.auth0Rem l = (auth0Strip l.val (labelNode v (.inr (auth0Site wl)))).1 ∧
      p.step1 ⟨1 + l.val, by have := l.isLt; unfold D_LAYERS N_STEP1 at *; omega⟩ = canonicalHtStep1 v pos l wdigs ∧
      sliceChains p (htChainOff l.val) (htL l.val - 1) = canonicalHtRestChains v pos l wdigs := sorry


/-- The projection applied to a Merkle slot of a *decoded* opening. Use
absolute Wide indices here: path elements at the same local height in a
different layer need not be shortened. -/
def storedAt (j : Nat) (x : Node) : Node :=
  if 15 * (N_CHAIN_LIKE + j) ∈ wideHoles then clearLow8 x else x

def storedSlice (off : Nat) (xs : List Node) := xs.mapIdx fun j x => storedAt (off+j) x

private theorem storedSlice_append (off : Nat) (xs ys : List Node) :
    storedSlice off (xs++ys) = storedSlice off xs ++ storedSlice (off+xs.length) ys := sorry

private theorem stored_lower_inner (l : Fin D_LAYERS) (hl : l.val < 3) {j : Nat}
    (hj : j < htHeight l.val-2) (x : Node) : storedAt (htMerkleOff l.val+j) x = x := sorry

private theorem short_lower_top (l : Fin D_LAYERS) (hl : l.val < 3) :
    (15*(N_CHAIN_LIKE+(htMerkleOff l.val+(htHeight l.val-2))) ∈ wideHoles) ↔ padEnabled l.val = true := sorry

private theorem cleared_of_low_zero {z : Node} (hz : z.toNat%256 = 0) : clearLow8 z = z := sorry

private theorem stored_after_restore {j : Fin N_MERKLE_UNCARRY} {p : ParsedSig} (hp : NormalizedEncodable p)
    {x s : Node} {en : Bool} (he : shortMerkle j ↔ en = true)
    (h : (if en then restoreLower (p.merkle j) x else p.merkle j) = s) :
    p.merkle j = storedAt j.val s := sorry

/-- Extract a lower HT layer (`l.val < 3`) given its expected output pair `(nextLeft, nextRight)`. -/
theorem verifyHtLayerM_lt3_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRunZ h v sd sw f) (hv : ValidForest v f)
    (binding : OpeningBindingZ h v sd sw f) (gd : GoodDigest) (p : ParsedSig)
    (hpEnc : NormalizedEncodable p) (topCarry : Nat) (l : Fin D_LAYERS) (hl3 : l.val < 3)
    (curLeft curRight : Node) {lastRaw : BitVec 256}
    (hver : evalWithAnswerFn h (verifyHtLayerM gd p topCarry l.val l.isLt curLeft curRight) =
      some (selMsgPairZ v f (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ (htPosToFin gd.htPos)), lastRaw))
    (hd0 : Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ (htPosToFin gd.htPos)) ⟨0, by decide⟩)))
    (hd1 : Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ (htPosToFin gd.htPos)) ⟨1, by decide⟩))) :
    let pos := htPosToFin gd.htPos
    let wl := wotsLeafOfPos l pos
    ∃ ctr0 wdigs,
      sw wl = some (ctr0, wdigs) ∧
      p.rHt l = ctr0 ∧
      (curLeft, curRight) = selMsgPairZ v f wl ∧
      p.auth0Rem l = (auth0Strip l.val (labelNode v (.inr (auth0Site wl)))).1 ∧
      p.step1 ⟨1 + l.val, by have := l.isLt; unfold D_LAYERS N_STEP1 at *; omega⟩ = canonicalHtStep1 v pos l wdigs ∧
      sliceChains p (htChainOff l.val) (htL l.val - 1) = canonicalHtRestChains v pos l wdigs ∧
      sliceMerkle p (htMerkleOff l.val) (htMidAuthLen l.val) = storedSlice (htMerkleOff l.val) (canonicalHtMidAuth v f pos l) := sorry

/-- Extract the top HT layer (`l = 3`) from `pkRootOf finalRaw = pkRootOf (v.av topRootSite)`. -/
theorem verifyHtLayerM_3_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRunZ h v sd sw f) (hv : ValidForest v f)
    (bindTop : OpeningBindingZ h v sd sw f) (gd : GoodDigest) (p : ParsedSig)
    (hpEnc : NormalizedEncodable p) (topCarry : Nat) (hc : topCarry < HMSG_T_MSG) (curLeft curRight : Node)
    {pair3 : Node × Node} {finalRaw : BitVec 256}
    (hver : evalWithAnswerFn h (verifyHtLayerM gd p topCarry 3 (by decide) curLeft curRight) = some (pair3, finalRaw))
    (hpk : pkRootOf finalRaw = pkRootOf (v.av topRootSite)) :
    let pos := htPosToFin gd.htPos
    let l3 : Fin D_LAYERS := ⟨3, by decide⟩
    let wl := wotsLeafOfPos l3 pos
    ∃ ctr0 wdigs,
      sw wl = some (ctr0, wdigs) ∧
      p.rHt l3 = ctr0 ∧
      (curLeft, curRight) = selMsgPairZ v f wl ∧
      p.auth0Rem l3 = (auth0Strip 3 (labelNode v (.inr (auth0Site wl)))).1 ∧
      p.step1 ⟨4, by decide⟩ = canonicalHtStep1 v pos l3 wdigs ∧
      sliceChains p (htChainOff 3) (htL 3 - 1) = canonicalHtRestChains v pos l3 wdigs ∧
      sliceMerkle p (htMerkleOff 3) 7 = canonicalHtMidAuth v f pos l3 ∧
      p.authTopRem = canonicalAuthTopRem v f gd / 161 ∧
      topCarry = l3CarryWith v (topSpine f) gd.lf3.val := sorry

/-! ### 2. Fast `ParsedSig` Extensionality & `localize_forgery` -/

private theorem sliceChains_join (p : ParsedSig) (o a b : Nat) :
    sliceChains p o a ++ sliceChains p (o + a) b = sliceChains p o (a + b) := sorry

private theorem sliceMerkle_join (p : ParsedSig) (o a b : Nat) :
    sliceMerkle p o a ++ sliceMerkle p (o + a) b = sliceMerkle p o (a + b) := sorry

private theorem auth_length (v : CircuitVals) (f : PadRecords) (p l) :
    (canonicalHtMidAuth v f p l).length = htMidAuthLen l.val := sorry

private theorem merkle_length (v : CircuitVals) (gd : GoodDigest) :
    (canonicalBgsMerkle v gd).length = 4 := sorry

private theorem storedSlice_id (off : Nat) (xs : List Node)
    (keep : ∀ i < xs.length, 15*(N_CHAIN_LIKE+(off+i)) ∉ wideHoles) :
    storedSlice off xs = xs := sorry

private theorem stored_bgs (v : CircuitVals) (gd : GoodDigest) :
    storedSlice 0 (canonicalBgsMerkle v gd) = canonicalBgsMerkle v gd := sorry

private theorem stored_top (v : CircuitVals) (f : PadRecords) (pos : Fin (2^H_TOTAL)) :
    storedSlice (htMerkleOff 3) (canonicalHtMidAuth v f pos 3) = canonicalHtMidAuth v f pos 3 := sorry

private theorem storedSlice_getD (off : Nat) (xs : List Node) (j : Nat) (hj : j < xs.length) :
    (storedSlice off xs).getD j 0 = storedAt (off+j) (xs.getD j 0) := sorry

section ParsedSigCanon

attribute [local irreducible] htPosToFin auth0Strip labelNode wotsLeafOfPos auth0Site
  canonicalBgsStep1 canonicalBgsRoundEdges canonicalBgsEdges canonicalBgsMerkle
  canonicalHtStep1 canonicalHtRestChains canonicalHtMidAuth canonicalAuthTopRem

private theorem parsedSig_eq_canonical {v : CircuitVals} {gd : GoodDigest}
    {cws : Fin D_LAYERS → WotsDigits} {r : RVal} {ctrs : Fin D_LAYERS → Nat} {p : ParsedSig} {f : PadRecords}
    (hr : p.r = r)
    (hrHt : ∀ l : Fin D_LAYERS, p.rHt l = ctrs l)
    (hTop : p.authTopRem = canonicalAuthTopRem v f gd / 161)
    (hA0 : ∀ l : Fin D_LAYERS, p.auth0Rem l = (auth0Strip l.val (labelNode v (.inr (auth0Site (wotsLeafOfPos l (htPosToFin gd.htPos)))))).1)
    (hS0 : p.step1 ⟨0, by decide⟩ = canonicalBgsStep1 v gd)
    (hSHt : ∀ l : Fin D_LAYERS, p.step1 ⟨1 + l.val, by have := l.isLt; unfold D_LAYERS N_STEP1 at *; omega⟩ =
      canonicalHtStep1 v (htPosToFin gd.htPos) l (cws l))
    (hBgsCh : ∀ ri : Fin BGS_ROUNDS, sliceChains p (bgsRoundEdgeOff ri.val) (bgsRoundL ri.val) = canonicalBgsRoundEdges v gd ri)
    (hHtCh : ∀ l : Fin D_LAYERS, sliceChains p (htChainOff l.val) (htL l.val - 1) =
      canonicalHtRestChains v (htPosToFin gd.htPos) l (cws l))
    (hBgsMk : ∀ j : Fin 4, p.merkle ⟨j.val, by have := j.isLt; unfold N_MERKLE_UNCARRY; omega⟩ =
      (canonicalBgsMerkle v gd).getD j.val 0)
    (hHtMk : ∀ l : Fin D_LAYERS, sliceMerkle p (htMerkleOff l.val) (htMidAuthLen l.val) =
      storedSlice (htMerkleOff l.val) (canonicalHtMidAuth v f (htPosToFin gd.htPos) l)) :
    p = normalizeOpening (canonicalParsedSigZ v f gd cws r ctrs) := sorry

end ParsedSigCanon

attribute [local irreducible] bgsVerifyFtsM verifyHtLayerM encodeCompactSig canonicalParsedSigZ
  auth0Strip labelNode auth0Site
  canonicalBgsStep1 canonicalBgsRoundEdges canonicalBgsEdges canonicalBgsMerkle
  canonicalHtStep1 canonicalHtRestChains canonicalHtMidAuth

/-- **Forgery localization**: on any `GoodVerificationRun`, every accepting signature decodes to a
    canonical signature for a BGS-covered digest whose four HT WOTS leaves were all signed. -/
theorem localize_forgeryZ {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {f : PadRecords} (hrun : GoodVerificationRunZ h v sd sw f) (hv : ValidForest v f)
    (bindTop : OpeningBindingZ h v sd sw f)
    (hcons : SignedConsistent sd sw)
    {msg : Message} {sig : CompactSig}
    (hver : evalWithAnswerFn h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) = true) :
    ∃ (p : ParsedSig) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      decodeCompactSig sig = some p ∧
      decodeHMsgTarget (l3CarryWith v (topSpine f)) (h (wireHMsg p.r msg)) = some gd ∧
      bgsCoveredList (histAt sd gd.posNat) gd.bgs ∧
      (∀ l : Fin D_LAYERS, sw (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l, cws l)) ∧
      p = normalizeOpening (canonicalParsedSigZ v f gd cws p.r ctrs) ∧
      sig = encodeCompactSig (canonicalParsedSigZ v f gd cws p.r ctrs) := sorry

/-! ### 3. `queriedOn`, `not_matchesSite_xor`, `decodeHWotsTarget_allOnes`, `no_forgery_when_good` -/

/-- The list of oracle queries `p` makes when run against `h`. -/
def queriedOn {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (h q)) p

theorem evalWithAnswerFn_congr_queriedOn {α : Type} {h1 h2 : Hash} (p : OracleComp HashSpec α)
    (hag : ∀ q ∈ queriedOn h1 p, h1 q = h2 q) :
    evalWithAnswerFn h1 p = evalWithAnswerFn h2 p := sorry

private theorem toNat_mod_two_siteRed (s : Site) (x : BitVec 256) :
    (siteRed s x).toNat % 2 = x.toNat % 2 := sorry

private theorem toNat_xor_one_mod_two (x : BitVec 256) : (x ^^^ 1#256).toNat % 2 ≠ x.toNat % 2 := sorry

theorem not_matchesSite_xor (v : CircuitVals) (s : Site) : ¬ matchesSite v s (v.av s ^^^ 1#256) := sorry

theorem decodeHWotsTarget_allOnes (l c : Nat) :
    decodeHWotsTarget l c (BitVec.allOnes 256) = none := sorry

theorem trial_index_unique {h : Hash} {v : CircuitVals} {r0 : RVal} {msg : Message} {i j : Nat}
    {gi gj : GoodDigest} {f : PadRecords}
    (hri : ∀ k < i, TrialRejected h v f r0 msg k)
    (hdi : decodeHMsgTarget (l3CarryWith v (topSpine f)) (h (wireHMsg (rAt r0 i) msg)) = some gi)
    (hai : ∀ l : Fin D_LAYERS, (honestWotsSearch h v f (wotsLeafOfPos l (htPosToFin gi.htPos))).isSome)
    (hrj : ∀ k < j, TrialRejected h v f r0 msg k)
    (hdj : decodeHMsgTarget (l3CarryWith v (topSpine f)) (h (wireHMsg (rAt r0 j) msg)) = some gj)
    (haj : ∀ l : Fin D_LAYERS, (honestWotsSearch h v f (wotsLeafOfPos l (htPosToFin gj.htPos))).isSome) :
    i = j := sorry

/-- **No forgery on good runs (`M167_2832`)**. -/
theorem no_forgery_when_goodZ {h_real : Hash} {sk : SecretKey} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {log : SigningLog M167Sizes} {msg : Message} {sig : CompactSig} {f : PadRecords}
    (ag : AgreesOnSearchZ h_real (skSeedOf sk) v f) (hv : ValidForest v f) (hg : SecHonest.PadGood f)
    (hcons : SignedConsistent sd sw)
    (hswReal : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) → honestWotsSearch h_real v f w = some (ctr0, cw0))
    (hver : evalWithAnswerFn h_real (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) = true)
    (Q_ver : Query → Prop)
    (hQver : ∀ q ∈ queriedOn h_real (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig), Q_ver q)
    (hCirc : ∀ q s xs, Q_ver q → frame q = some (s, xs) →
      matchesOpeningSiteZ v f s (h_real q) →
      xs = (parents s).map (openingLabel v f) ∧ ∀ u ∈ parents s, Disclosed sd sw u)
    (hWots : ∀ q w c lt rt ctr0 cw0, Q_ver q → wotsFrame q = some (w, c, lt, rt) →
      sw w = some (ctr0, cw0) → decodeHWotsTarget w.l.val (auth0CarryOf v w) (h_real q) = some cw0 →
      c = ctr0 % 2 ^ 24 ∧ (lt, rt) = selMsgPairZ v f w)
    (hMsg : ∀ q r m gd, Q_ver q → hMsgFrame q = some (r, m) →
      decodeHMsgTarget (l3CarryWith v (topSpine f)) (h_real q) = some gd → bgsCoveredList (histAt sd gd.posNat) gd.bgs →
      ∃ sig', log.Contains m sig' ∧ evalWithAnswerFn h_real (signIdealPlain sk m) = some sig' ∧
        ∃ (i : Nat) (gd' : GoodDigest),
          (∀ k < i, TrialRejected h_real v f (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) m k) ∧
          decodeHMsgTarget (l3CarryWith v (topSpine f)) (h_real (wireHMsg (rAt (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) i) m)) = some gd' ∧
          (∀ l : Fin D_LAYERS,
            (honestWotsSearch h_real v f (wotsLeafOfPos l (htPosToFin gd'.htPos))).isSome) ∧
          r = rAt (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) i) :
    log.Contains msg sig := sorry

end ShrincsGolfCandidate.M167_2832.SecExtract
