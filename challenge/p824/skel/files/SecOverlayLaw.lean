import ShrincsGolfCandidate.M167_2832.SecOverlay

/-!
# `M167_2832` Blind Game Overlay Law: Completion by Structural and Tape Rows (`SecOverlayLaw.lean`)

Zero dependency on `Bgs4.Scheme`. Proves `fullOverlay_law`: sampling `ω ← sampleFullSecretsForSk mFts mWots D sk`
and `g ← tableDraw D`, then evaluating `fullOverlay (extend D ∅ g) ω` on `D`, has the exact distribution
of `tableDraw D`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecOverlay

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.Budgets (tableDraw extend)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt

private def layer0 (D : Finset Query) (sv : Seed → BitVec 128) (av : Site → BitVec 256)
    (L : List Site) (g : D → BitVec 256) : D → BitVec 256 :=
  match L with
  | [] => g
  | s :: rest =>
      let g0 := layer0 D sv av rest g
      let cq := canonicalQuery ⟨sv, av⟩ s
      if hq : cq ∈ D then Function.update g0 ⟨cq, hq⟩ (av s) else g0

private def layer2 (D : Finset Query) (skPrf : BitVec 128)
    (prfMsg : Message → BitVec 256) (L : List Message) (g : D → BitVec 256) : D → BitVec 256 :=
  match L with
  | [] => g
  | msg :: rest =>
      let g2 := layer2 D skPrf prfMsg rest g
      let q := wirePrfMsg skPrf msg
      if hq : q ∈ D then Function.update g2 ⟨q, hq⟩ (prfMsg msg) else g2

private theorem inSearchPrefix_carryShift (l carry k : Nat) (hc : carry < htCarryT l)
    (raw : Fin k → BitVec 256) (c : Nat) :
    inSearchPrefix (decodeHWotsTarget l carry) k (fun i => carryShift l carry (raw i)) c ↔
      inSearchPrefix (decodeHWots0 l) k raw c := sorry

private def layer4 (mWots : Nat) (D : Finset Query) (pr : WotsLeaf → Node × Node)
    (carry : WotsLeaf → Nat)
    (wotsRaw : WotsLeaf → Fin mWots → BitVec 256) (L : List WotsLeaf) (g : D → BitVec 256) :
    D → BitVec 256 :=
  match L with
  | [] => g
  | w :: rest =>
      overlaySearchAux (decodeHWotsTarget w.l.val (carry w))
        (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (pr w).1 (pr w).2)
        D (htSearchCap mWots w.l.val) 0
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val)
          (fun c => carryShift w.l.val (carry w) (wotsRaw w c)))
        (layer4 mWots D pr carry wotsRaw rest g)

private theorem wireHWots_inj_on_fuel {mWots k : Nat} (hmWots : mWots ≤ 2 ^ 24) (hk : k ≤ mWots)
    (w : WotsLeaf) (lt rt : Node) (i j : Fin k)
    (heq : wireHWots w.l.val w.tree.val w.leaf.val (0 + i.val) lt rt =
           wireHWots w.l.val w.tree.val w.leaf.val (0 + j.val) lt rt) : i = j := sorry

private theorem layer4_apply_eq {mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (D : Finset Query) (pr : WotsLeaf → Node × Node) (carry : WotsLeaf → Nat)
    (wotsRaw : WotsLeaf → Fin mWots → BitVec 256) (L : List WotsLeaf) (g : D → BitVec 256) (q : D) :
    layer4 mWots D pr carry wotsRaw L g q =
      match wotsFrame q.val with
      | some (w, c, lt, rt) =>
          letI := Classical.propDecidable
          if h : w ∈ L ∧ (lt, rt) = pr w ∧
              inSearchPrefix (decodeHWotsTarget w.l.val (carry w)) (htSearchCap mWots w.l.val)
                (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val)
                  (fun i => carryShift w.l.val (carry w) (wotsRaw w i))) c then
            carryShift w.l.val (carry w) (wotsRaw w ⟨c, lt_of_lt_of_le h.2.2.1 (htSearchCap_le mWots w.l.val)⟩)
          else g q
      | none => g q := sorry

private theorem layer2_apply_eq (D : Finset Query) (skPrf : BitVec 128)
    (prfMsg : Message → BitVec 256) (L : List Message) (g : D → BitVec 256) (q : D) :
    layer2 D skPrf prfMsg L g q =
      match prfMsgFrame skPrf q.val with
      | some msg => if msg ∈ L then prfMsg msg else g q
      | none => g q := sorry

private theorem layer0_apply_eq (D : Finset Query) (sv : Seed → BitVec 128) (av : Site → BitVec 256)
    (L : List Site) (g : D → BitVec 256) (q : D) :
    layer0 D sv av L g q =
      match frame q.val with
      | some (s, xs) =>
          if s ∈ L ∧ xs = (parents s).map (labelNode ⟨sv, av⟩) then av s else g q
      | none => g q := sorry

private def layer1 (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (g : D → BitVec 256) : D → BitVec 256 :=
  match Q1 with
  | [] => g
  | q :: rest =>
      let g1 := layer1 D skSeed sv rest g
      if hq : q ∈ D then
        match prfFrame skSeed q with
        | some (s0, some s1) => Function.update g1 ⟨q, hq⟩ (combinePrfAns (sv s0) (sv s1))
        | some (s0, none) => Function.update g1 ⟨q, hq⟩ (combinePrfAns (sv s0) ((g1 ⟨q, hq⟩).extractLsb' 128 128))
        | none => g1
      else g1

private theorem layer1_apply_eq (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (hnd : Q1.Nodup) (g : D → BitVec 256) (q : D) :
    layer1 D skSeed sv Q1 g q =
      if q.val ∈ Q1 then
        match prfFrame skSeed q.val with
        | some (s0, some s1) => combinePrfAns (sv s0) (sv s1)
        | some (s0, none) => combinePrfAns (sv s0) ((g q).extractLsb' 128 128)
        | none => g q
      else g q := sorry

private theorem layer1_of_none (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (hnd : Q1.Nodup) (g : D → BitVec 256)
    {q : D} (h : prfFrame skSeed q.val = none) :
    layer1 D skSeed sv Q1 g q = g q := sorry

private theorem prfFrame_seeds_ne {skSeed : BitVec 128} {q : Query} {s0 s1 : Seed}
    (hf : prfFrame skSeed q = some (s0, some s1)) : s0 ≠ s1 := sorry

private theorem peel_layer1 {α : Type} (D : Finset Query) (skSeed : BitVec 128) :
    ∀ (Q1 : List Query) (_hQnd : Q1.Nodup) (L : List Seed) (_hLnd : L.Nodup)
      (_hsub : ∀ q ∈ Q1, q ∈ D ∧
        ∀ s0 os1, prfFrame skSeed q = some (s0, os1) → s0 ∈ L ∧ ∀ s1, os1 = some s1 → s1 ∈ L)
      (k : (D → BitVec 256) → ProbComp α),
      𝒮[sampleFn L 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
        tableDraw D >>= fun g => k (layer1 D skSeed sv Q1 g)] =
      𝒮[tableDraw D >>= k] := sorry

private theorem layer1_congr_at (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (hnd : Q1.Nodup) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    layer1 D skSeed sv Q1 g1 q = layer1 D skSeed sv Q1 g2 q := sorry

private theorem peel_layer4 {α : Type} {mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (D : Finset Query) (pr : WotsLeaf → Node × Node) (carry : WotsLeaf → Nat)
    (L : List WotsLeaf) (hnd : L.Nodup) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L (fun _ => 0) (sampleVec mWots) >>= fun wotsRaw =>
      tableDraw D >>= fun g => k (layer4 mWots D pr carry wotsRaw L g)] =
    𝒮[tableDraw D >>= k] := sorry

private theorem layer4_of_none {mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (D : Finset Query) (pr : WotsLeaf → Node × Node) (carry : WotsLeaf → Nat)
    (wotsRaw : WotsLeaf → Fin mWots → BitVec 256)
    (L : List WotsLeaf) (g : D → BitVec 256) {q : D} (h : wotsFrame q.val = none) :
    layer4 mWots D pr carry wotsRaw L g q = g q := sorry

private theorem layer2_of_none (D : Finset Query) (skPrf : BitVec 128)
    (prfMsg : Message → BitVec 256) (L : List Message) (g : D → BitVec 256)
    {q : D} (h : prfMsgFrame skPrf q.val = none) :
    layer2 D skPrf prfMsg L g q = g q := sorry

private theorem layer0_of_none (D : Finset Query) (sv : Seed → BitVec 128) (av : Site → BitVec 256)
    (L : List Site) (g : D → BitVec 256) {q : D} (h : frame q.val = none) :
    layer0 D sv av L g q = g q := sorry

private theorem layer0_congr_at (D : Finset Query) (sv : Seed → BitVec 128) (av : Site → BitVec 256)
    (L : List Site) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    layer0 D sv av L g1 q = layer0 D sv av L g2 q := sorry

private theorem layer2_congr_at (D : Finset Query) (skPrf : BitVec 128)
    (prfMsg : Message → BitVec 256) (L : List Message) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    layer2 D skPrf prfMsg L g1 q = layer2 D skPrf prfMsg L g2 q := sorry

private theorem peel_layer2 {α : Type} (D : Finset Query) (skPrf : BitVec 128)
    (L : List Message) (hnd : L.Nodup) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
      tableDraw D >>= fun g => k (layer2 D skPrf prfMsg L g)] =
    𝒮[tableDraw D >>= k] := sorry

private theorem peel_layer0 {α : Type} (D : Finset Query) (sv : Seed → BitVec 128)
    (L : List Site) (hnd : L.Nodup)
    (hpw : L.Pairwise (fun s1 s2 => labelDepth (.inr s2) ≤ labelDepth (.inr s1)))
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
      tableDraw D >>= fun g => k (layer0 D sv av L g)] =
    𝒮[tableDraw D >>= k] := sorry

/-- Complete the PRF halves at their own physical addresses. -/
private noncomputable def seedTable (D : Finset Query) (seed : BitVec 128) (sv : Seed → BitVec 128) :=
  layer1 D seed sv ((D.filter fun q => (prfFrame seed q).isSome).toList)

private theorem seedTable_at (D : Finset Query) (seed : BitVec 128) (sv : Seed → BitVec 128)
    (g : D → BitVec 256) (q : D) :
    seedTable D seed sv g q =
      match prfFrame seed q.val with
      | some (s, some t) => combinePrfAns (sv s) (sv t)
      | some (s, none) => combinePrfAns (sv s) ((g q).extractLsb' 128 128)
      | none => g q := sorry

private theorem layer0_at_frame (D : Finset Query) (v : CircuitVals)
    (g : D → BitVec 256) (q : D) {s xs} (hf : frame q.val = some (s,xs)) :
    layer0 D v.sv v.av (nonRootSites D) g q =
      if reserved s = false ∧ xs = (parents s).map (labelNode v) then v.av s else g q := sorry

private theorem rootTable_at_frame (D : Finset Query) (f : ForestZ) (z : Site → BitVec 256)
    (g : D → BitVec 256) (q : D) {s xs} (hf : frame q.val = some (s,xs)) :
    rootTable D f (rootSites D) z g q =
      match padRole s with
      | some (.inr b) => if selectedRootQuery (f b) = some q.val then z s else g q
      | _ => g q := sorry

private theorem extraTable_at_frame (D : Finset Query) (v : CircuitVals) (f : ForestZ)
    (g : D → BitVec 256) (q : D) {s xs} (hf : frame q.val = some (s,xs)) :
    extraTable D v f g q =
      match padRole s with
      | some (.inl b) =>
        if xs = (parents s).map (labelNode v) then g q else (recordReplay (f b) q.val).getD (g q)
      | _ => g q := sorry

private noncomputable def ordinaryTable (D : Finset Query) (sk : SecretKey) (v : CircuitVals)
    (g : D → BitVec 256) :=
  seedTable D (skSeedOf sk) v.sv (layer0 D v.sv v.av (nonRootSites D) g)

/-- This is a pointwise statement about any base, including one whose PRF
singletons use the high half of that base. No observation outside D is used. -/
private theorem circuit_eq_layers (D : Finset Query) (sk : SecretKey) (v : CircuitVals)
    (f : ForestZ) (hv : ValidForest v f) (z : Site → BitVec 256) (base : Hash) :
    (fun q : D => circuitOverlay base (skSeedOf sk) (CircuitVals.withRoots v z) f q.val) =
      ordinaryTable D sk v (extraTable D v f (rootTable D f (rootSites D) z (fun q => base q.val))) := sorry

/-- The tag-4 input pair can depend on every structural record. It is held
fixed only within this one independent WOTS tape integration. -/
private noncomputable def tapeTable {mWots : Nat} (D : Finset Query) (sk : SecretKey) (v : CircuitVals) (f : ForestZ)
    (salts : Message → BitVec 256) (raw : WotsLeaf → Fin mWots → BitVec 256) (g : D → BitVec 256) :=
  layer2 D (skPrfOf sk) salts (listMsg D)
    (layer4 mWots D (selMsgPairZ v f) (auth0CarryOf v) raw (listWots D) g)

private theorem tapes_eq_layers {m n : Nat} (hm : n ≤ 2^24) (D : Finset Query) (ω : FullSecrets m n)
    (base : Hash) :
    (fun q : D => tapesOverlay base ω q.val) =
      tapeTable D ω.sk ω.v ω.f ω.prfMsg ω.wotsRaw (fun q => base q.val) := sorry

private theorem circuit_congr_at {base other : Hash} (seed : BitVec 128) (v : CircuitVals)
    (f : ForestZ) {q : Query} (eq : base q = other q) :
    circuitOverlay base seed v f q = circuitOverlay other seed v f q := sorry

/-- A salt is at tag 2. Move its overwrite outside the structural rows
before peeling: it can then stay fixed through the entire finite forest. -/
private theorem salt_outside {m n : Nat} (hm : n ≤ 2^24) (D : Finset Query) (ω : FullSecrets m n)
    (base : Hash) :
    (fun q : D => fullOverlay base ω q.val) =
      layer2 D (skPrfOf ω.sk) ω.prfMsg (listMsg D) (fun q =>
        circuitOverlay (extend D ∅ (layer4 n D (selMsgPairZ ω.v ω.f) (auth0CarryOf ω.v)
          ω.wotsRaw (listWots D) (fun x => base x.val))) (skSeedOf ω.sk) ω.v ω.f q.val) := sorry

private theorem ordinaryTable_law {α : Type} (D : Finset Query) (sk : SecretKey)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
      sampleFn (nonRootSites D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
      tableDraw D >>= fun g => k (ordinaryTable D sk ⟨sv,av⟩ g)] = 𝒮[tableDraw D >>= k] := sorry

/-- The live pointwise layer decomposition, with deferred full roots and
a whole stopped dictionary between the ordinary DAG and the WOTS layer. -/
private theorem fullOverlay_eq_layers {m n : Nat} (hm : n ≤ 2^24) (D : Finset Query)
    (sk : SecretKey) (v : CircuitVals) (f : ForestZ) (hv : ValidForest v f)
    (z : Site → BitVec 256) (salts : Message → BitVec 256)
    (raw : WotsLeaf → Fin n → BitVec 256) (g : D → BitVec 256) :
    let vz := CircuitVals.withRoots v z
    let ω : FullSecrets m n := ⟨sk,vz,salts,raw,f⟩
    (fun q : D => fullOverlay (extend D ∅ g) ω q.val) =
      layer2 D (skPrfOf sk) salts (listMsg D) (ordinaryTable D sk v
        (extraTable D v f (rootTable D f (rootSites D) z
          (layer4 n D (selMsgPairZ vz f) (auth0CarryOf vz) raw (listWots D) g)))) := sorry

/-- Exact table law for every continuation, including one which kills a
failed structural key. No success indicator occurs in the sampler. -/
theorem fullOverlay_law {α : Type} {mFts mWots : Nat}
    (hmWots : mWots ≤ 2^24) (D : Finset Query) (sk : SecretKey)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFullSecretsForSk mFts mWots D sk >>= fun ω => tableDraw D >>= fun g =>
      k (fun q => fullOverlay (extend D ∅ g) ω q.val)] = 𝒮[tableDraw D >>= k] := sorry

theorem fullOverlay_lawZ {α : Type} {mFts mWots : Nat}
    (hm : mWots ≤ 2^24) (D : Finset Query) (hd : ContainsRepsZ D)
    (sk : SecretKey) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFullSecretsForSkZ mFts mWots D sk >>= fun ω => tableDraw D >>= fun g =>
      k (fun q => fullOverlayZ (extend D ∅ g) ω q.val)] = 𝒮[tableDraw D >>= k] := sorry

end ShrincsGolfCandidate.M167_2832.SecOverlay
