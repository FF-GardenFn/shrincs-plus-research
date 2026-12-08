import ShrincsGolfCandidate.F5_2871.SecCarryWidth

/-!
# F5_2871 Blind-Game Hypertree Signing Sites (`layerOpens`, `openLayer`, `openLayer_fixed_for`)
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec SecCodec BgsCode Digits Extraction
open SecBlindGame (Address Frame address guardAt ownerAt edgeAt topAt chainAt xmssAt)

set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

abbrev receiptValid (l : Fin 4) (ans : BitVec 256) : Bool :=
  wotsValidC l (merkleWords ans).1 (merkleWords ans).2

def receiptDigit (l : Fin 4) (ans : BitVec 256) (c : Fin (htL l)) : Nat :=
  if receiptValid l ans then extractDigitC l (merkleWords ans).1 (merkleWords ans).2 c else htW l

theorem receiptDigit_eq {l : Fin 4} {ans : BitVec 256} (ok : receiptValid l ans = true) (c : Fin (htL l)) :
    receiptDigit l ans c = extractDigitC l (merkleWords ans).1 (merkleWords ans).2 c :=
  if_pos ok

theorem receiptDigit_le (l : Fin 4) (ans : BitVec 256) (c : Fin (htL l)) : receiptDigit l ans c ≤ htW l := by
  by_cases ok : receiptValid l ans = true
  · rw [receiptDigit_eq ok]; exact (extractDigitC_lt l _ _ ok c).le
  · simp [receiptDigit, ok]

theorem receiptValid_of_below {l : Fin 4} {ans : BitVec 256} {c : Fin (htL l)}
    (below : receiptDigit l ans c < htW l) : receiptValid l ans = true := by
  by_contra fail
  simp [receiptDigit, fail] at below

theorem receiptZeroInvalid (l : Fin 4) : receiptValid l 0 = false := by
  fin_cases l <;> decide +kernel

theorem receiptDigit_zero (l : Fin 4) (c : Fin (htL l)) : receiptDigit l 0 c = htW l :=
  if_neg (by rw [receiptZeroInvalid]; decide)

/-- The Merkle node (`NodeM`) planted at a site. -/
def nodeAtM (g : BlindCore.Table Address) (a : Address) : NodeM :=
  loNodeM (g a)

def xmssRootSite (d : HMsgDecoded) (l : Fin 4) : Address :=
  xmssAt l.val (htH l) 0 (htTreeAddr d.pos.val l)

def xmssAuthSite (d : HMsgDecoded) (l : Fin 4) (k : Fin (htH l)) : Address :=
  let sibling := (htLeafIdx d.pos.val l / 2 ^ k.val) ^^^ 1
  xmssAt l.val k.val sibling (htTreeAddr d.pos.val l)

def wotsSignSite (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (c : Fin (htL l)) : Address :=
  let digit := receiptDigit l ans c
  chainAt l.val (htLeafIdx d.pos.val l) c.val digit (htTreeAddr d.pos.val l)

def htInputSite (d : HMsgDecoded) : Fin 4 → Address
  | ⟨0, _⟩ => topAt 0 0 (bgsTree d)
  | ⟨1, _⟩ => xmssRootSite d 0
  | ⟨2, _⟩ => xmssRootSite d 1
  | ⟨3, _⟩ => xmssRootSite d 2

def tableAuth (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) (k : Fin (htH l)) : NodeM :=
  nodeAtM g (xmssAuthSite d l k)

def tableCarryTarget (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) : Nat :=
  carryTarget l (tableAuth g d l (authZero l))

def storedAuth (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) : Fin (htH l) → NodeM :=
  fun k => if k.val = 0 then carryClear l (tableAuth g d l k) else tableAuth g d l k

def layerReceipt (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4)
    (ctr : Nat) (ans : BitVec 256) : HtLayerSig l :=
  ⟨fun c => loNodeC (g (wotsSignSite d l ans c)),
    storedAuth g d l,
    BitVec.ofNat (htCtrBits l) ctr⟩

def wotsWire (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) (c : Nat) : Query :=
  reqWotsDigest l.val (htLeafIdx d.pos.val l) c (htTreeAddr d.pos.val l) (g (htInputSite d l))

def signLayerReceipt (g : BlindCore.Table Address) (residual : Hash)
    (d : HMsgDecoded) (l : Fin 4) : Option (HtLayerSig l) := do
  let ctr ← findWotsCtrF residual l (htLeafIdx d.pos.val l) (htTreeAddr d.pos.val l)
    (g (htInputSite d l)) (tableCarryTarget g d l)
  pure (layerReceipt g d l ctr (residual (wotsWire g d l ctr)))

def wotsStop (g : BlindCore.Table Address) (r : Hash) (d : HMsgDecoded) (l : Fin 4) :
    Option Nat :=
  findWotsCtrF r l (htLeafIdx d.pos.val l) (htTreeAddr d.pos.val l)
    (g (htInputSite d l)) (tableCarryTarget g d l)

def layerOpens (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256) : List Address :=
  let lf := htLeafIdx d.pos.val l
  let tree := htTreeAddr d.pos.val l
  let chains := (List.finRange (htL l)).flatMap fun c =>
    let digit := receiptDigit l ans c
    (List.range' digit (htW l - digit)).map (fun step => chainAt l.val lf c.val step tree)
  let auth := (List.finRange (htH l)).map (xmssAuthSite d l)
  let path := (List.range (htH l + 1)).map fun k => xmssAt l.val k (lf / 2 ^ k) tree
  chains ++ auth ++ path

def exposeSites : List Address → BlindCore.Record Address →
    OracleComp (BlindCore.Blind Address) (BlindCore.Record Address)
  | [], seen => pure seen
  | a :: as, seen => do
    let label ← SecBlindGame.disclose a
    exposeSites as (Function.update seen a (some label))

def installLabels (g : BlindCore.Table Address) (sites : List Address)
    (seen : BlindCore.Record Address) : BlindCore.Record Address :=
  fun a => if a ∈ sites then some (g a) else seen a

theorem installLabels_cons (g : BlindCore.Table Address) (a : Address)
    (sites : List Address) (seen : BlindCore.Record Address) :
    installLabels g sites (Function.update seen a (some (g a))) = installLabels g (a :: sites) seen := by
  funext b
  by_cases eq : b = a
  · subst b; simp [installLabels, Function.update_self]
  · simp [installLabels, List.mem_cons, eq, Function.update_of_ne]

theorem exposeSites_fixed (g : BlindCore.Table Address) (residual : Hash)
    (sites : List Address) (seen : BlindCore.Record Address) (bad : Bool) :
    ((simulateQ (BlindCore.fixedMonitor g residual) (exposeSites sites seen)).run (seen, bad)) =
      pure (installLabels g sites seen, installLabels g sites seen, bad) := by
  induction sites generalizing seen with
  | nil =>
    have same : installLabels g [] seen = seen := by funext a; simp [installLabels]
    simp [exposeSites, same]
  | cons a sites ih =>
    simp only [exposeSites, SecBlindGame.disclose, simulateQ_bind, simulateQ_spec_query,
      StateT.run_bind, BlindCore.fixedMonitor, BlindCore.records]
    change (pure (g a, Function.update seen a (some (g a)), bad) >>= _) = _
    rw [pure_bind, ih, installLabels_cons]

def recordTable (seen : BlindCore.Record Address) : BlindCore.Table Address :=
  fun a => (seen a).getD 0

theorem recordTable_installed (g : BlindCore.Table Address) (sites : List Address)
    (seen : BlindCore.Record Address) {a : Address} (mem : a ∈ sites) :
    recordTable (installLabels g sites seen) a = g a := by
  simp only [recordTable, installLabels, if_pos mem, Option.getD_some]

theorem layerOpens_wots (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (valid : receiptValid l ans = true) (c : Fin (htL l)) : wotsSignSite d l ans c ∈ layerOpens d l ans := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨c, List.mem_finRange c, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
  rw [List.mem_range']
  have fits : receiptDigit l ans c < htW l := by rw [receiptDigit_eq valid]; exact extractDigitC_lt l _ _ valid c
  exact ⟨0, by omega, by simp⟩

theorem layerOpens_auth (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (k : Fin (htH l)) : xmssAuthSite d l k ∈ layerOpens d l ans := by
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩

theorem layerReceipt_installed (g : BlindCore.Table Address) (d : HMsgDecoded)
    (l : Fin 4) (ctr : Nat) (ans : BitVec 256) (seen : BlindCore.Record Address) (valid : receiptValid l ans = true) :
    layerReceipt (recordTable (installLabels g (layerOpens d l ans) seen)) d l ctr ans =
      layerReceipt g d l ctr ans := by
  unfold layerReceipt
  congr 1
  · funext c
    rw [recordTable_installed _ _ _ (layerOpens_wots d l ans valid c)]
  · have eq : tableAuth (recordTable (installLabels g (layerOpens d l ans) seen)) d l = tableAuth g d l := by
      funext k
      simp only [tableAuth, nodeAtM, recordTable_installed _ _ _ (layerOpens_auth d l ans k)]
    funext k
    dsimp only [storedAuth]
    rw [eq]

def readSignHash (q : Query) (s : SecBlindGame.State Address) :
    OracleComp (BlindCore.Blind Address) (BitVec 256 × SecBlindGame.State Address) :=
  match s.cache q with
  | some y => pure (y, s)
  | none => SecBlindGame.readResidual q none s

def readWotsGrind (wire : Nat → Query) (l : Fin 4) (target : Nat) :
    (fuel start : Nat) → SecBlindGame.State Address →
      OracleComp (BlindCore.Blind Address) (Option (Nat × BitVec 256) × SecBlindGame.State Address)
  | 0, _, s => pure (none, s)
  | fuel + 1, start, s => do
    let (answer, next) ← readSignHash (wire start) s
    if wotsAcceptAns l answer target then
      pure (some (start, answer), next)
    else
      readWotsGrind wire l target fuel (start + 1) next

open private readResidual_fixed coherent_store from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem readSignHash_fixed {decode : Query → Option (Frame Address)} (g : BlindCore.Table Address) (r : Hash)
    (q : Query) (s : SecBlindGame.State Address) (bad : Bool)
    (unframed : decode q = none) (valid : SecBlindGame.Coherent decode g r s) :
    ∃ next : SecBlindGame.State Address, next.seen = s.seen ∧
      SecBlindGame.Coherent decode g r next ∧
      ((simulateQ (BlindCore.fixedMonitor g r) (readSignHash q s)).run (s.seen, bad)) =
        pure ((r q, next), next.seen, bad) := by
  cases cached : s.cache q with
  | none =>
    refine ⟨{s with cache := s.cache.cacheQuery q (r q)}, rfl, ?_, ?_⟩
    · apply coherent_store valid q
      intro f decoded
      rw [unframed] at decoded
      cases decoded
    · rw [readSignHash, cached, readResidual_fixed]
      simp only [Option.map_none, Option.getD_none, Bool.or_false]
  | some y =>
    refine ⟨s, rfl, valid, ?_⟩
    simp only [readSignHash, cached, simulateQ_pure, StateT.run_pure, valid.cache q y cached]

theorem readWotsGrind_fixed {decode : Query → Option (Frame Address)} (g : BlindCore.Table Address) (r : Hash)
    (wire : Nat → Query) (l : Fin 4) (target : Nat) (unframed : ∀ i, decode (wire i) = none)
    (fuel start : Nat) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode g r s) :
    ∃ next : SecBlindGame.State Address, next.seen = s.seen ∧
      SecBlindGame.Coherent decode g r next ∧
      let found := findCtrAux (fun i => wotsAcceptAns l (r (wire i)) target) fuel start
      ((simulateQ (BlindCore.fixedMonitor g r) (readWotsGrind wire l target fuel start s)).run (s.seen, bad)) =
        pure ((found.map (fun c => (c, r (wire c))), next), next.seen, bad) := by
  induction fuel generalizing start s with
  | zero => exact ⟨s, rfl, valid, rfl⟩
  | succ fuel ih =>
    obtain ⟨next, same, validNext, effect⟩ := readSignHash_fixed g r (wire start) s bad (unframed start) valid
    by_cases accept : wotsAcceptAns l (r (wire start)) target = true
    · refine ⟨next, same, validNext, ?_⟩
      simp only [readWotsGrind, simulateQ_bind, StateT.run_bind, effect, pure_bind, accept, if_true,
        simulateQ_pure, StateT.run_pure, findCtrAux, Option.map_some]
    · obtain ⟨finish, unchanged, validFinish, tail⟩ := ih (start + 1) next validNext
      refine ⟨finish, unchanged.trans same, validFinish, ?_⟩
      simpa only [readWotsGrind, simulateQ_bind, StateT.run_bind, effect, pure_bind, accept,
        Bool.false_eq_true, if_false, findCtrAux] using tail

theorem installLabels_coherent {decode : Query → Option (Frame Address)} (g : BlindCore.Table Address) (r : Hash)
    (s : SecBlindGame.State Address) (valid : SecBlindGame.Coherent decode g r s)
    (sites : List Address) :
    SecBlindGame.Coherent decode g r {s with seen := installLabels g sites s.seen} := by
  refine ⟨?_, valid.cache, valid.separated⟩
  intro a x eq
  change installLabels g sites s.seen a = some x at eq
  by_cases mem : a ∈ sites
  · exact (Option.some.inj (by simpa only [installLabels, if_pos mem] using eq)).symm
  · exact valid.seen a x (by simpa only [installLabels, if_neg mem] using eq)

abbrev preMerkleSites (d : HMsgDecoded) (l : Fin 4) := layerOpens d l 0
def earlySites (d : HMsgDecoded) (l : Fin 4) := htInputSite d l :: preMerkleSites d l

def preparedLayer (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) :
    SecBlindGame.State Address :=
  {s with seen := installLabels g (earlySites d l) s.seen}

theorem early_input (d : HMsgDecoded) (l : Fin 4) : htInputSite d l ∈ earlySites d l := List.mem_cons_self ..

theorem early_auth (d : HMsgDecoded) (l : Fin 4) (k : Fin (htH l)) :
    xmssAuthSite d l k ∈ earlySites d l :=
  List.mem_cons_of_mem _ (layerOpens_auth d l 0 k)

theorem input_view (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) :
    wotsWire (recordTable (preparedLayer g d l s).seen) d l = wotsWire g d l := by
  funext c; simp only [wotsWire, preparedLayer, recordTable_installed _ _ _ (early_input d l)]

theorem target_view (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) :
    tableCarryTarget (recordTable (preparedLayer g d l s).seen) d l = tableCarryTarget g d l := by
  simp only [tableCarryTarget, tableAuth, nodeAtM, preparedLayer,
    recordTable_installed _ _ _ (early_auth d l (authZero l))]

def openLayer (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) :
    OracleComp (BlindCore.Blind Address) (Option (HtLayerSig l) × Nat × SecBlindGame.State Address) := do
  let seen ← exposeSites (earlySites d l) s.seen
  let circuit := {s with seen := seen}
  let wire := wotsWire (recordTable seen) d l
  let target := tableCarryTarget (recordTable seen) d l
  let (found, next) ← readWotsGrind wire l target (htGm l + 1) 0 circuit
  match found with
  | none => pure (none, htGm l + 1, next)
  | some (c, y) =>
    let after ← exposeSites (layerOpens d l y) next.seen
    pure (some (layerReceipt (recordTable after) d l c y), c + 1, {next with seen := after})

theorem wotsStop_valid {g : BlindCore.Table Address} {r : Hash} {d : HMsgDecoded} {l : Fin 4} {c : Nat}
    (found : wotsStop g r d l = some c) :
    receiptValid l (r (wotsWire g d l c)) = true := by
  have good := (findCtrAux_some _ _ _ _ found).2.2.1
  exact (Bool.and_eq_true_iff.mp good).1

def grindCalls (fuel : Nat) (found : Option Nat) : Nat :=
  (found.map Nat.succ).getD fuel

theorem receipt_stop (g : BlindCore.Table Address) (r : Hash) (d : HMsgDecoded) (l : Fin 4) :
    signLayerReceipt g r d l = (wotsStop g r d l).map (fun c => layerReceipt g d l c (r (wotsWire g d l c))) := by
  unfold signLayerReceipt wotsStop
  cases findWotsCtrF r l (htLeafIdx d.pos.val l) (htTreeAddr d.pos.val l)
    (g (htInputSite d l)) (tableCarryTarget g d l) <;> rfl

theorem openLayer_fixed_for {decode : Query → Option (Frame Address)} (g : BlindCore.Table Address) (r : Hash)
    (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode g r s) (noFrame : ∀ i, decode (wotsWire g d l i) = none) :
    ∃ next : SecBlindGame.State Address, SecBlindGame.Coherent decode g r next ∧
      ((simulateQ (BlindCore.fixedMonitor g r) (openLayer d l s)).run (s.seen, bad)) =
        pure ((signLayerReceipt g r d l, grindCalls (htGm l + 1) (wotsStop g r d l), next), next.seen, bad) := by
  let circuit := preparedLayer g d l s
  have coherent : SecBlindGame.Coherent decode g r circuit :=
    installLabels_coherent g r s valid (earlySites d l)
  have view := input_view g d l s
  have carry := target_view g d l s
  obtain ⟨next, same, validNext, grind⟩ :=
    readWotsGrind_fixed g r (wotsWire g d l) l (tableCarryTarget g d l) noFrame (htGm l + 1) 0 circuit bad coherent
  have step :
      ((simulateQ (BlindCore.fixedMonitor g r)
        (readWotsGrind (wotsWire g d l) l (tableCarryTarget g d l) (htGm l + 1) 0 circuit)).run
        (circuit.seen, bad)) =
        pure (((wotsStop g r d l).map (fun c => (c, r (wotsWire g d l c))), next), next.seen, bad) := grind
  simp only [openLayer, simulateQ_bind, StateT.run_bind, exposeSites_fixed, pure_bind]
  change ∃ _, _ ∧ (((simulateQ (BlindCore.fixedMonitor g r)
    (readWotsGrind (wotsWire (recordTable circuit.seen) d l) l (tableCarryTarget (recordTable circuit.seen) d l)
      (htGm l + 1) 0 circuit)).run (circuit.seen, bad)) >>= _) = _
  rw [view, carry, step, pure_bind, receipt_stop]
  cases found : wotsStop g r d l with
  | none => exact ⟨next, validNext, rfl⟩
  | some c =>
    let ans := r (wotsWire g d l c)
    let sites := layerOpens d l ans
    have good : receiptValid l ans = true := wotsStop_valid found
    refine ⟨{next with seen := installLabels g sites next.seen}, installLabels_coherent g r next validNext sites, ?_⟩
    simp only [Option.map_some, simulateQ_bind, StateT.run_bind, exposeSites_fixed, pure_bind,
      simulateQ_pure, StateT.run_pure, grindCalls, Option.getD_some, Nat.succ_eq_add_one, sites, ans,
      layerReceipt_installed g d l c _ next.seen good]

end ShrincsGolfCandidate.F5_2871.SecFinish
