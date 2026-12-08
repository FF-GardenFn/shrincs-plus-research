import ShrincsGolfCandidate.F5_2871.SecFinishWots

/-!
# F5_2871 Read Audit, Guardless BGS Disclosure Closure (`BgsAllowed`), and WOTS Grind Tracking

Establishes:
1. `ReadAudit` / `fixedGame_reads`: every matched frame query in an accepting run has all input
   sites already visible in `circuit.seen`, and every kind-9 WOTS query is cached.
2. `BgsAllowed`: exact disclosure closure of `bgsOpens` across guardless rounds `r ∈ {0..4, 6..10}`
   via `BgsCover.KnownList`, closed under `SecBlindGame.request`, `openLayer`, `openSign`, and
   `tapeObserve` (`observeGame_tapeSites`).
3. `bgsAllowed_guard5`, `bgsAllowed_guard11`, `bgsAllowed_edge5`, `bgsAllowed_edge11`,
   `bgsAllowed_edgeGL`: direct bridge from `BgsAllowed (signingHistory tape)` to the 5 exposure
   predicates of `Extraction.BgsExposureAudit`.
4. `GrindWithin` / `fixedGame_grindSites` / `wots_opened`: tracks which WOTS chain sites can be
   exposed during a run (using `IsBgsHeader` as a lightweight BGS invariant).
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec Wire SecCodec BgsCode Digits OccOwner OccFirewall
open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlantedTransfer Extraction BgsCover
open SecBlindGame (Address Frame address guardAt ownerAt edgeAt topAt chainAt xmssAt queryTree)
open SecPlanting (Circuit Words structuredQueries)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

-- gate target of the signer's walk (fixed by the key and the tree answers)
variable {tgt : Nat → Nat}

/-! ### Seen Monotonicity & `ReadAudit` -/

theorem layer_seen_mono (d : HMsgDecoded) (l : Fin 4)
    (s : SecBlindGame.State Address) (out : Option (HtLayerSig l) × Nat × SecBlindGame.State Address)
    (ran : out ∈ support (openLayer d l s)) {a : Address} (seen : s.seen a ≠ none) :
    out.2.2.seen a ≠ none := by
  simp only [openLayer, mem_support_bind_iff] at ran
  obtain ⟨opened, pre, ⟨found, next⟩, step, rest⟩ := ran
  have kept0 : opened a ≠ none := (exposeSites_present _ _ opened pre a).2 (Or.inr seen)
  have same := readWotsGrind_seen _ _ _ _ _ _ _ step
  have kept : next.seen a ≠ none := by
    rw [same]
    exact kept0
  cases found with
  | none =>
    rw [mem_support_pure_iff] at rest
    subst out
    exact kept
  | some hit =>
    simp only [mem_support_bind_iff, mem_support_pure_iff] at rest
    obtain ⟨record, exposed, rfl⟩ := rest
    exact (exposeSites_present _ _ record exposed a).2 (Or.inr kept)

theorem sign_seen_mono (row : Row) (s : SecBlindGame.State Address)
    (out : Option (Bytes SIG_BYTES) × Nat × SecBlindGame.State Address)
    (ran : out ∈ support ((openSign tgt) row s)) {a : Address} (seen : s.seen a ≠ none) :
    out.2.2.seen a ≠ none := by
  cases stop : (SecAdvance.stop tgt) row with
  | none =>
    simp only [openSign, stop, mem_support_pure_iff] at ran
    subst out
    exact seen
  | some c =>
    simp only [openSign, stop, mem_support_bind_iff] at ran
    obtain ⟨⟨first, fee0, s0⟩, run0, rest⟩ := ran
    have h0 := layer_seen_mono _ 0 s _ run0 seen
    cases first with
    | none => rw [mem_support_pure_iff] at rest; subst out; exact h0
    | some first =>
      rw [mem_support_bind_iff] at rest
      obtain ⟨⟨second, fee1, s1⟩, run1, rest⟩ := rest
      have h1 := layer_seen_mono _ 1 s0 _ run1 h0
      cases second with
      | none => rw [mem_support_pure_iff] at rest; subst out; exact h1
      | some second =>
        rw [mem_support_bind_iff] at rest
        obtain ⟨⟨third, fee2, s2⟩, run2, rest⟩ := rest
        have h2 := layer_seen_mono _ 2 s1 _ run2 h1
        cases third with
        | none => rw [mem_support_pure_iff] at rest; subst out; exact h2
        | some third =>
          rw [mem_support_bind_iff] at rest
          obtain ⟨⟨fourth, fee3, s3⟩, run3, rest⟩ := rest
          have h3 := layer_seen_mono _ 3 s2 _ run3 h2
          cases fourth with
          | none => rw [mem_support_pure_iff] at rest; subst out; exact h3
          | some fourth =>
            simp only [mem_support_bind_iff, mem_support_pure_iff] at rest
            obtain ⟨record, opened, rfl⟩ := rest
            exact (exposeSites_present _ _ record opened a).2 (Or.inr h3)

def ReadAudit (t : Tables) (s : BlindGameState) : Prop :=
  ∀ q ∈ s.trace,
    (tagOf q = 0 → kindOf q = 9 → s.circuit.cache q ≠ none) ∧
    ∀ f, decode q = some f →
      SecBlindGame.OutputHit t.low q f.site (SecBlindGame.reference decode t.low t.high t.residual q) →
      ∀ p ∈ f.inputs, s.circuit.seen p.1 ≠ none

theorem fixedStep_reads (t : Tables) (q : GameSpec.Domain) (s : MonitorState)
    (valid : CircuitValid t s) (audit : ReadAudit t s.1)
    (out : Option (GameSpec.Range q) × MonitorState)
    (ran : out ∈ support ((executeStep tgt) t q s)) (clear : out.2.2.2.1.2 = false) :
    ReadAudit t out.2.1 := by
  obtain ⟨s, d, b, advance⟩ := s
  obtain ⟨b, bad⟩ := b
  obtain ⟨same, sound⟩ := valid
  change b = s.circuit.seen at same
  subst b
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [executeStep, mem_support_bind_iff, mem_support_pure_iff] at ran
    obtain ⟨_, _, rfl⟩ := ran
    exact audit
  · by_cases room : s.remaining = 0
    · simp only [executeStep, room, if_true, mem_support_pure_iff] at ran
      subst out
      exact audit
    · by_cases tag : tagOf q = 3
      · simp only [executeStep, room, if_false, tag, if_true, mem_support_bind_iff,
          mem_support_pure_iff] at ran
        obtain ⟨_, _, rfl⟩ := ran
        intro p mem
        rcases List.mem_cons.mp mem with same | old
        · subst p
          constructor
          · intro zero; rw [tag] at zero; cases zero
          · intro f decoded; have zero := (decoded_public decoded).1; rw [tag] at zero; cases zero
        · exact audit p old
      · simp only [executeStep, room, tag, if_false, mem_support_bind_iff,
          mem_support_pure_iff] at ran
        obtain ⟨x, step, rfl⟩ := ran
        have support := fixedRuns_support t.low t.residual _ _ x step
        obtain ⟨_, reply, _, _, inspect⟩ :=
          SecBlindGame.request_agrees decode t.low t.high t.residual q s.circuit bad sound x step clear
        have preservedCache : CacheExtends s.circuit x.1.2 := by
          rcases request_cache_change t.high q s.circuit x.1 support with same | ⟨empty, changeCache⟩
          · intro p y old; rwa [same]
          · intro p y old
            have ne : p ≠ q := by rintro rfl; rw [empty] at old; cases old
            rw [changeCache, QueryCache.cacheQuery_of_ne _ _ ne]
            exact old
        intro p mem
        rcases List.mem_cons.mp mem with same | old
        · subst p
          constructor
          · intro zero nine
            rw [run_kindNine t.low t.high t.residual q s.circuit bad zero nine,
              mem_support_pure_iff] at step
            subst x
            cases h : s.circuit.cache q with
            | none => simp only [QueryCache.cacheQuery_self]; exact Option.some_ne_none _
            | some y => simpa only [h] using Option.some_ne_none y
          · intro f decoded hit a member
            obtain ⟨y, visible, _⟩ := SecBlindGame.inspect_seen
              (inspect f decoded (by rw [reply]; exact hit)) a member
            exact request_seen_mono t.high q s.circuit x.1 support a.1 (by rw [visible]; exact Option.some_ne_none _)
        · obtain ⟨cached, exposed⟩ := audit p old
          refine ⟨fun zero nine empty => ?_, fun f decoded hit a member =>
            request_seen_mono t.high q s.circuit x.1 support a.1 (exposed f decoded hit a member)⟩
          cases eq : s.circuit.cache p with
          | none => exact cached zero nine eq
          | some y => exact Option.some_ne_none y ((preservedCache p y eq).symm.trans empty)
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [executeStep, cap, if_true, mem_support_pure_iff] at ran
      subst out
      exact audit
    · simp only [executeStep, cap, if_false, mem_support_bind_iff] at ran
      obtain ⟨row, _, step, opened, rest⟩ := ran
      have support := fixedRuns_support t.low t.residual _ _ step opened
      have preservedCache := (openSign_no_new_wots t.low t.residual row.1 s.circuit bad sound step opened).1
      have preserved : ∀ p ∈ s.trace, (tagOf p = 0 → kindOf p = 9 → step.1.2.2.cache p ≠ none) ∧
          ∀ f, decode p = some f →
            SecBlindGame.OutputHit t.low p f.site (SecBlindGame.reference decode t.low t.high t.residual p) →
            ∀ a ∈ f.inputs, step.1.2.2.seen a.1 ≠ none := by
        intro p old
        obtain ⟨cached, exposed⟩ := audit p old
        refine ⟨fun zero nine empty => ?_, fun f decoded hit a member =>
          sign_seen_mono row.1 s.circuit step.1 support (exposed f decoded hit a member)⟩
        cases eq : s.circuit.cache p with
        | none => exact cached zero nine eq
        | some y => exact Option.some_ne_none y ((preservedCache p y eq).symm.trans empty)
      split at rest <;> rw [mem_support_pure_iff] at rest <;> subst out <;> exact preserved

open private coherent_reveal from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem fixedGame_reads (t : Tables) (a : F5Adversary) (Q : Nat)
    (out : Option GameOutput × MonitorState) (ran : out ∈ support ((executeGame tgt) t a Q))
    (clear : ¬ MonitorHit t out.2) : ReadAudit t out.2.1 := by
  have traverse {α : Type} (p : OracleComp GameSpec α) (s : MonitorState)
      (valid : CircuitValid t s) (audit : ReadAudit t s.1)
      (out : Option α × MonitorState) (ran : out ∈ support ((executeRun tgt) t p s))
      (clear : ¬ MonitorHit t out.2) : ReadAudit t out.2.1 := by
    induction p using OracleComp.inductionOn generalizing s with
    | pure x =>
      simp only [executeRun, construct_pure, mem_support_pure_iff] at ran
      subst out; exact audit
    | query_bind q f ih =>
      simp only [executeRun, construct_query_bind, mem_support_bind_iff] at ran
      obtain ⟨⟨response, next⟩, step, tail⟩ := ran
      cases response with
      | none =>
        rw [mem_support_pure_iff] at tail; subst out
        exact fixedStep_reads t q s valid audit _ step
          (Bool.eq_false_iff.mpr fun bad => clear (Or.inr (Or.inr bad)))
      | some x =>
        have hb : next.2.2.1.2 = false := Bool.eq_false_iff.mpr fun bad =>
          clear (executeRun_hit t (f x) next (Or.inr (Or.inr bad)) out tail)
        exact ih x next (fixedStep_circuit t q s valid _ step hb)
          (fixedStep_reads t q s valid audit _ step hb) tail
  exact traverse _ _ ⟨rfl, coherent_reveal (coherent_reveal (coherent_reveal
    (SecBlindGame.initial_coherent decode t.low t.residual) keygenRoot) (topSite7 0)) (topSite7 1)⟩
    (by intro q mem; cases mem) out ran clear

theorem matched_read {t : Tables} {s : BlindGameState}
    (audit : ReadAudit t s) {q : Query} (read : q ∈ s.trace) {f : Frame Address}
    (decoded : decode q = some f) (matched : f.Matches t.low)
    (p : Address × BlindCore.Label) (mem : p ∈ f.inputs) : s.circuit.seen p.1 ≠ none := by
  let ans := SecBlindGame.reference decode t.low t.high t.residual q
  have label : ans = t.low f.site := by
    simp only [ans, SecBlindGame.reference, decoded, if_pos matched]
  have hit := (outputHit_same_width t.low q f.site ans ans label).mp rfl
  exact (audit q read).2 f decoded hit p mem

/-! ### BGS Coordinate Bounds & Address Helpers -/

def ownerOfNat (ow : Nat) : Owner :=
  ⟨⟨(ow / 16) % 16, Nat.mod_lt _ (by decide)⟩, ⟨ow % 16, Nat.mod_lt _ (by decide)⟩⟩

theorem ownerOfNat_addr {ow : Nat} (h : ow < 256) : (ownerOfNat ow).addr = ow := by
  unfold ownerOfNat Owner.addr; dsimp only; omega

theorem ownerOfNat_of_owner (u : Owner) : ownerOfNat u.addr = u :=
  Owner.addr_injective (ownerOfNat_addr u.addr_lt)

theorem ownerOfNat_shift_addr {ow b : Nat} (how : ow < 256) (hb : b < 16) :
    ((ownerOfNat ow).shift ⟨b, hb⟩).addr = (ow % 16) * 16 + b := by
  rw [Owner.shift_addr, ownerOfNat_addr how]

theorem rowCap_pos {ri d : Nat} (hri : ri < 12) (hd : d < rowDepth ri) : 0 < rowCap ri d := by
  have hc : ri = 0 ∨ ri = 5 ∨ ri = 11 ∨ (ri < 11 ∧ ri ≠ 0 ∧ ri ≠ 5) := by omega
  rcases hc with rfl | rfl | rfl | ⟨hlt, h0, h5⟩
  · have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by simp [rowDepth] at hd; omega
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by simp [rowDepth] at hd; omega
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · have h : d = 0 ∨ d = 1 ∨ d = 2 := by simp [rowDepth] at hd; omega
    rcases h with rfl | rfl | rfl <;> decide
  · have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by simp [rowDepth, show ri ≠ 11 by omega] at hd; omega
    have hrc : rowCap ri d = capListGL d := by unfold rowCap; simp [h0, h5, show ri ≠ 11 by omega]
    rw [hrc]
    rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem rowDepth_pos (ri : Nat) : 0 < rowDepth ri := by
  unfold rowDepth; split <;> decide

private theorem chainAt_not_bgs (l lf c st : Nat) (tree : BitVec 64) :
    ¬ IsBgsHeader (chainAt l lf c st tree) := by
  unfold chainAt IsBgsHeader; split <;>
    simp only [field_at, w0PrfWots, w0WotsStep, BitVec.toNat_ofNat] <;> omega

private theorem xmssAt_not_bgs (l ht idx : Nat) (tree : BitVec 64) :
    ¬ IsBgsHeader (xmssAt l ht idx tree) := by
  unfold xmssAt IsBgsHeader; split <;>
    simp only [field_at, w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] <;> omega

theorem rowCap_le_14 (ri d : Nat) : rowCap ri d ≤ 14 := by
  unfold rowCap capList0 capListGL capListG capListL
  split_ifs <;> rcases d with _ | _ | _ | _ | _ | _ <;> simp

def BgsSiteBound (a : Address) : Prop :=
  (headerField a 0 8 = 4 →
    headerField a 8 4 < 12 ∧
    headerField a 24 5 + 1 ≤ rowCap (headerField a 8 4) (rowDepth (headerField a 8 4))) ∧
  (headerField a 0 8 = 12 →
    headerField a 8 4 < 12 ∧
    headerField a 20 3 < rowDepth (headerField a 8 4) ∧
    headerField a 23 5 < 2 ^ (headerField a 20 3 + 1) ∧
    headerField a 28 5 + 1 ≤ rowCap (headerField a 8 4) (headerField a 20 3)) ∧
  (headerField a 0 8 = 16 →
    headerField a 8 4 < 12 ∧
    headerField a 20 3 < rowDepth (headerField a 8 4) ∧
    headerField a 23 4 < 2 ^ headerField a 20 3)

theorem bgsBound_other {a : Address} (h : headerField a 0 8 ∉ ({4, 12, 16} : Set Nat)) :
    BgsSiteBound a := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact ⟨fun e => (h.1 e).elim, fun e => (h.2.1 e).elim, fun e => (h.2.2 e).elim⟩

theorem bgsBound_guardAt {ri ow lf st : Nat} {tree : BitVec 64}
    (hri : ri < 12) (hst : st ≤ rowCap ri (rowDepth ri)) :
    BgsSiteBound (guardAt ri ow lf st tree) := by
  unfold guardAt
  split
  · apply bgsBound_other
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0PrfBgs, BitVec.toNat_ofNat]
    omega
  · next hnz =>
    have hcap := rowCap_le_14 ri (rowDepth ri)
    refine ⟨?_, ?_, ?_⟩
    · intro _
      simp only [field_at, w0BgsGuard, BitVec.toNat_ofNat]
      have : ri % 16 = ri := Nat.mod_eq_of_lt (by omega)
      have : (st - 1) % 32 = st - 1 := Nat.mod_eq_of_lt (by omega)
      have hf1 : (4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16) +
          2 ^ 24 * ((st - 1) % 32)) % 2 ^ 64 / 2 ^ 8 % 2 ^ 4 = ri := by omega
      have hf2 : (4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16) +
          2 ^ 24 * ((st - 1) % 32)) % 2 ^ 64 / 2 ^ 24 % 2 ^ 5 = st - 1 := by omega
      rw [hf1, hf2]; omega
    · intro h; simp only [field_at, w0BgsGuard, BitVec.toNat_ofNat] at h; omega
    · intro h; simp only [field_at, w0BgsGuard, BitVec.toNat_ofNat] at h; omega

theorem bgsBound_ownerAt {ri ow d p : Nat} {tree : BitVec 64}
    (hri : ri < 12) (hd : d ≤ rowDepth ri) (hp : p < 2 ^ d) :
    BgsSiteBound (ownerAt ri ow d p tree) := by
  unfold ownerAt
  split
  · apply bgsBound_other
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0BgsLeaf, BitVec.toNat_ofNat]
    omega
  · next hne =>
    have hdlt : d < rowDepth ri := by omega
    have hdp : rowDepth ri ≤ 4 := by unfold rowDepth; split <;> decide
    have hp16 : p < 16 := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 4))
    refine ⟨?_, ?_, ?_⟩
    · intro h; simp only [field_at, w0BgsMerge, BitVec.toNat_ofNat] at h; omega
    · intro h; simp only [field_at, w0BgsMerge, BitVec.toNat_ofNat] at h; omega
    · intro _
      simp only [field_at, w0BgsMerge, BitVec.toNat_ofNat]
      have hf1 : (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) +
          2 ^ 23 * (p % 16)) % 2 ^ 64 / 2 ^ 8 % 2 ^ 4 = ri := by omega
      have hf2 : (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) +
          2 ^ 23 * (p % 16)) % 2 ^ 64 / 2 ^ 20 % 2 ^ 3 = d := by omega
      have hf3 : (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) +
          2 ^ 23 * (p % 16)) % 2 ^ 64 / 2 ^ 23 % 2 ^ 4 = p := by omega
      rw [hf1, hf2, hf3]; exact ⟨hri, hdlt, hp⟩

theorem bgsBound_edgeAt {ri ow d idx st : Nat} {tree : BitVec 64}
    (hri : ri < 12) (hd : d < rowDepth ri) (hidx : idx < 2 ^ (d + 1)) (hst : st ≤ rowCap ri d) :
    BgsSiteBound (edgeAt ri ow d idx st tree) := by
  unfold edgeAt
  split
  · exact bgsBound_ownerAt hri (by omega) hidx
  · next hnz =>
    have hdp : rowDepth ri ≤ 4 := by unfold rowDepth; split <;> decide
    have hidx32 : idx < 32 := hidx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d + 1 ≤ 5))
    have hcap := rowCap_le_14 ri d
    refine ⟨?_, ?_, ?_⟩
    · intro h; simp only [field_at, w0BgsEdge, BitVec.toNat_ofNat] at h; omega
    · intro _
      simp only [field_at, w0BgsEdge, BitVec.toNat_ofNat]
      have hf1 : (12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) +
          2 ^ 23 * (idx % 32) + 2 ^ 28 * ((st - 1) % 32)) % 2 ^ 64 / 2 ^ 8 % 2 ^ 4 = ri := by omega
      have hf2 : (12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) +
          2 ^ 23 * (idx % 32) + 2 ^ 28 * ((st - 1) % 32)) % 2 ^ 64 / 2 ^ 20 % 2 ^ 3 = d := by omega
      have hf3 : (12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) +
          2 ^ 23 * (idx % 32) + 2 ^ 28 * ((st - 1) % 32)) % 2 ^ 64 / 2 ^ 23 % 2 ^ 5 = idx := by omega
      have hf4 : (12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) +
          2 ^ 23 * (idx % 32) + 2 ^ 28 * ((st - 1) % 32)) % 2 ^ 64 / 2 ^ 28 % 2 ^ 5 = st - 1 := by omega
      rw [hf1, hf2, hf3, hf4]; refine ⟨hri, hd, hidx, by omega⟩
    · intro h; simp only [field_at, w0BgsEdge, BitVec.toNat_ofNat] at h; omega

open private publicLayout layoutAt from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem kindOf_decoded_bgs {q : Query}
    (hpub : tagOf q = 0) (layout : (publicLayout q).isSome = true) :
    kindOf q = 1 ∨ kindOf q = 2 ∨ kindOf q = 3 ∨ kindOf q = 4 ∨
    kindOf q = 5 ∨ kindOf q = 6 ∨ kindOf q = 7 ∨ kindOf q = 8 := by
  by_contra hnone
  simp only [not_or] at hnone
  unfold publicLayout layoutAt at layout
  rw [if_neg (not_not.mpr hpub)] at layout
  dsimp only at layout
  split at layout <;> first | omega | cases layout

open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent slot
  from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem bgsBound_parent {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (valid : BgsSiteBound f.site)
    {p : Address × BlindCore.Label} (mem : p ∈ f.inputs) : BgsSiteBound p.1 := by
  obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  change BgsSiteBound (address (word0Of q) (queryTree q)) at valid
  have hpub : tagOf q = 0 := (decoded_public decoded).1
  have h08 : headerField (address (word0Of q) (queryTree q)) 0 8 = 4 * kindOf q := by
    simp only [field_at]
    have htag : (word0Of q).toNat % 4 = 0 := hpub
    change (word0Of q).toNat / 1 % 256 = 4 * ((word0Of q).toNat / 4 % 64)
    omega
  have hslot (s w : Nat) : headerField (address (word0Of q) (queryTree q)) s w = slot q s w := by
    simp only [field_at, slot]
  rcases kindOf_decoded_bgs hpub (by rw [layout]; rfl) with hk | hk | hk | hk | hk | hk | hk | hk
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte,
      Option.some.injEq] at layout
    subst layout; dsimp only [Layout.parent]
    have hb := valid.1 (by rw [h08, hk])
    rw [hslot 8 4, hslot 24 5] at hb
    exact bgsBound_guardAt hb.1 (by omega)
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    by_cases h5 : slot q 8 4 = 5
    · simp only [h5, ↓reduceIte, Option.some.injEq] at layout
      subst layout; dsimp only [Layout.parent]
      split
      · exact bgsBound_guardAt (by decide) le_rfl
      · exact bgsBound_ownerAt (by decide) (by decide) (by decide)
    · by_cases h11 : slot q 8 4 = 11
      · simp only [h11, show (11 : Nat) ≠ 5 by decide, ↓reduceIte, Option.some.injEq] at layout
        subst layout; dsimp only [Layout.parent]
        exact bgsBound_guardAt (by decide) le_rfl
      · by_cases hlt : slot q 8 4 < 11
        · simp only [h5, h11, hlt, ↓reduceIte, Option.some.injEq] at layout
          subst layout; dsimp only [Layout.parent]
          exact bgsBound_ownerAt (by omega) (by unfold rowDepth; split <;> decide) (by decide)
        · simp only [h5, h11, hlt, ↓reduceIte, reduceCtorEq] at layout
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte,
      Option.some.injEq] at layout
    subst layout; dsimp only [Layout.parent]
    have hb := valid.2.1 (by rw [h08, hk])
    rw [hslot 8 4, hslot 20 3, hslot 23 5, hslot 28 5] at hb
    exact bgsBound_edgeAt hb.1 hb.2.1 hb.2.2.1 (by omega)
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · injection layout with h; subst h; dsimp only [Layout.parent]
      have hb := valid.2.2 (by rw [h08, hk])
      rw [hslot 8 4, hslot 20 3, hslot 23 4] at hb
      have hi : i.val < 2 := i.isLt
      have hidx : 2 * slot q 23 4 + i.val < 2 ^ (slot q 20 3 + 1) := by rw [pow_succ]; omega
      exact bgsBound_edgeAt hb.1 hb.2.1 hidx le_rfl
    · cases layout
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · injection layout with h; subst h; dsimp only [Layout.parent]
      simp only [topAt, ↓reduceIte]
      exact bgsBound_ownerAt (by decide) (by decide) (by decide)
    · split at layout
      · rename_i hlt
        injection layout with h; subst h; dsimp only [Layout.parent]
        simp only [topAt, show slot q 8 4 + 1 ≠ 5 by have := hlt.1; omega, ↓reduceIte]
        apply bgsBound_other
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0BgsTopMerge, BitVec.toNat_ofNat]
        split_ifs <;> omega
      · cases layout
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte,
      Option.some.injEq] at layout
    subst layout; dsimp only [Layout.parent]
    apply bgsBound_other
    unfold chainAt; split <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0PrfWots, w0WotsStep,
        BitVec.toNat_ofNat] <;> omega
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · injection layout with h; subst h; dsimp only [Layout.parent]
      apply bgsBound_other
      unfold chainAt; split <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0PrfWots, w0WotsStep,
          BitVec.toNat_ofNat] <;> omega
    · cases layout
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · injection layout with h; subst h; dsimp only [Layout.parent]
      apply bgsBound_other
      unfold xmssAt; split <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0WotsCompress, w0XmssNode,
          BitVec.toNat_ofNat] <;> omega
    · cases layout

def BoundedSite (a : Address) : Prop := BgsSiteBound a ∧ WotsStepBound a

theorem BoundedSite.parent {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (valid : BoundedSite f.site)
    {p : Address × BlindCore.Label} (mem : p ∈ f.inputs) : BoundedSite p.1 :=
  ⟨bgsBound_parent decoded valid.1 mem, decoded_parent_wotsBound decoded valid.2 mem⟩

/-! ### `KnownList` Helpers & `BgsAllowed` Guardless Closure -/

theorem knownList_of_hist {hist : List HMsgDecoded} {d : HMsgDecoded}
    (hd : d ∈ hist) (ri : Fin BGS_ROUNDS) :
    KnownList hist d.pos ri (bgsOwner d ri) := by
  unfold KnownList
  have hri : ri.val < 12 := ri.isLt
  cases hk : 11 - ri.val with
  | zero =>
    have h11 : ri = ⟨11, by decide⟩ := Fin.ext (by change ri.val = 11; omega)
    subst h11
    exact ⟨d, hd, rfl, rfl⟩
  | succ k =>
    unfold KnownRevList
    split_ifs with h6 hle
    · have h5 : ri = ⟨5, by decide⟩ := Fin.ext (by change ri.val = 5; omega)
      subst h5
      exact ⟨d, hd, rfl, rfl⟩
    · left
      have heq : (⟨11 - (k + 1), by unfold BGS_ROUNDS; omega⟩ : Fin BGS_ROUNDS) = ri :=
        Fin.ext (by dsimp only; omega)
      rw [heq]
      exact ⟨d, hd, rfl, rfl⟩
    · omega

theorem knownList_of_all_children {hist : List HMsgDecoded} {pos : Position}
    {ri : Fin 11} (hne5 : ri.val ≠ 5) (ow : Owner)
    (hall : ∀ y : Nibble, KnownList hist pos ⟨ri.val + 1, by unfold BGS_ROUNDS; omega⟩ (ow.shift y)) :
    KnownList hist pos ⟨ri.val, by unfold BGS_ROUNDS; omega⟩ ow := by
  unfold KnownList at hall ⊢
  have hri : ri.val < 11 := ri.isLt
  have hsub : 11 - ri.val = (11 - (ri.val + 1)) + 1 := by omega
  rw [hsub]
  unfold KnownRevList
  have hne6 : (11 - (ri.val + 1)) + 1 ≠ 6 := by omega
  have hle11 : (11 - (ri.val + 1)) + 1 ≤ 11 := by omega
  rw [if_neg hne6, dif_pos hle11]
  exact Or.inr hall

theorem knownRevList_has_hist {hist : List HMsgDecoded} {pos : Position} :
    ∀ k ow, KnownRevList hist pos k ow → ∃ d ∈ hist, d.pos = pos
  | 0, _, ⟨d, hd, hpos, _⟩ => ⟨d, hd, hpos⟩
  | k + 1, ow, h => by
    unfold KnownRevList at h
    split_ifs at h with h6 hle
    · obtain ⟨d, hd, hpos, _⟩ := h; exact ⟨d, hd, hpos⟩
    · rcases h with ⟨d, hd, hpos, _⟩ | hall
      · exact ⟨d, hd, hpos⟩
      · exact knownRevList_has_hist k (ow.shift ⟨0, by decide⟩) (hall ⟨0, by decide⟩)

theorem knownList_has_hist {hist : List HMsgDecoded} {pos : Position} {r : Fin BGS_ROUNDS} {ow : Owner}
    (h : KnownList hist pos r ow) : ∃ d ∈ hist, d.pos = pos :=
  knownRevList_has_hist (11 - r.val) ow h

theorem bgsTree_injective {a b : Position} (h : BitVec.ofNat 64 a.val = BitVec.ofNat 64 b.val) :
    a = b := by
  apply Fin.ext
  have hv := congrArg BitVec.toNat h
  have hlt : 2 ^ 37 < 2 ^ 64 := by decide
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a.isLt.trans hlt),
    Nat.mod_eq_of_lt (b.isLt.trans hlt)] at hv
  exact hv

/-- Guardless-closed BGS disclosure predicate:
    1. Any top-tree node (`lvl ≤ 5`) of a signed position `d ∈ hist`;
    2. Any site explicitly opened in `bgsOpens d` (`d ∈ hist`);
    3. Any guardless round owner subtree node whose descendant leaf owners at `ri + 1` are all `KnownList`;
    4. Any guardless round edge chain node whose descendant leaf owners at `ri + 1` are all `KnownList`. -/
def BgsAllowed (hist : List HMsgDecoded) (a : Address) : Prop :=
  (∃ d ∈ hist, ∃ lvl ≤ 5, ∃ p < 2 ^ lvl, a = topAt lvl p (bgsTree d)) ∨
  (∃ d ∈ hist, a ∈ bgsOpens d) ∨
  (∃ pos : Position, ∃ ri : Fin 11, ri.val ≠ 5 ∧ ∃ (ow : Owner) (dep p : Nat),
    dep ≤ 4 ∧ p < 2 ^ dep ∧ a = ownerAt ri.val ow.addr dep p (BitVec.ofNat 64 pos.val) ∧
    ∀ x : Fin 16, x.val / 2 ^ (4 - dep) = p →
      KnownList hist pos ⟨ri.val + 1, by unfold BGS_ROUNDS; omega⟩ (ow.shift x)) ∨
  (∃ pos : Position, ∃ ri : Fin 11, ri.val ≠ 5 ∧ ∃ (ow : Owner) (dep idx st : Nat),
    dep < 4 ∧ idx < 2 ^ (dep + 1) ∧ st ≤ rowCap ri.val dep ∧
    a = edgeAt ri.val ow.addr dep idx st (BitVec.ofNat 64 pos.val) ∧
    ∀ x : Fin 16, x.val / 2 ^ (3 - dep) = idx →
      KnownList hist pos ⟨ri.val + 1, by unfold BGS_ROUNDS; omega⟩ (ow.shift x))

/-! ### Exact `bgsOpens` Inversion Lemmas -/

private theorem mem_drop_range_bounds {n m x : Nat} (h : x ∈ (List.range n).drop m) :
    m ≤ x ∧ x < n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_drop, List.getElem_range]
  rw [List.length_drop, List.length_range] at hi
  omega

private theorem mem_bgsOpens_cases {d : HMsgDecoded} {a : Address} (h : a ∈ bgsOpens d) :
    (∃ lvl ≤ 5, ∃ p < 2 ^ lvl, a = topAt lvl p (bgsTree d)) ∨
    (∃ ri : Fin 12,
      (∃ k ≤ rowDepth ri.val,
        a = ownerAt ri.val (bgsOwner d ri).addr (rowDepth ri.val - k) (bgsRoundLeaf d ri / 2 ^ k) (bgsTree d)) ∨
      (rowHasGuard ri.val = true ∧ ∃ st,
        rowCap ri.val (rowDepth ri.val) - bgsRoundDigits d ri (rowDepth ri.val) ≤ st ∧
        st ≤ rowCap ri.val (rowDepth ri.val) ∧
        a = guardAt ri.val (bgsOwner d ri).addr (bgsRoundLeaf d ri) st (bgsTree d)) ∨
      (∃ k < rowDepth ri.val,
        let dep := rowDepth ri.val - k - 1
        let idx := bgsRoundLeaf d ri / 2 ^ k
        let cap := rowCap ri.val dep
        (∃ st ≤ cap, a = edgeAt ri.val (bgsOwner d ri).addr dep idx st (bgsTree d)) ∨
        (∃ st, cap - bgsRoundDigits d ri dep ≤ st ∧ st ≤ cap ∧
          a = edgeAt ri.val (bgsOwner d ri).addr dep (idx ^^^ 1) st (bgsTree d)))) := by
  unfold bgsOpens at h
  rcases List.mem_append.mp h with htop | hrounds
  · left
    obtain ⟨lvl, hlvl, hp⟩ := List.mem_flatMap.mp htop
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    exact ⟨lvl, Nat.lt_succ_iff.mp (List.mem_range.mp hlvl), p, List.mem_range.mp hp', rfl⟩
  · right
    obtain ⟨ri, _, hri⟩ := List.mem_flatMap.mp hrounds
    refine ⟨ri, ?_⟩
    unfold bgsOwnerOpens at hri
    rcases List.mem_append.mp hri with hog | hedge
    · rcases List.mem_append.mp hog with hown | hgrd
      · left
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hown
        exact ⟨k, Nat.lt_succ_iff.mp (List.mem_range.mp hk), rfl⟩
      · right; left
        by_cases hg : rowHasGuard ri.val = true
        · simp only [hg, ↓reduceIte] at hgrd
          obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hgrd
          have hb := mem_drop_range_bounds hst
          exact ⟨hg, st, hb.1, by omega, rfl⟩
        · simp only [hg, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hgrd
    · right; right
      obtain ⟨k, hk, he⟩ := List.mem_flatMap.mp hedge
      refine ⟨k, List.mem_range.mp hk, ?_⟩
      rcases List.mem_append.mp he with hact | hsib
      · left
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hact
        exact ⟨st, Nat.lt_succ_iff.mp (List.mem_range.mp hst), rfl⟩
      · right
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hsib
        have hb := mem_drop_range_bounds hst
        exact ⟨st, hb.1, by omega, rfl⟩

open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem guardAt_coords {ri ow lf st ri' ow' lf' st' : Nat} {t t' : BitVec 64}
    (hri : ri < 16) (how : ow < 256) (hlf : lf < 16) (hst : st ≤ 32)
    (hri' : ri' < 16) (how' : ow' < 256) (hlf' : lf' < 16) (hst' : st' ≤ 32)
    (eq : guardAt ri ow lf st t = guardAt ri' ow' lf' st' t') :
    ri = ri' ∧ ow = ow' ∧ lf = lf' ∧ st = st' ∧ t = t' := by
  unfold guardAt at eq
  split at eq <;> split at eq <;>
    obtain ⟨hw, ht⟩ := address_injective eq <;>
    have hnat := congrArg BitVec.toNat hw <;>
    simp only [w0PrfBgs, w0BgsGuard, BitVec.toNat_ofNat] at hnat
  all_goals first | omega | exact ⟨by omega, by omega, by omega, by omega, ht⟩

open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem ownerAt_coords {ri ow d p ri' ow' d' p' : Nat} {t t' : BitVec 64}
    (hri : ri < 12) (how : ow < 256) (hd : d ≤ rowDepth ri) (hp : p < 16)
    (hri' : ri' < 12) (how' : ow' < 256) (hd' : d' ≤ rowDepth ri') (hp' : p' < 16)
    (eq : ownerAt ri ow d p t = ownerAt ri' ow' d' p' t') :
    ri = ri' ∧ ow = ow' ∧ d = d' ∧ p = p' ∧ t = t' := by
  unfold ownerAt at eq
  split at eq <;> split at eq <;>
    obtain ⟨hw, ht⟩ := address_injective eq <;>
    have hnat := congrArg BitVec.toNat hw <;>
    simp only [w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at hnat
  · have hriEq : ri = ri' := by omega
    exact ⟨hriEq, by omega, by subst hriEq; omega, by omega, ht⟩
  · omega
  · omega
  · have hdp : rowDepth ri ≤ 4 := by unfold rowDepth; split <;> decide
    have hdp' : rowDepth ri' ≤ 4 := by unfold rowDepth; split <;> decide
    exact ⟨by omega, by omega, by omega, by omega, ht⟩

open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem edgeAt_coords {ri ow d idx st ri' ow' d' idx' st' : Nat} {t t' : BitVec 64}
    (hri : ri < 12) (how : ow < 256) (hd : d < rowDepth ri) (hidx : idx < 16) (hst : st ≤ 32)
    (hri' : ri' < 12) (how' : ow' < 256) (hd' : d' < rowDepth ri') (hidx' : idx' < 16) (hst' : st' ≤ 32)
    (eq : edgeAt ri ow d idx st t = edgeAt ri' ow' d' idx' st' t') :
    ri = ri' ∧ ow = ow' ∧ d = d' ∧ idx = idx' ∧ st = st' ∧ t = t' := by
  unfold edgeAt at eq
  split at eq <;> split at eq
  · obtain ⟨h1, h2, h3, h4, h5⟩ := ownerAt_coords hri how (by omega) hidx hri' how' (by omega) hidx' eq
    exact ⟨h1, h2, by omega, h4, by omega, h5⟩
  · unfold ownerAt at eq; split at eq <;>
      (have hnat := congrArg BitVec.toNat (address_injective eq).1;
       simp only [w0BgsLeaf, w0BgsMerge, w0BgsEdge, BitVec.toNat_ofNat] at hnat; omega)
  · unfold ownerAt at eq; split at eq <;>
      (have hnat := congrArg BitVec.toNat (address_injective eq).1;
       simp only [w0BgsLeaf, w0BgsMerge, w0BgsEdge, BitVec.toNat_ofNat] at hnat; omega)
  · obtain ⟨hw, ht⟩ := address_injective eq
    have hnat := congrArg BitVec.toNat hw
    have hdp : rowDepth ri ≤ 4 := by unfold rowDepth; split <;> decide
    have hdp' : rowDepth ri' ≤ 4 := by unfold rowDepth; split <;> decide
    simp only [w0BgsEdge, BitVec.toNat_ofNat] at hnat
    exact ⟨by omega, by omega, by omega, by omega, by omega, ht⟩

private theorem bgsRoundLeaf_lt (d : HMsgDecoded) (ri : Fin 12) :
    bgsRoundLeaf d ri < 2 ^ rowDepth ri.val := by
  unfold bgsRoundLeaf rowDepth
  by_cases h11 : ri.val = 11
  · simp only [h11, ↓reduceDIte, ↓reduceIte]; exact d.edge11.isLt
  · simp only [h11, ↓reduceDIte, ↓reduceIte]; exact (d.edges11 ⟨ri.val, by omega⟩).isLt

private theorem bgsRoundLeaf_lt_16 (d : HMsgDecoded) (ri : Fin 12) : bgsRoundLeaf d ri < 16 :=
  (bgsRoundLeaf_lt d ri).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show rowDepth ri.val ≤ 4 by unfold rowDepth; split <;> decide))

open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem bgsOpens_guard_inv {d : HMsgDecoded} {ri ow lf st : Nat} {tree : BitVec 64}
    (hri : ri < 12) (how : ow < 256) (hlf : lf < 16) (hst : st ≤ 32)
    (mem : guardAt ri ow lf st tree ∈ bgsOpens d) :
    rowHasGuard ri = true ∧
      ∃ r : Fin 12, r.val = ri ∧ (bgsOwner d r).addr = ow ∧ bgsRoundLeaf d r = lf ∧
      bgsTree d = tree ∧
      rowCap ri (rowDepth ri) - bgsRoundDigits d r (rowDepth ri) ≤ st ∧
      st ≤ rowCap ri (rowDepth ri) := by
  rcases mem_bgsOpens_cases mem with ⟨lvl, _, p, _, eq⟩ | ⟨r, hown | ⟨hg, st', hlo, hhi, eq⟩ | ⟨k, _, hact | hsib⟩⟩
  · exfalso; unfold guardAt topAt ownerAt at eq
    split at eq <;> split at eq <;> try split at eq
    all_goals
      have h := congrArg BitVec.toNat (address_injective eq).1
      simp only [w0PrfBgs, w0BgsGuard, w0BgsTopMerge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h
      try split_ifs at h
      omega
  · exfalso; obtain ⟨k, _, eq⟩ := hown; unfold guardAt ownerAt at eq
    split at eq <;> split at eq
    all_goals
      have h := congrArg BitVec.toNat (address_injective eq).1
      simp only [w0PrfBgs, w0BgsGuard, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega
  · have hcap := rowCap_le_14 r.val (rowDepth r.val)
    obtain ⟨h1, h2, h3, h4, h5⟩ := guardAt_coords (by omega) how hlf hst
      (r.isLt.trans (by decide)) (bgsOwner d r).addr_lt (bgsRoundLeaf_lt_16 d r) (by omega) eq
    subst h1; subst h2; subst h3; subst h4; subst h5
    exact ⟨hg, r, rfl, rfl, rfl, rfl, hlo, hhi⟩
  · exfalso; obtain ⟨st', _, eq⟩ := hact; unfold guardAt edgeAt ownerAt at eq
    split at eq <;> split at eq <;> try split at eq
    all_goals
      have h := congrArg BitVec.toNat (address_injective eq).1
      simp only [w0PrfBgs, w0BgsGuard, w0BgsEdge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega
  · exfalso; obtain ⟨st', _, _, eq⟩ := hsib; unfold guardAt edgeAt ownerAt at eq
    split at eq <;> split at eq <;> try split at eq
    all_goals
      have h := congrArg BitVec.toNat (address_injective eq).1
      simp only [w0PrfBgs, w0BgsGuard, w0BgsEdge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega

open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem bgsOpens_owner_inv {d : HMsgDecoded} {ri ow dep p : Nat} {tree : BitVec 64}
    (hri : ri < 12) (how : ow < 256) (hdep : dep ≤ rowDepth ri) (hp : p < 16)
    (hneTop0 : ¬ (ri = 0 ∧ dep = 0))
    (mem : ownerAt ri ow dep p tree ∈ bgsOpens d) :
    ∃ r : Fin 12, r.val = ri ∧ (bgsOwner d r).addr = ow ∧ bgsTree d = tree ∧
      (p = bgsRoundLeaf d r / 2 ^ (rowDepth ri - dep) ∨
        (0 < dep ∧ p = (bgsRoundLeaf d r / 2 ^ (rowDepth ri - dep)) ^^^ 1 ∧
          rowCap ri (dep - 1) - bgsRoundDigits d r (dep - 1) = 0)) := by
  rcases mem_bgsOpens_cases mem with ⟨lvl, hlvl, q, hq, eq⟩ | ⟨r, hown | ⟨_, _, _, _, eq⟩ | ⟨k, hk, hact | hsib⟩⟩
  · exfalso
    unfold topAt at eq
    split at eq
    · next hl6 =>
      have h0ne : (0 : Nat) ≠ rowDepth 0 := by decide
      unfold ownerAt at eq
      rw [if_neg h0ne] at eq
      split at eq
      · have h := congrArg BitVec.toNat (address_injective eq).1
        simp only [w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega
      · have h := congrArg BitVec.toNat (address_injective eq).1
        simp only [w0BgsMerge, BitVec.toNat_ofNat] at h
        have hdp : rowDepth ri ≤ 4 := by unfold rowDepth; split <;> decide
        have : ri = 0 ∧ dep = 0 := by omega
        exact hneTop0 this
    · unfold ownerAt at eq; split at eq <;>
        (have h := congrArg BitVec.toNat (address_injective eq).1;
         simp only [w0BgsTopMerge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; split_ifs at h <;> omega)
  · obtain ⟨k, hk, eq⟩ := hown
    have hlf16 : bgsRoundLeaf d r / 2 ^ k < 16 := (Nat.div_le_self _ _).trans_lt (bgsRoundLeaf_lt_16 d r)
    obtain ⟨h1, h2, h3, h4, h5⟩ := ownerAt_coords hri how hdep hp
      r.isLt (bgsOwner d r).addr_lt (Nat.sub_le _ _) hlf16 eq
    subst h1; subst h2; subst h5
    have hkEq : k = rowDepth r.val - dep := by omega
    exact ⟨r, rfl, rfl, rfl, Or.inl (by rw [← hkEq, h4])⟩
  · exfalso; unfold ownerAt guardAt at eq
    split at eq <;> split at eq <;>
      (have h := congrArg BitVec.toNat (address_injective eq).1;
       simp only [w0PrfBgs, w0BgsGuard, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega)
  · obtain ⟨st, _, eq⟩ := hact
    unfold edgeAt at eq; split at eq
    · have hlf16 : bgsRoundLeaf d r / 2 ^ k < 16 := (Nat.div_le_self _ _).trans_lt (bgsRoundLeaf_lt_16 d r)
      obtain ⟨h1, h2, h3, h4, h5⟩ := ownerAt_coords hri how hdep hp
        r.isLt (bgsOwner d r).addr_lt (by omega) hlf16 eq
      subst h1; subst h2; subst h5
      have hkEq : k = rowDepth r.val - dep := by omega
      exact ⟨r, rfl, rfl, rfl, Or.inl (by rw [← hkEq, h4])⟩
    · exfalso; unfold ownerAt at eq; split at eq <;>
        (have h := congrArg BitVec.toNat (address_injective eq).1;
         simp only [w0BgsEdge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega)
  · obtain ⟨st, hlo, _, eq⟩ := hsib
    unfold edgeAt at eq; split at eq
    · next hst0 =>
      have hlf16 : (bgsRoundLeaf d r / 2 ^ k) ^^^ 1 < 16 := by
        have hlt := bgsRoundLeaf_lt d r
        have hs := sibling_lt_pow hlt hk
        have hrd4 : rowDepth r.val ≤ 4 := by unfold rowDepth; split <;> decide
        exact hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : rowDepth r.val - k ≤ 4))
      obtain ⟨h1, h2, h3, h4, h5⟩ := ownerAt_coords hri how hdep hp
        r.isLt (bgsOwner d r).addr_lt (by omega) hlf16 eq
      subst h1; subst h2; subst h5
      have hkEq : k = rowDepth r.val - dep := by omega
      have hdep1 : dep - 1 = rowDepth r.val - k - 1 := by omega
      rw [hst0] at hlo
      exact ⟨r, rfl, rfl, rfl, Or.inr ⟨by omega, by rw [← hkEq, h4], by rw [hdep1]; omega⟩⟩
    · exfalso; unfold ownerAt at eq; split at eq <;>
        (have h := congrArg BitVec.toNat (address_injective eq).1;
         simp only [w0BgsEdge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega)

open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem bgsOpens_edge_inv {d : HMsgDecoded} {ri ow dep idx st : Nat} {tree : BitVec 64}
    (hri : ri < 12) (how : ow < 256) (hdep : dep < rowDepth ri) (hidx : idx < 16) (hst : st ≤ 32)
    (mem : edgeAt ri ow dep idx st tree ∈ bgsOpens d) :
    ∃ r : Fin 12, r.val = ri ∧ (bgsOwner d r).addr = ow ∧ bgsTree d = tree ∧
      ((idx = bgsRoundLeaf d r / 2 ^ (rowDepth ri - 1 - dep) ∧ st ≤ rowCap ri dep) ∨
       (idx = (bgsRoundLeaf d r / 2 ^ (rowDepth ri - 1 - dep)) ^^^ 1 ∧
         rowCap ri dep - bgsRoundDigits d r dep ≤ st ∧ st ≤ rowCap ri dep)) := by
  by_cases hst0 : st = 0
  · subst hst0
    simp only [edgeAt, ↓reduceIte] at mem
    obtain ⟨r, hr, how', htr, hpos⟩ := bgsOpens_owner_inv hri how (by omega) hidx (by omega) mem
    have hpos_cap := rowCap_pos hri hdep
    refine ⟨r, hr, how', htr, ?_⟩
    rcases hpos with hact | ⟨_, hsib, hzero⟩
    · left; refine ⟨?_, Nat.zero_le _⟩
      simpa only [show rowDepth ri - (dep + 1) = rowDepth ri - 1 - dep by omega] using hact
    · right
      have hzero' : rowCap ri dep - bgsRoundDigits d r dep = 0 := by simpa only [Nat.add_sub_cancel] using hzero
      refine ⟨?_, by omega, Nat.zero_le _⟩
      simpa only [show rowDepth ri - (dep + 1) = rowDepth ri - 1 - dep by omega] using hsib
  · rcases mem_bgsOpens_cases mem with ⟨lvl, _, p, _, eq⟩ | ⟨r, hown | ⟨_, _, _, _, eq⟩ | ⟨k, hk, hact | hsib⟩⟩
    · exfalso; unfold edgeAt topAt ownerAt at eq
      rw [if_neg hst0] at eq
      split at eq <;> try split at eq
      all_goals
        have h := congrArg BitVec.toNat (address_injective eq).1
        simp only [w0BgsEdge, w0BgsTopMerge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h
        try split_ifs at h
        omega
    · exfalso; obtain ⟨k, _, eq⟩ := hown; unfold edgeAt ownerAt at eq
      rw [if_neg hst0] at eq; split at eq <;>
        (have h := congrArg BitVec.toNat (address_injective eq).1;
         simp only [w0BgsEdge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega)
    · exfalso; unfold edgeAt guardAt at eq
      rw [if_neg hst0] at eq; split at eq <;>
        (have h := congrArg BitVec.toNat (address_injective eq).1;
         simp only [w0BgsEdge, w0PrfBgs, w0BgsGuard, BitVec.toNat_ofNat] at h; omega)
    · obtain ⟨st', hst', eq⟩ := hact
      have hcap := rowCap_le_14 r.val (rowDepth r.val - k - 1)
      have hlf16 : bgsRoundLeaf d r / 2 ^ k < 16 := (Nat.div_le_self _ _).trans_lt (bgsRoundLeaf_lt_16 d r)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := edgeAt_coords hri how hdep hidx hst
        r.isLt (bgsOwner d r).addr_lt (by omega) hlf16 (by omega) eq
      subst h1; subst h2; subst h5; subst h6
      have hkEq : k = rowDepth r.val - 1 - dep := by omega
      exact ⟨r, rfl, rfl, rfl, Or.inl ⟨by rw [← hkEq, h4], h3 ▸ hst'⟩⟩
    · obtain ⟨st', hlo, hhi, eq⟩ := hsib
      have hcap := rowCap_le_14 r.val (rowDepth r.val - k - 1)
      have hlf16 : (bgsRoundLeaf d r / 2 ^ k) ^^^ 1 < 16 := by
        have hs := sibling_lt_pow (bgsRoundLeaf_lt d r) hk
        have hrd4 : rowDepth r.val ≤ 4 := by unfold rowDepth; split <;> decide
        exact hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : rowDepth r.val - k ≤ 4))
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := edgeAt_coords hri how hdep hidx hst
        r.isLt (bgsOwner d r).addr_lt (by omega) hlf16 (by omega) eq
      subst h1; subst h2; subst h5; subst h6
      have hkEq : k = rowDepth r.val - 1 - dep := by omega
      exact ⟨r, rfl, rfl, rfl, Or.inr ⟨by rw [← hkEq, h4], h3 ▸ hlo, h3 ▸ hhi⟩⟩

/-! ### `BgsAllowed` Inversion & Closure Under `decode` -/

open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem bgsAllowed_guard_inv {hist : List HMsgDecoded} {ri ow lf st : Nat} {tree : BitVec 64}
    (h : BgsAllowed hist (guardAt ri ow lf st tree)) :
    ∃ d ∈ hist, guardAt ri ow lf st tree ∈ bgsOpens d := by
  rcases h with ⟨d, _, lvl, _, p, _, eq⟩ | ⟨d, hd, hmem⟩ | ⟨_, _, _, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, eq, _⟩
  · exfalso; unfold guardAt topAt ownerAt at eq
    split at eq <;> split at eq <;> try split at eq
    all_goals
      have h := congrArg BitVec.toNat (address_injective eq).1
      simp only [w0PrfBgs, w0BgsGuard, w0BgsTopMerge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h
      try split_ifs at h
      omega
  · exact ⟨d, hd, hmem⟩
  · exfalso; unfold guardAt ownerAt at eq
    split at eq <;> split at eq
    all_goals
      have h := congrArg BitVec.toNat (address_injective eq).1
      simp only [w0PrfBgs, w0BgsGuard, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega
  · exfalso; unfold guardAt edgeAt ownerAt at eq
    split at eq <;> split at eq <;> try split at eq
    all_goals
      have h := congrArg BitVec.toNat (address_injective eq).1
      simp only [w0PrfBgs, w0BgsGuard, w0BgsEdge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega

open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem bgsAllowed_owner0_inv {hist : List HMsgDecoded} {ri ow : Nat} {tree : BitVec 64}
    (hri : 1 ≤ ri ∧ ri < 12) (how : ow < 256)
    (h : BgsAllowed hist (ownerAt ri ow 0 0 tree)) :
    ∃ pos : Position, tree = BitVec.ofNat 64 pos.val ∧
      KnownList hist pos ⟨ri, by unfold BGS_ROUNDS; omega⟩ (ownerOfNat ow) := by
  rcases h with ⟨d, _, lvl, _, p, _, eq⟩ | ⟨d, hd, hmem⟩ |
      ⟨pos, r', hne5, u, dep, p, hdep, hp, eq, hall⟩ | ⟨_, _, _, _, _, _, _, _, _, _, eq, _⟩
  · exfalso; unfold topAt at eq; split at eq
    · unfold ownerAt at eq; split at eq <;> split at eq
      all_goals
        have h := congrArg BitVec.toNat (address_injective eq).1
        simp only [w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega
    · unfold ownerAt at eq; split at eq <;>
        (have h := congrArg BitVec.toNat (address_injective eq).1;
         simp only [w0BgsTopMerge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; split_ifs at h <;> omega)
  · obtain ⟨r, hr, how', htr, _⟩ := bgsOpens_owner_inv hri.2 how (Nat.zero_le _) (by decide) (by omega) hmem
    refine ⟨d.pos, htr.symm, ?_⟩
    have hrEq : r = ⟨ri, hri.2⟩ := Fin.ext hr
    subst hrEq
    have hu : bgsOwner d ⟨ri, hri.2⟩ = ownerOfNat ow := Owner.addr_injective (how'.trans (ownerOfNat_addr how).symm)
    rw [← hu]
    exact knownList_of_hist hd ⟨ri, hri.2⟩
  · have hdp' : rowDepth r'.val = 4 := by unfold rowDepth; rw [if_neg (by have := r'.isLt; omega)]
    have hp16 : p < 16 := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hdep)
    obtain ⟨h1, h2, h3, h4, h5⟩ := ownerAt_coords hri.2 how (Nat.zero_le _) (by decide)
      (r'.isLt.trans (by decide)) u.addr_lt (by rw [hdp']; exact hdep) hp16 eq
    subst h1; subst h3; subst h4; subst h5
    have hu : u = ownerOfNat ow := Owner.addr_injective (h2.symm.trans (ownerOfNat_addr how).symm)
    subst hu
    refine ⟨pos, rfl, knownList_of_all_children hne5 _ fun y => ?_⟩
    exact hall y (by have := y.isLt; simp only [Nat.sub_zero]; omega)
  · exfalso
    have h0ne : (0 : Nat) ≠ rowDepth ri := (rowDepth_pos ri).ne
    unfold ownerAt at eq
    rw [if_neg h0ne] at eq
    unfold edgeAt at eq; split at eq
    · unfold ownerAt at eq; split at eq
      · have h := congrArg BitVec.toNat (address_injective eq).1
        simp only [w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega
      · have h := congrArg BitVec.toNat (address_injective eq).1
        simp only [w0BgsMerge, BitVec.toNat_ofNat] at h
        omega
    · have h := congrArg BitVec.toNat (address_injective eq).1
      simp only [w0BgsEdge, w0BgsMerge, BitVec.toNat_ofNat] at h; omega

open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem bgsAllowed_edge_inv {hist : List HMsgDecoded} {ri ow dep idx st : Nat} {tree : BitVec 64}
    (hri : ri < 12) (how : ow < 256) (hdep : dep < rowDepth ri) (hidx : idx < 2 ^ (dep + 1)) (hst : st ≤ 32)
    (h : BgsAllowed hist (edgeAt ri ow dep idx st tree)) :
    (∃ d ∈ hist, edgeAt ri ow dep idx st tree ∈ bgsOpens d) ∨
    (∃ pos : Position, ∃ hri11 : ri < 11, ri ≠ 5 ∧ tree = BitVec.ofNat 64 pos.val ∧
      ∀ x : Fin 16, x.val / 2 ^ (3 - dep) = idx →
        KnownList hist pos ⟨ri + 1, by unfold BGS_ROUNDS; omega⟩ ((ownerOfNat ow).shift x)) := by
  have hdp : rowDepth ri ≤ 4 := by unfold rowDepth; split <;> decide
  have hidx16 : idx < 16 := hidx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : dep + 1 ≤ 4))
  rcases h with ⟨d, _, lvl, _, p, _, eq⟩ | ⟨d, hd, hmem⟩ |
      ⟨pos, r', hne5, u, dep', p, hdep', hp, eq, hall⟩ |
      ⟨pos, r', hne5, u, dep', idx', st', hdep', hidx', hst', eq, hall⟩
  · exfalso
    unfold topAt at eq; split at eq
    · have h0ne : (0 : Nat) ≠ rowDepth 0 := by decide
      unfold ownerAt at eq; rw [if_neg h0ne] at eq
      unfold edgeAt at eq; split at eq
      · unfold ownerAt at eq; split at eq
        · have h := congrArg BitVec.toNat (address_injective eq).1
          simp only [w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega
        · have h := congrArg BitVec.toNat (address_injective eq).1
          simp only [w0BgsMerge, BitVec.toNat_ofNat] at h; omega
      · have h := congrArg BitVec.toNat (address_injective eq).1
        simp only [w0BgsEdge, w0BgsMerge, BitVec.toNat_ofNat] at h; omega
    · generalize (if lvl = 4 then 5 else lvl) = wlvl at eq
      unfold edgeAt ownerAt at eq; split at eq
      · split at eq <;>
          (have h := congrArg BitVec.toNat (address_injective eq).1;
           simp only [w0BgsTopMerge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega)
      · have h := congrArg BitVec.toNat (address_injective eq).1
        simp only [w0BgsTopMerge, w0BgsEdge, BitVec.toNat_ofNat] at h; omega
  · exact Or.inl ⟨d, hd, hmem⟩
  · right
    unfold edgeAt at eq; split at eq
    · have hdp' : rowDepth r'.val = 4 := by unfold rowDepth; rw [if_neg (by have := r'.isLt; omega)]
      have hp16 : p < 16 := hp.trans_le (Nat.pow_le_pow_right (by decide) hdep')
      obtain ⟨h1, h2, h3, h4, h5⟩ := ownerAt_coords hri how (by omega) hidx16
        (r'.isLt.trans (by decide)) u.addr_lt (by rw [hdp']; exact hdep') hp16 eq
      have hu : u = ownerOfNat ow := Owner.addr_injective (h2.symm.trans (ownerOfNat_addr how).symm)
      subst hu; subst h1; subst h5
      refine ⟨pos, r'.isLt, hne5, rfl, fun x hx => hall x ?_⟩
      rw [← h3, ← h4]; simpa only [show 4 - (dep + 1) = 3 - dep by omega] using hx
    · exfalso; unfold ownerAt at eq; split at eq <;>
        (have h := congrArg BitVec.toNat (address_injective eq).1;
         simp only [w0BgsEdge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega)
  · right
    have hdp' : rowDepth r'.val = 4 := by unfold rowDepth; rw [if_neg (by have := r'.isLt; omega)]
    have hidx16' : idx' < 16 := hidx'.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : dep' + 1 ≤ 4))
    have hcap' := rowCap_le_14 r'.val dep'
    obtain ⟨h1, h2, h3, h4, _, h6⟩ := edgeAt_coords hri how hdep hidx16 hst
      (r'.isLt.trans (by decide)) u.addr_lt (by rw [hdp']; exact hdep') hidx16' (by omega) eq
    have hu : u = ownerOfNat ow := Owner.addr_injective (h2.symm.trans (ownerOfNat_addr how).symm)
    subst hu; subst h1; subst h3; subst h4; subst h6
    exact ⟨pos, r'.isLt, hne5, rfl, hall⟩

open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem bgsAllowed_top_inv {hist : List HMsgDecoded} {lvl p : Nat} {tree : BitVec 64}
    (_hlvl : 1 ≤ lvl ∧ lvl ≤ 5) (_hp : p < 2 ^ lvl)
    (h : BgsAllowed hist (topAt lvl p tree)) :
    ∃ d ∈ hist, bgsTree d = tree := by
  rcases h with ⟨d, hd, lvl', hlvl', p', hp', eq⟩ | ⟨d, hd, hmem⟩ |
      ⟨pos, r', hne5, u, dep, q, hdep, hq, eq, hall⟩ | ⟨_, _, _, _, _, _, _, _, _, _, eq, _⟩
  · refine ⟨d, hd, ?_⟩
    have ht := congrArg (fun a : Address => a.extractLsb' 64 64) eq
    have ht1 : ∀ l q t, (topAt l q t).extractLsb' 64 64 = t := fun l q t => by
      unfold topAt; split
      · unfold ownerAt; split <;> exact addr_tree_eq _ _
      · exact addr_tree_eq _ _
    rw [ht1, ht1] at ht; exact ht.symm
  · exact ⟨d, hd, (bgsOpens_tree_and_header d hmem).1.symm.trans (by
      unfold topAt
      split
      · unfold ownerAt; split <;> exact addr_tree_eq _ _
      · exact addr_tree_eq _ _)⟩
  · obtain ⟨d, hd, hpos⟩ := knownList_has_hist (hall ⟨0, by decide⟩ (by
      have h0 : dep = 0 := by
        unfold topAt at eq; split at eq
        · have h0ne : (0 : Nat) ≠ rowDepth 0 := by decide
          unfold ownerAt at eq; rw [if_neg h0ne] at eq
          split at eq
          · have h := congrArg BitVec.toNat (address_injective eq).1
            simp only [w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega
          · have h := congrArg BitVec.toNat (address_injective eq).1
            simp only [w0BgsMerge, BitVec.toNat_ofNat] at h; omega
        · generalize (if lvl = 4 then 5 else lvl) = wlvl at eq
          unfold ownerAt at eq; split at eq <;>
            (have h := congrArg BitVec.toNat (address_injective eq).1;
             simp only [w0BgsTopMerge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega)
      subst h0; simp at hq ⊢; omega))
    refine ⟨d, hd, ?_⟩
    unfold bgsTree; rw [hpos]
    have ht := congrArg (fun a : Address => a.extractLsb' 64 64) eq
    have ht1 : (topAt lvl p tree).extractLsb' 64 64 = tree := by
      unfold topAt; split
      · unfold ownerAt; split <;> exact addr_tree_eq _ _
      · exact addr_tree_eq _ _
    have ht2 : (ownerAt r'.val u.addr dep q (BitVec.ofNat 64 pos.val)).extractLsb' 64 64 =
        BitVec.ofNat 64 pos.val := by
      unfold ownerAt; split <;> exact addr_tree_eq _ _
    rw [ht1, ht2] at ht; exact ht.symm
  · exfalso
    unfold topAt at eq; split at eq
    · have h0ne : (0 : Nat) ≠ rowDepth 0 := by decide
      unfold ownerAt at eq; rw [if_neg h0ne] at eq
      unfold edgeAt at eq; split at eq
      · unfold ownerAt at eq; split at eq
        · have h := congrArg BitVec.toNat (address_injective eq).1
          simp only [w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega
        · have h := congrArg BitVec.toNat (address_injective eq).1
          simp only [w0BgsMerge, BitVec.toNat_ofNat] at h; omega
      · have h := congrArg BitVec.toNat (address_injective eq).1
        simp only [w0BgsEdge, w0BgsMerge, BitVec.toNat_ofNat] at h; omega
    · generalize (if lvl = 4 then 5 else lvl) = wlvl at eq
      unfold edgeAt ownerAt at eq; split at eq
      · split at eq <;>
          (have h := congrArg BitVec.toNat (address_injective eq).1;
           simp only [w0BgsTopMerge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at h; omega)
      · have h := congrArg BitVec.toNat (address_injective eq).1
        simp only [w0BgsTopMerge, w0BgsEdge, BitVec.toNat_ofNat] at h; omega

theorem bgsAllowed_isBgsHeader {hist : List HMsgDecoded} {a : Address} (h : BgsAllowed hist a) :
    IsBgsHeader a := by
  rcases h with ⟨d, _, lvl, _, p, _, rfl⟩ | ⟨d, _, hmem⟩ |
      ⟨_, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩
  · unfold topAt; split
    · unfold ownerAt; split <;>
        (unfold IsBgsHeader; simp only [field_at, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat]; omega)
    · unfold IsBgsHeader; simp only [field_at, w0BgsTopMerge, BitVec.toNat_ofNat]; split_ifs <;> omega
  · exact (bgsOpens_tree_and_header d hmem).2
  · unfold ownerAt; split <;>
      (unfold IsBgsHeader; simp only [field_at, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat]; omega)
  · unfold edgeAt; split
    · unfold ownerAt; split <;>
        (unfold IsBgsHeader; simp only [field_at, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat]; omega)
    · unfold IsBgsHeader; simp only [field_at, w0BgsEdge, BitVec.toNat_ofNat]; omega

private theorem bgsOpens_mem_owner {d : HMsgDecoded} {r : Fin 12} {dep : Nat} (hdep : dep ≤ rowDepth r.val) :
    ownerAt r.val (bgsOwner d r).addr dep (bgsRoundLeaf d r / 2 ^ (rowDepth r.val - dep)) (bgsTree d) ∈
      bgsOpens d := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨r, List.mem_finRange r, ?_⟩
  have h := mem_bgsOwnerOpens_owner (tree := bgsTree d) (ri := r.val) (ow := (bgsOwner d r).addr)
    (lf := bgsRoundLeaf d r) (depth := rowDepth r.val) (steps := bgsRoundDigits d r)
    (k := rowDepth r.val - dep) (Nat.sub_le _ _)
  rwa [Nat.sub_sub_self hdep] at h

private theorem bgsOpens_mem_active {d : HMsgDecoded} {r : Fin 12} {dep st : Nat}
    (hdep : dep < rowDepth r.val) (hst : st ≤ rowCap r.val dep) :
    edgeAt r.val (bgsOwner d r).addr dep (bgsRoundLeaf d r / 2 ^ (rowDepth r.val - 1 - dep)) st (bgsTree d) ∈
      bgsOpens d := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨r, List.mem_finRange r, ?_⟩
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨rowDepth r.val - 1 - dep, List.mem_range.mpr (by omega), ?_⟩
  have hd : rowDepth r.val - (rowDepth r.val - 1 - dep) - 1 = dep := by omega
  apply List.mem_append_left
  simp only [hd]
  exact List.mem_map.mpr ⟨st, List.mem_range.mpr (by omega), rfl⟩

private theorem bgsOpens_mem_sib {d : HMsgDecoded} {r : Fin 12} {dep st : Nat}
    (hdep : dep < rowDepth r.val)
    (hlo : rowCap r.val dep - bgsRoundDigits d r dep ≤ st) (hhi : st ≤ rowCap r.val dep) :
    edgeAt r.val (bgsOwner d r).addr dep ((bgsRoundLeaf d r / 2 ^ (rowDepth r.val - 1 - dep)) ^^^ 1) st (bgsTree d) ∈
      bgsOpens d := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨r, List.mem_finRange r, mem_bgsOwnerOpens_sib hdep hlo hhi⟩

private theorem bgsOpens_mem_guard {d : HMsgDecoded} {r : Fin 12} {st : Nat}
    (hg : rowHasGuard r.val = true)
    (hlo : rowCap r.val (rowDepth r.val) - bgsRoundDigits d r (rowDepth r.val) ≤ st)
    (hhi : st ≤ rowCap r.val (rowDepth r.val)) :
    guardAt r.val (bgsOwner d r).addr (bgsRoundLeaf d r) st (bgsTree d) ∈ bgsOpens d := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨r, List.mem_finRange r, mem_bgsOwnerOpens_guard hg hlo hhi⟩

open private decodeFrame_some publicLayout layoutAt Layout.arity Layout.frame Layout.parent
  Layout.serialize Format.Payload Format.read slot
  from ShrincsGolfCandidate.F5_2871.SecBlindGame in
open private xor_one_div_two from ShrincsGolfCandidate.F5_2871.Extraction in
theorem bgsAllowed_closed (hist : List HMsgDecoded) (q : Query) (f : Frame Address)
    (decoded : decode q = some f) (valid : BgsSiteBound f.site)
    (allIn : ∀ p ∈ f.inputs, BgsAllowed hist p.1) :
    BgsAllowed hist f.site := by
  obtain ⟨lay, layout, serialized, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
  change BgsSiteBound (address (word0Of q) (queryTree q)) at valid
  have hpub : tagOf q = 0 := (decoded_public decoded).1
  have h08 : headerField (address (word0Of q) (queryTree q)) 0 8 = 4 * kindOf q := by
    simp only [field_at]
    have htag : (word0Of q).toNat % 4 = 0 := hpub
    change (word0Of q).toNat / 1 % 256 = 4 * ((word0Of q).toNat / 4 % 64)
    omega
  have hslot (s w : Nat) : headerField (address (word0Of q) (queryTree q)) s w = slot q s w := by
    simp only [field_at, slot]
  have slots (s w : Nat) : slot q s w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hmem (i : Fin (Layout.arity lay)) : BgsAllowed hist (Layout.parent lay i) :=
    allIn _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  rcases kindOf_decoded_bgs hpub (by rw [layout]; rfl) with hk | hk | hk | hk | hk | hk | hk | hk
  · -- kind = 1: BGS guard chain step
    simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte,
      Option.some.injEq] at layout
    subst layout
    have hpar := hmem ⟨0, Nat.zero_lt_one⟩; dsimp only [Layout.parent] at hpar
    have hb := valid.1 (by rw [h08, hk])
    rw [hslot 8 4, hslot 24 5] at hb
    obtain ⟨d, hd, hopen⟩ := bgsAllowed_guard_inv hpar
    obtain ⟨hg, r, hr, how, hlf, htr, hlo, _⟩ := bgsOpens_guard_inv hb.1 (slots 12 8) (slots 20 4)
      (Nat.le_of_lt (slots 24 5)) hopen
    have header : word0Of q = w0BgsGuard (slot q 8 4) (slot q 12 8) (slot q 20 4) (slot q 24 5) :=
      (congrArg word0Of serialized).trans (word0Of_qBlock1 ..)
    change BgsAllowed hist (address (word0Of q) (queryTree q))
    rw [header, ← htr, ← hr, ← how, ← hlf]
    refine Or.inr (Or.inl ⟨d, hd, ?_⟩)
    simpa only [guardAt, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel] using
      bgsOpens_mem_guard (d := d) (r := r) (st := slot q 24 5 + 1) (hr.symm ▸ hg)
        (hr.symm ▸ Nat.le_succ_of_le hlo) (hr.symm ▸ hb.2)
  · -- kind = 2: BGS leaf (guarded rounds 5, 11 vs guardless rounds)
    simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    by_cases h5 : slot q 8 4 = 5
    · simp only [h5, ↓reduceIte, Option.some.injEq] at layout
      subst layout
      have hpar := hmem ⟨0, Nat.zero_lt_two⟩; dsimp only [Layout.parent] at hpar
      simp only [↓reduceIte] at hpar
      obtain ⟨d, hd, hopen⟩ := bgsAllowed_guard_inv hpar
      obtain ⟨_, r, hr, how, hlf, htr, _, _⟩ := bgsOpens_guard_inv (by decide) (slots 12 8) (slots 20 4) (by decide) hopen
      have header : word0Of q = w0BgsLeaf 5 (slot q 12 8) (slot q 20 4) :=
        (congrArg word0Of serialized).trans (word0Of_qBlock1 ..)
      change BgsAllowed hist (address (word0Of q) (queryTree q))
      rw [header, ← htr, ← hr, ← how, ← hlf]
      refine Or.inr (Or.inl ⟨d, hd, ?_⟩)
      have hmem0 := bgsOpens_mem_owner (d := d) (r := r) (dep := rowDepth r.val) le_rfl
      simpa only [ownerAt, ↓reduceIte, Nat.sub_self, pow_zero, Nat.div_one] using hmem0
    · by_cases h11 : slot q 8 4 = 11
      · simp only [h11, show (11 : Nat) ≠ 5 by decide, ↓reduceIte, Option.some.injEq] at layout
        subst layout
        have hpar := hmem ⟨0, Nat.zero_lt_one⟩; dsimp only [Layout.parent] at hpar
        obtain ⟨d, hd, hopen⟩ := bgsAllowed_guard_inv hpar
        obtain ⟨_, r, hr, how, hlf, htr, _, _⟩ := bgsOpens_guard_inv (by decide) (slots 12 8) (slots 20 4) (by decide) hopen
        have header : word0Of q = w0BgsLeaf 11 (slot q 12 8) (slot q 20 4) :=
          (congrArg word0Of serialized).trans (word0Of_qBlock1 ..)
        change BgsAllowed hist (address (word0Of q) (queryTree q))
        rw [header, ← htr, ← hr, ← how, ← hlf]
        refine Or.inr (Or.inl ⟨d, hd, ?_⟩)
        have hmem0 := bgsOpens_mem_owner (d := d) (r := r) (dep := rowDepth r.val) le_rfl
        simpa only [ownerAt, ↓reduceIte, Nat.sub_self, pow_zero, Nat.div_one] using hmem0
      · by_cases hlt : slot q 8 4 < 11
        · simp only [h5, h11, hlt, ↓reduceIte, Option.some.injEq] at layout
          subst layout
          have hpar := hmem ⟨0, Nat.zero_lt_one⟩; dsimp only [Layout.parent] at hpar
          have how' : (slot q 12 8 % 16) * 16 + slot q 20 4 < 256 := by
            have := slots 20 4; omega
          obtain ⟨pos, htr, hkn⟩ := bgsAllowed_owner0_inv ⟨by omega, by omega⟩ how' hpar
          have header : word0Of q = w0BgsLeaf (slot q 8 4) (slot q 12 8) (slot q 20 4) :=
            (congrArg word0Of serialized).trans (word0Of_qBlock1 ..)
          change BgsAllowed hist (address (word0Of q) (queryTree q))
          rw [header, htr]
          refine Or.inr (Or.inr (Or.inl ⟨pos, ⟨slot q 8 4, hlt⟩, h5, ownerOfNat (slot q 12 8), 4,
            slot q 20 4, le_rfl, slots 20 4, ?_, ?_⟩))
          · simp only [ownerAt, rowDepth, h11, ↓reduceIte, ownerOfNat_addr (slots 12 8)]
          · intro x hx
            simp only [Nat.sub_self, pow_zero, Nat.div_one] at hx
            have hxeq : x = ⟨slot q 20 4, slots 20 4⟩ := Fin.ext hx
            rw [hxeq]
            have hsh : (ownerOfNat (slot q 12 8)).shift ⟨slot q 20 4, slots 20 4⟩ =
                ownerOfNat ((slot q 12 8 % 16) * 16 + slot q 20 4) :=
              Owner.addr_injective ((ownerOfNat_shift_addr (slots 12 8) (slots 20 4)).trans
                (ownerOfNat_addr how').symm)
            rw [hsh]; exact hkn
        · simp only [h5, h11, hlt, ↓reduceIte, reduceCtorEq] at layout
  · -- kind = 3: BGS edge chain step
    simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte,
      Option.some.injEq] at layout
    subst layout
    have hpar := hmem ⟨0, Nat.zero_lt_one⟩; dsimp only [Layout.parent] at hpar
    have hb := valid.2.1 (by rw [h08, hk])
    rw [hslot 8 4, hslot 20 3, hslot 23 5, hslot 28 5] at hb
    have hdp : rowDepth (slot q 8 4) ≤ 4 := by unfold rowDepth; split <;> decide
    have hidx16 : slot q 23 5 < 16 := hb.2.2.1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : slot q 20 3 + 1 ≤ 4))
    have header : word0Of q = w0BgsEdge (slot q 8 4) (slot q 12 8) (slot q 20 3) (slot q 23 5) (slot q 28 5) :=
      (congrArg word0Of serialized).trans (word0Of_qBlock1 ..)
    change BgsAllowed hist (address (word0Of q) (queryTree q))
    rw [header]
    rcases bgsAllowed_edge_inv hb.1 (slots 12 8) hb.2.1 hb.2.2.1 (Nat.le_of_lt (slots 28 5)) hpar with
        ⟨d, hd, hopen⟩ | ⟨pos, hlt11, hne5, htr, hall⟩
    · obtain ⟨r, hr, how, htr, hcase⟩ := bgsOpens_edge_inv hb.1 (slots 12 8) hb.2.1 hidx16
        (Nat.le_of_lt (slots 28 5)) hopen
      rcases hcase with ⟨hidxEq, _⟩ | ⟨hidxEq, hlo, _⟩
      · rw [hidxEq, ← htr, ← hr, ← how]
        refine Or.inr (Or.inl ⟨d, hd, ?_⟩)
        simpa only [edgeAt, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel] using
          bgsOpens_mem_active (d := d) (r := r) (dep := slot q 20 3) (st := slot q 28 5 + 1)
            (hr.symm ▸ hb.2.1) (hr.symm ▸ hb.2.2.2)
      · rw [hidxEq, ← htr, ← hr, ← how]
        refine Or.inr (Or.inl ⟨d, hd, ?_⟩)
        simpa only [edgeAt, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel] using
          bgsOpens_mem_sib (d := d) (r := r) (dep := slot q 20 3) (st := slot q 28 5 + 1)
            (hr.symm ▸ hb.2.1) (hr.symm ▸ Nat.le_succ_of_le hlo) (hr.symm ▸ hb.2.2.2)
    · rw [htr]
      have hdp4 : rowDepth (slot q 8 4) = 4 := by unfold rowDepth; rw [if_neg (by omega)]
      refine Or.inr (Or.inr (Or.inr ⟨pos, ⟨slot q 8 4, hlt11⟩, hne5, ownerOfNat (slot q 12 8),
        slot q 20 3, slot q 23 5, slot q 28 5 + 1, by rw [← hdp4]; exact hb.2.1, hb.2.2.1,
        hb.2.2.2, ?_, hall⟩))
      simp only [edgeAt, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, ownerOfNat_addr (slots 12 8)]
  · -- kind = 4: BGS merge (uses BOTH inputs for guardless closure!)
    simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · injection layout with h; subst h
      have hpar0 := hmem ⟨0, Nat.zero_lt_two⟩; dsimp only [Layout.parent] at hpar0
      have hpar1 := hmem ⟨1, Nat.one_lt_two⟩; dsimp only [Layout.parent] at hpar1
      have hb := valid.2.2 (by rw [h08, hk])
      rw [hslot 8 4, hslot 20 3, hslot 23 4] at hb
      have hdp : rowDepth (slot q 8 4) ≤ 4 := by unfold rowDepth; split <;> decide
      have hcap := rowCap_le_14 (slot q 8 4) (slot q 20 3)
      have hidx0 : 2 * slot q 23 4 + 0 < 2 ^ (slot q 20 3 + 1) := by rw [pow_succ]; omega
      have hidx1 : 2 * slot q 23 4 + 1 < 2 ^ (slot q 20 3 + 1) := by rw [pow_succ]; omega
      have header : word0Of q = w0BgsMerge (slot q 8 4) (slot q 12 8) (slot q 20 3) (slot q 23 4) :=
        (congrArg word0Of serialized).trans (word0Of_qBlock1 ..)
      change BgsAllowed hist (address (word0Of q) (queryTree q))
      rw [header]
      have ofOpened (i : Nat) (hi : i < 2) (hopen : ∃ d ∈ hist,
          edgeAt (slot q 8 4) (slot q 12 8) (slot q 20 3) (2 * slot q 23 4 + i)
            (rowCap (slot q 8 4) (slot q 20 3)) (queryTree q) ∈ bgsOpens d) :
          BgsAllowed hist (address (w0BgsMerge (slot q 8 4) (slot q 12 8) (slot q 20 3) (slot q 23 4)) (queryTree q)) := by
        obtain ⟨d, hd, hm⟩ := hopen
        have hidx16 : 2 * slot q 23 4 + i < 16 := by
          have : 2 * slot q 23 4 + i < 2 ^ (slot q 20 3 + 1) := by rw [pow_succ]; omega
          exact this.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : slot q 20 3 + 1 ≤ 4))
        obtain ⟨r, hr, how, htr, hcase⟩ := bgsOpens_edge_inv hb.1 (slots 12 8) hb.2.1 hidx16 (by omega) hm
        have hrd : rowDepth r.val = rowDepth (slot q 8 4) := congrArg rowDepth hr
        have hpEq : slot q 23 4 = bgsRoundLeaf d r / 2 ^ (rowDepth r.val - slot q 20 3) := by
          have hdiv2 (x : Nat) : x / 2 ^ (rowDepth r.val - 1 - slot q 20 3) / 2 =
              x / 2 ^ (rowDepth r.val - slot q 20 3) := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ]
            congr 2; omega
          rcases hcase with ⟨hidxEq, _⟩ | ⟨hidxEq, _, _⟩
          · have h1 := congrArg (· / 2) hidxEq
            have h2 : (2 * slot q 23 4 + i) / 2 = slot q 23 4 := by omega
            rw [h2, ← hrd, hdiv2] at h1; exact h1
          · have h1 := congrArg (· / 2) hidxEq
            have h2 : (2 * slot q 23 4 + i) / 2 = slot q 23 4 := by omega
            rw [h2, xor_one_div_two, ← hrd, hdiv2] at h1; exact h1
        rw [← htr, ← hr, ← how, hpEq]
        refine Or.inr (Or.inl ⟨d, hd, ?_⟩)
        have hltD : slot q 20 3 < rowDepth r.val := by rw [hrd]; exact hb.2.1
        have hm' := bgsOpens_mem_owner (d := d) (r := r) (dep := slot q 20 3) (Nat.le_of_lt hltD)
        simpa only [ownerAt, show slot q 20 3 ≠ rowDepth r.val by omega, ↓reduceIte] using hm'
      rcases bgsAllowed_edge_inv hb.1 (slots 12 8) hb.2.1 hidx0 (by omega) hpar0 with ho0 | ⟨pos0, hlt11, hne5, htr0, hall0⟩
      · exact ofOpened 0 (by decide) ho0
      · rcases bgsAllowed_edge_inv hb.1 (slots 12 8) hb.2.1 hidx1 (by omega) hpar1 with ho1 | ⟨pos1, _, _, htr1, hall1⟩
        · exact ofOpened 1 (by decide) ho1
        · have hposEq : pos0 = pos1 := bgsTree_injective (htr0.symm.trans htr1)
          subst hposEq
          rw [htr0]
          have hdp4 : rowDepth (slot q 8 4) = 4 := by unfold rowDepth; rw [if_neg (by omega)]
          refine Or.inr (Or.inr (Or.inl ⟨pos0, ⟨slot q 8 4, hlt11⟩, hne5, ownerOfNat (slot q 12 8),
            slot q 20 3, slot q 23 4, by omega, hb.2.2, ?_, ?_⟩))
          · simp only [ownerAt, show slot q 20 3 ≠ rowDepth (slot q 8 4) by omega, ↓reduceIte,
              ownerOfNat_addr (slots 12 8)]
          · intro x hx
            have hpow : 2 ^ (4 - slot q 20 3) = 2 ^ (3 - slot q 20 3) * 2 := by
              rw [← pow_succ]; congr 1; omega
            rw [hpow, ← Nat.div_div_eq_div_mul] at hx
            have hcases : x.val / 2 ^ (3 - slot q 20 3) = 2 * slot q 23 4 + 0 ∨
                x.val / 2 ^ (3 - slot q 20 3) = 2 * slot q 23 4 + 1 := by omega
            rcases hcases with h0 | h1
            · exact hall0 x h0
            · exact hall1 x h1
    · cases layout
  · -- kind = 5: BGS top-tree merge
    simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · rename_i h5p
      injection layout with h; subst h
      have hpar := hmem ⟨0, Nat.zero_lt_two⟩; dsimp only [Layout.parent] at hpar
      obtain ⟨d, hd, htr⟩ := bgsAllowed_top_inv ⟨by decide, le_rfl⟩ (by omega : 2 * slot q 12 6 + 0 < 2 ^ 5) hpar
      have header : word0Of q = w0BgsTopMerge 5 (slot q 12 6) :=
        (congrArg word0Of serialized).trans (word0Of_qBlock1 ..)
      change BgsAllowed hist (address (word0Of q) (queryTree q))
      rw [header, ← htr]
      refine Or.inl ⟨d, hd, 4, by decide, slot q 12 6, by omega, ?_⟩
      simp only [topAt, show (4 : Nat) ≠ 5 by decide, ↓reduceIte]
    · split at layout
      · rename_i hltp
        injection layout with h; subst h
        have hpar := hmem ⟨0, Nat.zero_lt_two⟩; dsimp only [Layout.parent] at hpar
        have h2p : 2 * slot q 12 6 + 0 < 2 ^ (slot q 8 4 + 1) := by rw [pow_succ]; omega
        obtain ⟨d, hd, htr⟩ := bgsAllowed_top_inv ⟨by omega, by omega⟩ h2p hpar
        have header : word0Of q = w0BgsTopMerge (slot q 8 4) (slot q 12 6) :=
          (congrArg word0Of serialized).trans (word0Of_qBlock1 ..)
        change BgsAllowed hist (address (word0Of q) (queryTree q))
        rw [header, ← htr]
        refine Or.inl ⟨d, hd, slot q 8 4, by omega, slot q 12 6, hltp.2, ?_⟩
        simp only [topAt, show slot q 8 4 ≠ 5 by omega, show slot q 8 4 ≠ 4 by omega, ↓reduceIte]
      · cases layout
  · -- kind = 6: WOTS step (impossible: input is chainAt, not BGS header)
    simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte,
      Option.some.injEq] at layout
    subst layout
    exact (chainAt_not_bgs _ _ _ _ _ (bgsAllowed_isBgsHeader (hmem ⟨0, Nat.zero_lt_one⟩))).elim
  · -- kind = 7: WOTS compress (impossible: input is chainAt, not BGS header)
    simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · rename_i hlt
      injection layout with h; subst h
      have hpos : 0 < htL ⟨slot q 8 4, hlt⟩ := by
        have hall : ∀ j : Fin 4, 0 < htL j := fun j => by fin_cases j <;> decide
        exact hall ⟨slot q 8 4, hlt⟩
      exact (chainAt_not_bgs _ _ _ _ _ (bgsAllowed_isBgsHeader (hmem ⟨0, hpos⟩))).elim
    · cases layout
  · -- kind = 8: XMSS merge (impossible: input is xmssAt, not BGS header)
    simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · injection layout with h; subst h
      exact (xmssAt_not_bgs _ _ _ _ (bgsAllowed_isBgsHeader (hmem ⟨0, Nat.zero_lt_two⟩))).elim
    · cases layout

/-! ### `TapeSites` Closure & Tape Observation Invariant -/

variable (tgt) in
def FromTape (tape : List Row) (r : Row) : Prop :=
  ∀ d, (acceptedField tgt) r = some d → d ∈ (signingHistory tgt) tape

theorem effective_fromTape (s : SecAdvance.State) (m : Message) (tape : List Row) (r : Row)
    (member : r ∈ tape) : (FromTape tgt) tape ((SecAdvance.effective tgt) s m r) := by
  intro d used
  cases found : (SecAdvance.stop tgt) ((SecAdvance.effective tgt) s m r) with
  | none => simp only [acceptedField, found, Option.map_none] at used; cases used
  | some k =>
    have win : (Selective.first tgt) ((SecAdvance.effective tgt) s m r).2 = some (Fin.ofNat _ k) := by
      change ((SecAdvance.stop tgt) _).map (Fin.ofNat _) = _
      rw [found]; rfl
    obtain ⟨j, jwin, answerEq⟩ := SecAdvance.effective_covered s m r _ win
    change ((SecAdvance.stop tgt) r).map (Fin.ofNat _) = some j at jwin
    cases orig : (SecAdvance.stop tgt) r with
    | none => rw [orig] at jwin; cases jwin
    | some n =>
      simp only [orig, Option.map_some, Option.some.injEq] at jwin
      rw [← jwin] at answerEq
      apply List.mem_filterMap.mpr
      refine ⟨r, member, ?_⟩
      simpa only [acceptedField, found, orig, Option.map_some, answerEq] using used

variable (tgt) in
def TapeWithin (tape : List Row) (s : BlindGameState) (ts : SecCoverage.TapeState) : Prop :=
  ts.2 ⊆ tape ∧ (∀ m r, ts.1.signed m = some r → (FromTape tgt) tape r) ∧
  LIFETIME ≤ ts.2.length + s.log.length

/-- The sites revealed before the adversary runs: the keygen root and the two level-7 top-tree sites
that carry the gate target. -/
def StartSite (a : Address) : Prop :=
  a = keygenRoot ∨ a = topSite7 0 ∨ a = topSite7 1

theorem startSite_of_seen {root n0 n1 : BitVec 256} {a : Address} (seen : startSeen root n0 n1 a ≠ none) :
    StartSite a := by
  by_contra absent
  simp only [StartSite, not_or] at absent
  obtain ⟨n1', n2', n3'⟩ := absent
  exact seen (by simp only [startSeen, Function.update_of_ne n1', Function.update_of_ne n2',
    Function.update_of_ne n3'])

/-- A start-revealed site that is a frame input is a level-7 node, and its frame is the keygen root merge. -/
theorem startSite_input {q : Query} {f : Frame Address} (decoded : decode q = some f)
    (p : Address × BlindCore.Label) (mem : p ∈ f.inputs) (start : StartSite p.1) : f.site = keygenRoot := by
  rcases start with root | top
  · exact (keygen_not_input decoded p mem root).elim
  · exact (t7_input_top decoded mem top).1

variable (tgt) in
def TapeSites (tape : List Row) (a : Address) : Prop :=
  StartSite a ∨ (∃ d l, a = htInputSite d l) ∨ (∃ d l y, a ∈ layerOpens d l y) ∨
    BgsAllowed ((signingHistory tgt) tape) a

open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent
  from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem bgsHeader_closed {q : Query} {f : Frame Address} {p : Address × BlindCore.Label}
    (decoded : decode q = some f) (mem : p ∈ f.inputs) (hbgs : IsBgsHeader p.1) :
    IsBgsHeader f.site := by
  obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  have hpub : tagOf q = 0 := (decoded_public decoded).1
  have h08 : headerField (address (word0Of q) (queryTree q)) 0 8 = 4 * kindOf q := by
    simp only [field_at]
    have htag : (word0Of q).toNat % 4 = 0 := hpub
    change (word0Of q).toNat / 1 % 256 = 4 * ((word0Of q).toNat / 4 % 64)
    omega
  rcases kindOf_decoded_bgs hpub (by rw [layout]; rfl) with hk | hk | hk | hk | hk | hk | hk | hk
  · change IsBgsHeader (address (word0Of q) (queryTree q)); unfold IsBgsHeader; rw [h08, hk]; omega
  · change IsBgsHeader (address (word0Of q) (queryTree q)); unfold IsBgsHeader; rw [h08, hk]; omega
  · change IsBgsHeader (address (word0Of q) (queryTree q)); unfold IsBgsHeader; rw [h08, hk]; omega
  · change IsBgsHeader (address (word0Of q) (queryTree q)); unfold IsBgsHeader; rw [h08, hk]; omega
  · change IsBgsHeader (address (word0Of q) (queryTree q)); unfold IsBgsHeader; rw [h08, hk]; omega
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte,
      Option.some.injEq] at layout
    subst layout; exact (chainAt_not_bgs _ _ _ _ _ hbgs).elim
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · injection layout with h; subst h; exact (chainAt_not_bgs _ _ _ _ _ hbgs).elim
    · cases layout
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · injection layout with h; subst h; exact (xmssAt_not_bgs _ _ _ _ hbgs).elim
    · cases layout

open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent
  from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem bgsHeader_parent {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (hbgs : IsBgsHeader f.site)
    (p : Address × BlindCore.Label) (mem : p ∈ f.inputs) : IsBgsHeader p.1 := by
  by_cases htop0 : f.site = topAt 0 0 (f.site.extractLsb' 64 64)
  · obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
    have hpub : tagOf q = 0 := (decoded_public decoded).1
    dsimp only [Layout.frame] at htop0
    have hk5 : kindOf q = 5 := by
      have h08 := congrArg (fun x => headerField x 0 8) htop0
      simp only [topAt, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 4 by decide, ↓reduceIte,
        field_at, w0BgsTopMerge, BitVec.toNat_ofNat] at h08
      have htag : (word0Of q).toNat % 4 = 0 := hpub
      unfold kindOf; omega
    simp only [publicLayout, layoutAt, hpub, hk5, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · injection layout with h; subst h; dsimp only [Layout.parent]
      unfold topAt; simp only [↓reduceIte]; unfold ownerAt; split <;>
        (unfold IsBgsHeader; simp only [field_at, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat]; omega)
    · split at layout
      · injection layout with h; subst h; dsimp only [Layout.parent]
        unfold topAt; split
        · unfold ownerAt; split <;>
            (unfold IsBgsHeader; simp only [field_at, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat]; omega)
        · unfold IsBgsHeader; simp only [field_at, w0BgsTopMerge, BitVec.toNat_ofNat]; split_ifs <;> omega
      · cases layout
  · exact (bgsInternal_parent decoded ⟨rfl, hbgs, htop0⟩ p mem).2.1

theorem tapeSites_closed (tape : List Row) (q : Query) (f : Frame Address)
    (decoded : decode q = some f) (needed : BoundedSite f.site)
    (visible : ∀ p ∈ f.inputs, (TapeSites tgt) tape p.1) : (TapeSites tgt) tape f.site := by
  obtain ⟨p0, hmem0⟩ := frame_has_input decoded
  cases heq : f.inputs with
  | nil => rw [heq] at hmem0; cases hmem0
  | cons a rest =>
    have head : f.inputs.head? = some a := by rw [heq]; rfl
    have ha : a ∈ f.inputs := head_mem head
    rcases visible a ha with keygen | ⟨d, l, input⟩ | ⟨d, l, y, layer⟩ | bgs
    · exact Or.inl (Or.inl (startSite_input decoded a ha keygen))
    · exact (htInput_not_input d l q f a decoded ha input).elim
    · exact Or.inr (Or.inr (Or.inl ⟨d, l, y, layerOpens_wotsClosed_bound d l y q f a decoded head needed.2 layer⟩))
    · refine Or.inr (Or.inr (Or.inr (bgsAllowed_closed ((signingHistory tgt) tape) q f decoded needed.1 fun p hp => ?_)))
      rcases visible p hp with keygen | ⟨d, l, input⟩ | ⟨d, l, y, layer⟩ | bgs'
      · exfalso
        have site := startSite_input decoded p hp keygen
        have hsite : IsBgsHeader f.site := bgsHeader_closed decoded ha (bgsAllowed_isBgsHeader bgs)
        rw [site] at hsite
        exact xmssAt_not_bgs _ _ _ _ hsite
      · exact (htInput_not_input d l q f p decoded hp input).elim
      · exfalso
        have hp_bgs : IsBgsHeader p.1 := bgsHeader_parent decoded (bgsHeader_closed decoded ha (bgsAllowed_isBgsHeader bgs)) p hp
        rcases layerOpens_shape d l y layer with ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, _, eq⟩
        · rw [eq] at hp_bgs; exact chainAt_not_bgs _ _ _ _ _ hp_bgs
        · rw [eq] at hp_bgs; exact xmssAt_not_bgs _ _ _ _ hp_bgs
      · exact bgs'

theorem request_tapeSites (tape : List Row) (hi : SecBlindGame.HighTable Address) (q : Query)
    (s : SecBlindGame.State Address)
    (prior : SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) tape a) s)
    (out : BitVec 256 × SecBlindGame.State Address)
    (ran : out ∈ support (SecBlindGame.request decode hi q s)) :
    SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) tape a) out.2 := by
  refine SecBlindGame.request_within_from_seen decode hi q s _ prior ?_ out ran
  intro f decoded visible needed
  exact tapeSites_closed tape q f decoded needed fun p hp => by
    obtain ⟨v, read, _⟩ := visible p hp
    have seen : s.seen p.1 ≠ none := by rw [read]; exact Option.some_ne_none _
    exact prior p.1 seen (BoundedSite.parent decoded needed hp)

theorem layer_tapeSites (tape : List Row) (d : HMsgDecoded) (l : Fin 4)
    (s : SecBlindGame.State Address)
    (prior : SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) tape a) s)
    (out : Option (HtLayerSig l) × Nat × SecBlindGame.State Address)
    (ran : out ∈ support (openLayer d l s)) :
    SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) tape a) out.2.2 := by
  simp only [openLayer, mem_support_bind_iff] at ran
  obtain ⟨record0, pre, ⟨found, next⟩, step, rest⟩ := ran
  have opened : SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) tape a) next := by
    intro a seen needed
    have same := readWotsGrind_seen _ _ _ _ _ _ _ step
    rw [same] at seen
    rcases (exposeSites_present _ _ record0 pre a).1 seen with mem | old
    · rcases List.mem_cons.mp mem with rfl | priorSite
      · exact Or.inr (Or.inl ⟨d, l, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨d, l, (0 : BitVec 256), priorSite⟩))
    · exact prior a old needed
  cases found with
  | none => rw [mem_support_pure_iff] at rest; subst out; exact opened
  | some hit =>
    simp only [mem_support_bind_iff, mem_support_pure_iff] at rest
    obtain ⟨record, exposed, rfl⟩ := rest
    intro a seen needed
    rcases (exposeSites_present _ _ record exposed a).1 seen with mem | old
    · exact Or.inr (Or.inr (Or.inl ⟨d, l, hit.2, mem⟩))
    · exact opened a old needed

theorem sign_tapeSites (tape : List Row) (row : Row) (member : (FromTape tgt) tape row)
    (s : SecBlindGame.State Address)
    (prior : SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) tape a) s)
    (out : Option (Bytes SIG_BYTES) × Nat × SecBlindGame.State Address)
    (ran : out ∈ support ((openSign tgt) row s)) :
    SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) tape a) out.2.2 := by
  cases stop : (SecAdvance.stop tgt) row with
  | none =>
    simp only [openSign, stop, mem_support_pure_iff] at ran
    subst out; exact prior
  | some ctr =>
    let d := decodeHMsg (row.2 (Fin.ofNat _ ctr))
    have history : d ∈ (signingHistory tgt) tape :=
      member d (by simp only [acceptedField, stop, Option.map_some, d])
    simp only [openSign, stop, mem_support_bind_iff] at ran
    obtain ⟨⟨first, fee0, s0⟩, run0, rest⟩ := ran
    have h0 := layer_tapeSites tape d 0 s prior _ run0
    cases first with
    | none => rw [mem_support_pure_iff] at rest; subst out; exact h0
    | some first =>
      rw [mem_support_bind_iff] at rest
      obtain ⟨⟨second, fee1, s1⟩, run1, rest⟩ := rest
      have h1 := layer_tapeSites tape d 1 s0 h0 _ run1
      cases second with
      | none => rw [mem_support_pure_iff] at rest; subst out; exact h1
      | some second =>
        rw [mem_support_bind_iff] at rest
        obtain ⟨⟨third, fee2, s2⟩, run2, rest⟩ := rest
        have h2 := layer_tapeSites tape d 2 s1 h1 _ run2
        cases third with
        | none => rw [mem_support_pure_iff] at rest; subst out; exact h2
        | some third =>
          rw [mem_support_bind_iff] at rest
          obtain ⟨⟨fourth, fee3, s3⟩, run3, rest⟩ := rest
          have h3 := layer_tapeSites tape d 3 s2 h2 _ run3
          cases fourth with
          | none => rw [mem_support_pure_iff] at rest; subst out; exact h3
          | some fourth =>
            simp only [mem_support_bind_iff, mem_support_pure_iff] at rest
            obtain ⟨record, opened, rfl⟩ := rest
            intro a seen needed
            rcases (exposeSites_present _ _ record opened a).1 seen with mem | old
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, history, mem⟩))))
            · exact h3 a old needed

theorem onTape_sign (tape : List Row) (s : BlindGameState) (ts : SecCoverage.TapeState)
    (prior : (TapeWithin tgt) tape s ts) (room : s.log.length < LIFETIME) (m : Message)
    (step : Row × SecCoverage.TapeState) (ran : step ∈ support ((SecAdvance.signFrom tgt) ts.1 m ts.2)) :
    (FromTape tgt) tape step.1 ∧ ∀ reply : Option (Bytes SIG_BYTES),
      (TapeWithin tgt) tape {s with log := ⟨m, reply⟩ :: s.log} step.2 := by
  obtain ⟨subset, signed, enough⟩ := prior
  cases known : ts.1.signed m with
  | some r =>
    simp only [SecAdvance.signFrom, known, mem_support_pure_iff] at ran
    subst step
    exact ⟨signed m r known, fun reply => ⟨subset, signed, by simp only [List.length_cons]; omega⟩⟩
  | none =>
    cases remaining : ts.2 with
    | nil => rw [remaining, List.length_nil] at enough; omega
    | cons r rs =>
      simp only [SecAdvance.signFrom, known, remaining, mem_support_pure_iff] at ran
      subst step
      have member : r ∈ tape := subset (by rw [remaining]; exact List.mem_cons_self ..)
      have stored := effective_fromTape (tgt := tgt) ts.1 m tape r member
      refine ⟨stored, fun reply => ⟨fun _ h => subset (by rw [remaining]; exact List.mem_cons_of_mem _ h), ?_, ?_⟩⟩
      · intro n row read
        change Function.update ts.1.signed m (some ((SecAdvance.effective tgt) ts.1 m r)) n = some row at read
        by_cases eq : n = m
        · subst n
          rw [Function.update_self, Option.some.injEq] at read
          exact read ▸ stored
        · rw [Function.update_of_ne eq] at read
          exact signed n row read
      · change LIFETIME ≤ rs.length + (⟨m, reply⟩ :: s.log).length
        rw [remaining, List.length_cons] at enough
        simp only [List.length_cons]
        omega

private theorem monitor_runs_support {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) α) (b : BindingState)
    (x : α × BindingState) (run : x ∈ support ((simulateQ (BlindCore.monitor g) p).run b)) :
    x.1 ∈ support p := by
  induction p using OracleComp.inductionOn generalizing b with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run ⊢
    exact congrArg Prod.fst run
  | query_bind q f ih =>
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at run
    obtain ⟨y, _, tail⟩ := run
    rw [mem_support_bind_iff]
    exact ⟨y.1, by simp, ih y.1 y.2 tail⟩

set_option backward.isDefEq.respectTransparency true in
theorem observeStep_tapeSites (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (tape : List Row) (q : GameSpec.Domain) (s : BlindGameState) (seen : BindingState)
    (ts : SecCoverage.TapeState) (prior : (TapeWithin tgt) tape s ts)
    (sites : SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) tape a) s.circuit)
    (out : TapeObservation ((Option (GameSpec.Range q) × BlindGameState) × BindingState))
    (ran : out ∈ support ((tapeObserve tgt) ((signingHistory tgt) tape) (tapeBlindRun g ((blindStep tgt) hi q s) seen) ts)) :
    SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) tape a) out.coverage.value.1.2.circuit ∧
    (out.coverage.value.1.1.isSome = true → (TapeWithin tgt) tape out.coverage.value.1.2 out.coverage.state) := by
  let history := (signingHistory tgt) tape
  rcases q with (⟨coin | q⟩ | msg)
  · let f := fun x : World.Range (.inl coin) => (some x, s)
    obtain ⟨step, stepRan, value, state⟩ := observeLeft_support g history seen ts (.inl (.inl coin)) f out
      (by rw [map_eq_pure_bind]; exact ran)
    change step ∈ support ((fun z => (z.1, z.2, ts.2)) <$>
      (SecAdvance.ordinary (.inl coin)).run ts.1) at stepRan
    rw [support_map] at stepRan
    obtain ⟨x, xr, rfl⟩ := stepRan
    simp only [SecAdvance.ordinary, StateT.run, support_map] at xr
    obtain ⟨_, _, rfl⟩ := xr
    rw [value, state]
    exact ⟨sites, fun _ => prior⟩
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at ran
      subst out; exact ⟨sites, fun _ => prior⟩
    let next : BlindGameState := {s with remaining := s.remaining - 1, trace := q :: s.trace}
    by_cases tag : tagOf q = 3
    · let f := fun x : BitVec 256 => (some x, next)
      obtain ⟨step, stepRan, value, state⟩ := observeLeft_support g history seen ts (.inl (.inr q)) f out
        (by
          rw [map_eq_pure_bind]
          simp only [blindStep, room, if_false, tag, if_true] at ran
          exact ran)
      change step ∈ support ((fun z => (z.1, z.2, ts.2)) <$> SecAdvance.raw q ts.1) at stepRan
      rw [support_map] at stepRan
      obtain ⟨x, xr, rfl⟩ := stepRan
      rw [value, state]
      exact ⟨sites, fun _ => ⟨prior.1, fun m r hr =>
        prior.2.1 m r ((congrFun (raw_keeps_signed ts.1 q x xr) m).trans hr), prior.2.2⟩⟩
    · let f := fun x : BitVec 256 × SecBlindGame.State Address =>
        (some x.1, {next with circuit := x.2})
      have support : out ∈ support ((tapeObserve tgt) history
          (tapeBlindRun g (f <$> liftBlind (SecBlindGame.request decode hi q s.circuit)) seen) ts) := by
        simpa only [blindStep, room, tag, if_false, f, next, map_eq_pure_bind] using ran
      rw [tapeBlindRun_map, tapeBlindRun_liftBlind, tapeObserve_map_value, tapeObserve_coins,
        Functor.map_map, support_map] at support
      obtain ⟨x, xr, rfl⟩ := support
      have read := monitor_runs_support g (SecBlindGame.request decode hi q s.circuit) seen x xr
      exact ⟨request_tapeSites tape hi q s.circuit sites x.1 read, fun _ => prior⟩
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at ran
      subst out; exact ⟨sites, fun _ => prior⟩
    simp only [blindStep, cap, if_false, tapeBlindRun_bind] at ran
    rw [tapeObserve_bind, mem_support_bind_iff] at ran
    obtain ⟨head, headRun, tailRun⟩ := ran
    have mapped : id <$> (liftM (BlindGameSpec.query (.inl (.inr msg))) :
        OracleComp BlindGameSpec Row) = liftM (BlindGameSpec.query (.inl (.inr msg))) := id_map' _
    obtain ⟨step, stepped, headValue, headState⟩ :=
      observeLeft_support g history seen ts (.inr msg) id head (by rw [mapped]; exact headRun)
    obtain ⟨member, tapeStep⟩ := onTape_sign tape s ts prior (Nat.lt_of_not_ge cap) msg step stepped
    rw [support_map] at tailRun
    obtain ⟨tail, tailRun, rfl⟩ := tailRun
    let f : Option (Bytes SIG_BYTES) × Nat × SecBlindGame.State Address →
        Option (GameSpec.Range (.inr msg)) × BlindGameState := fun x =>
      if x.2.1 > s.remaining then (none, {s with circuit := x.2.2})
      else (some x.1, {s with circuit := x.2.2, remaining := s.remaining - x.2.1, log := ⟨msg, x.1⟩ :: s.log})
    have support : tail ∈ support ((tapeObserve tgt) history
        (tapeBlindRun g (f <$> liftBlind ((openSign tgt) head.coverage.value.1 s.circuit))
          head.coverage.value.2) head.coverage.state) := by
      simp only [map_eq_pure_bind, tapeBlindRun_bind, f, apply_ite]
      simpa only [apply_ite, ite_apply, tapeBlindRun_pure] using tailRun
    rw [tapeBlindRun_map, tapeBlindRun_liftBlind, tapeObserve_map_value, tapeObserve_coins,
      Functor.map_map, support_map] at support
    obtain ⟨⟨⟨reply, cost, circuit⟩, flag⟩, xr, rfl⟩ := support
    have read := monitor_runs_support g ((openSign tgt) head.coverage.value.1 s.circuit)
      head.coverage.value.2 ((reply, cost, circuit), flag) xr
    rw [headValue] at read
    have exposed := sign_tapeSites tape step.1 member s.circuit sites (reply, cost, circuit) read
    by_cases costly : cost > s.remaining
    · exact ⟨by simpa only [mergeTapeObservation, f, costly, if_true] using exposed, by simp [mergeTapeObservation, f, costly]⟩
    · constructor
      · simpa only [mergeTapeObservation, f, costly, if_false] using exposed
      · intro _
        simpa only [mergeTapeObservation, f, costly, if_false, headState, TapeWithin] using tapeStep reply

theorem observeGame_tapeSites (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (a : F5Adversary) (Q : Nat) (tape : List Row) (length : tape.length = LIFETIME)
    (out : ObservedGame)
    (ran : out ∈ support ((tapeObserve (tableTgt g)) ((signingHistory (tableTgt g)) tape) (tapeBlindGame g hi a Q) (SecAdvance.initial, tape))) :
    SecBlindGame.Within (fun a => BoundedSite a → (TapeSites (tableTgt g)) tape a) out.coverage.value.1.2.circuit := by
  have traverse {α : Type} (p : OracleComp GameSpec α) (s : BlindGameState) (seen : BindingState)
      (ts : SecCoverage.TapeState) (prior : (TapeWithin (tableTgt g)) tape s ts)
      (sites : SecBlindGame.Within (fun a => BoundedSite a → (TapeSites (tableTgt g)) tape a) s.circuit)
      (out : TapeObservation ((Option α × BlindGameState) × BindingState))
      (ran : out ∈ support ((tapeObserve (tableTgt g)) ((signingHistory (tableTgt g)) tape) (tapeBlindRun g ((blindRun (tableTgt g)) hi p s) seen) ts)) :
      SecBlindGame.Within (fun a => BoundedSite a → (TapeSites (tableTgt g)) tape a) out.coverage.value.1.2.circuit := by
    induction p using OracleComp.inductionOn generalizing s seen ts out with
    | pure x =>
      simp only [blindRun, construct_pure, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at ran
      subst out; exact sites
    | query_bind q k ih =>
      simp only [blindRun, construct_query_bind, tapeBlindRun_bind] at ran
      rw [tapeObserve_bind, mem_support_bind_iff] at ran
      obtain ⟨step, stepRan, ran⟩ := ran
      rw [support_map] at ran
      obtain ⟨tail, tailRan, rfl⟩ := ran
      obtain ⟨opened, next⟩ := observeStep_tapeSites g hi tape q s seen ts prior sites step stepRan
      cases answer : step.coverage.value.1.1 with
      | none =>
        simp only [answer, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at tailRan
        subst tail; exact opened
      | some x =>
        simp only [answer] at tailRan
        exact ih x _ _ _ (next (by rw [answer]; rfl)) opened tail tailRan
  simp only [tapeBlindGame, blindGame, tapeBlindRun_bind] at ran
  rw [tapeObserve_bind, mem_support_bind_iff] at ran
  obtain ⟨head, headRan, tailRan⟩ := ran
  rw [tapeBlindRun_liftBlind, tapeObserve_coins, support_map] at headRan
  obtain ⟨v, revealed, rfl⟩ := headRan
  rw [startReveals_monitor, mem_support_pure_iff] at revealed
  subst revealed
  rw [support_map] at tailRan
  obtain ⟨tail, ran, rfl⟩ := tailRan
  dsimp only at ran
  rw [tgtOfNodes_table] at ran
  let start : BlindGameState :=
    ⟨⟨startSeen (g keygenRoot) (g (topSite7 0)) (g (topSite7 1)), ∅⟩, Q - KEYGEN_CALLS, [], []⟩
  apply traverse (queryGame a (packNode16 (merkleWords (g keygenRoot)))) start _ (SecAdvance.initial, tape)
    _ _ tail ran
  · refine ⟨fun _ h => h, ?_, ?_⟩
    · intro m r hr; cases hr
    · change LIFETIME ≤ tape.length + 0; rw [Nat.add_zero, length]
  · intro a seen _
    exact Or.inl (startSite_of_seen seen)

/-! ### From `TapeSites` to `Extraction` Guard/Edge Exposure Predicates -/

theorem chain_header (l lf c st : Nat) (tree : BitVec 64) :
    headerField (chainAt l lf c st tree) 0 8 ∈ ({5, 24} : Set Nat) := by
  unfold chainAt
  split <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0PrfWots, w0WotsStep,
    BitVec.toNat_ofNat] <;> omega

theorem xmss_header (l ht idx : Nat) (tree : BitVec 64) :
    headerField (xmssAt l ht idx tree) 0 8 ∈ ({28, 32} : Set Nat) := by
  unfold xmssAt
  split <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at,
    w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] <;> omega

theorem input_header (d : HMsgDecoded) (l : Fin 4) :
    headerField (htInputSite d l) 0 8 ∈ ({20, 32} : Set Nat) := by
  fin_cases l
  · simp only [htInputSite, topAt, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 4 by decide,
      if_false, field_at, w0BgsTopMerge, BitVec.toNat_ofNat, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  all_goals
    change headerField (xmssAt _ _ _ _) 0 8 ∈ ({20, 32} : Set Nat)
    simp only [xmssAt, htH]
    split <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at,
      w0XmssNode, BitVec.toNat_ofNat] <;> first | contradiction | omega

theorem keygen_header : headerField keygenRoot 0 8 = 32 := by decide

theorem startSite_header {a : Address} (start : StartSite a) : headerField a 0 8 = 32 := by
  rcases start with rfl | rfl | rfl <;> decide

theorem guard_header (ri ow lf st : Nat) (tree : BitVec 64) :
    headerField (guardAt ri ow lf st tree) 0 8 ∈ ({1, 4} : Set Nat) := by
  unfold guardAt
  split <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0PrfBgs,
    w0BgsGuard, BitVec.toNat_ofNat] <;> omega

theorem edge_header (ri ow dep idx st : Nat) (tree : BitVec 64) :
    headerField (edgeAt ri ow dep idx st tree) 0 8 ∈ ({8, 12, 16} : Set Nat) := by
  unfold edgeAt ownerAt
  split <;> (try split) <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0BgsLeaf,
    w0BgsMerge, w0BgsEdge, BitVec.toNat_ofNat] <;> omega

theorem tape_bgs_allowed (tape : List Row) {s : SecBlindGame.State Address}
    (sites : SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) tape a) s)
    {a : Address} (seen : s.seen a ≠ none) (bounded : BoundedSite a)
    (bgs : headerField a 0 8 ∈ ({1, 4, 8, 12, 16} : Set Nat)) :
    BgsAllowed ((signingHistory tgt) tape) a := by
  rcases sites a seen bounded with root | ⟨d, l, input⟩ | ⟨d, l, y, layer⟩ | allowed
  · rw [startSite_header root] at bgs
    exact (by decide : 32 ∉ ({1, 4, 8, 12, 16} : Set Nat)) bgs |>.elim
  · rw [input] at bgs
    have byte := input_header d l
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at byte bgs
    omega
  · rcases layerOpens_shape d l y layer with ⟨c, step, _, _, same⟩ | ⟨height, idx, _, _, _, same⟩
    · rw [same] at bgs
      have byte := chain_header l.val (htLeafIdx d.pos.val l) c.val step (htTreeAddr d.pos.val l)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at byte bgs
      omega
    · rw [same] at bgs
      have byte := xmss_header l.val height idx (htTreeAddr d.pos.val l)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at byte bgs
      omega
  · exact allowed

theorem bounded_guard_input (ri ow lf st : Nat) (tree : BitVec 64)
    (hri : ri < 12) (hst : st ≤ rowCap ri (rowDepth ri)) :
    BoundedSite (guardAt ri ow lf st tree) :=
  ⟨bgsBound_guardAt hri hst, by
    unfold WotsStepBound guardAt
    split <;> simp only [field_at, w0PrfBgs, w0BgsGuard, BitVec.toNat_ofNat] <;> intro h <;> omega⟩

theorem bounded_edge_input (ri ow dep idx st : Nat) (tree : BitVec 64)
    (hri : ri < 12) (hdep : dep < rowDepth ri) (hidx : idx < 2 ^ (dep + 1)) (hst : st ≤ rowCap ri dep) :
    BoundedSite (edgeAt ri ow dep idx st tree) :=
  ⟨bgsBound_edgeAt hri hdep hidx hst, by
    unfold WotsStepBound edgeAt ownerAt
    split <;> (try split) <;> simp only [field_at, w0BgsLeaf, w0BgsMerge, w0BgsEdge,
      BitVec.toNat_ofNat] <;> intro h <;> omega⟩

theorem bgsAllowed_guard5 (hist : List HMsgDecoded) (cand : HMsgDecoded) (step : Nat) (hst : step ≤ 32)
    (h : BgsAllowed hist (guardAt 5 (bgsOwner cand ⟨5, by decide⟩).addr
      (cand.edges11 ⟨5, by decide⟩).val step (bgsTree cand))) :
    GuardExposure5 hist cand step := by
  obtain ⟨src, hsrc, hopen⟩ := bgsAllowed_guard_inv h
  obtain ⟨_, r, hr, how, hlf, htr, hlo, _⟩ := bgsOpens_guard_inv (by decide)
    (bgsOwner cand ⟨5, by decide⟩).addr_lt (cand.edges11 ⟨5, by decide⟩).isLt hst hopen
  have hr5 : r = ⟨5, by decide⟩ := Fin.ext hr
  subst hr5
  have hpos : src.pos = cand.pos := bgsTree_injective htr
  have howEq : bgsOwner src ⟨5, by decide⟩ = bgsOwner cand ⟨5, by decide⟩ := Owner.addr_injective how
  have hlfEq : src.edges11 ⟨5, by decide⟩ = cand.edges11 ⟨5, by decide⟩ := Fin.ext (by
    simpa only [bgsRoundLeaf, show (5 : Nat) ≠ 11 by decide, ↓reduceDIte] using hlf)
  have hdig : bgsRoundDigits src ⟨5, by decide⟩ 4 = rgDigit src.rkG5 ⟨4, by decide⟩ := by
    simp [bgsRoundDigits]
  have hcap : rowCap 5 (rowDepth 5) = capListG 4 := rfl
  refine ⟨src, hsrc, ⟨hpos, howEq⟩, hlfEq, ?_⟩
  rw [hcap, show rowDepth 5 = 4 from rfl, hdig] at hlo
  exact hlo

theorem bgsAllowed_guard11 (hist : List HMsgDecoded) (cand : HMsgDecoded) (step : Nat) (hst : step ≤ 32)
    (h : BgsAllowed hist (guardAt 11 (bgsOwner cand ⟨11, by decide⟩).addr
      cand.edge11.val step (bgsTree cand))) :
    GuardExposure11 hist cand step := by
  obtain ⟨src, hsrc, hopen⟩ := bgsAllowed_guard_inv h
  obtain ⟨_, r, hr, how, hlf, htr, hlo, _⟩ := bgsOpens_guard_inv (by decide)
    (bgsOwner cand ⟨11, by decide⟩).addr_lt (cand.edge11.isLt.trans (by decide)) hst hopen
  have hr11 : r = ⟨11, by decide⟩ := Fin.ext hr
  subst hr11
  have hpos : src.pos = cand.pos := bgsTree_injective htr
  have howEq : bgsOwner src ⟨11, by decide⟩ = bgsOwner cand ⟨11, by decide⟩ := Owner.addr_injective how
  have hlfEq : src.edge11 = cand.edge11 := Fin.ext (by simpa only [bgsRoundLeaf, ↓reduceDIte] using hlf)
  have hdig : bgsRoundDigits src ⟨11, by decide⟩ 3 = rlDigit src.rkL ⟨3, by decide⟩ := by
    simp [bgsRoundDigits]
  have hcap : rowCap 11 (rowDepth 11) = capListL 3 := rfl
  refine ⟨src, hsrc, ⟨hpos, howEq⟩, hlfEq, ?_⟩
  rw [hcap, show rowDepth 11 = 3 from rfl, hdig] at hlo
  exact hlo

private theorem sibling_exposure {a b lower step : Nat}
    (path : a ^^^ 1 = b ∨ (a ^^^ 1 = b ^^^ 1 ∧ lower ≤ step)) :
    (b = a ∧ lower ≤ step) ∨ b = a ^^^ 1 := by
  rcases path with same | ⟨same, le⟩
  · exact Or.inr same.symm
  · have eq := congrArg (fun n => n ^^^ 1) same
    exact Or.inl ⟨by simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using eq.symm, le⟩

theorem bgsAllowed_edge5 (hist : List HMsgDecoded) (cand : HMsgDecoded) (d : Fin 4)
    (step : Nat) (hst : step ≤ 32)
    (h : BgsAllowed hist (edgeAt 5 (bgsOwner cand ⟨5, by decide⟩).addr d.val
      (((cand.edges11 ⟨5, by decide⟩).val / 2 ^ (3 - d.val)) ^^^ 1) step (bgsTree cand))) :
    EdgeExposure5 hist cand d step := by
  have hidx : ((cand.edges11 ⟨5, by decide⟩).val / 2 ^ (3 - d.val)) ^^^ 1 < 2 ^ (d.val + 1) := by
    have hs := sibling_lt_pow (cand.edges11 ⟨5, by decide⟩).isLt (show 3 - d.val < 4 by omega)
    simpa only [show 4 - (3 - d.val) = d.val + 1 by omega] using hs
  have hidx16 : ((cand.edges11 ⟨5, by decide⟩).val / 2 ^ (3 - d.val)) ^^^ 1 < 16 :=
    hidx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d.val + 1 ≤ 4))
  rcases bgsAllowed_edge_inv (by decide) (bgsOwner cand ⟨5, by decide⟩).addr_lt d.isLt hidx hst h with
      ⟨src, hsrc, hopen⟩ | ⟨_, _, hne5, _, _⟩
  · obtain ⟨r, hr, how, htr, hcase⟩ := bgsOpens_edge_inv (by decide)
      (bgsOwner cand ⟨5, by decide⟩).addr_lt d.isLt hidx16 hst hopen
    have hr5 : r = ⟨5, by decide⟩ := Fin.ext hr
    subst hr5
    have hpos : src.pos = cand.pos := bgsTree_injective htr
    have howEq : bgsOwner src ⟨5, by decide⟩ = bgsOwner cand ⟨5, by decide⟩ := Owner.addr_injective how
    have hlfSrc : bgsRoundLeaf src ⟨5, by decide⟩ = (src.edges11 ⟨5, by decide⟩).val := by
      simp [bgsRoundLeaf]
    have hdig : bgsRoundDigits src ⟨5, by decide⟩ d.val = rgDigit src.rkG5 ⟨d.val, by omega⟩ := by
      simp [bgsRoundDigits, show d.val < 5 by omega]
    have hcap : rowCap 5 d.val = capListG d.val := rfl
    refine ⟨src, hsrc, ⟨hpos, howEq⟩, ?_⟩
    rw [show rowDepth 5 - 1 - d.val = 3 - d.val by rfl, hlfSrc] at hcase
    rcases hcase with ⟨h1, _⟩ | ⟨h1, hlo, _⟩
    · exact Or.inr h1.symm
    · rw [hcap, hdig] at hlo
      have h2 := congrArg (fun n => n ^^^ 1) h1
      simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2
      exact Or.inl ⟨h2.symm, hlo⟩
  · exact (hne5 rfl).elim

theorem bgsAllowed_edge11 (hist : List HMsgDecoded) (cand : HMsgDecoded) (d : Fin 3)
    (step : Nat) (hst : step ≤ 32)
    (h : BgsAllowed hist (edgeAt 11 (bgsOwner cand ⟨11, by decide⟩).addr d.val
      ((cand.edge11.val / 2 ^ (2 - d.val)) ^^^ 1) step (bgsTree cand))) :
    EdgeExposure11 hist cand d step := by
  have hidx : (cand.edge11.val / 2 ^ (2 - d.val)) ^^^ 1 < 2 ^ (d.val + 1) := by
    have hs := sibling_lt_pow cand.edge11.isLt (show 2 - d.val < 3 by omega)
    simpa only [show 3 - (2 - d.val) = d.val + 1 by omega] using hs
  have hidx16 : (cand.edge11.val / 2 ^ (2 - d.val)) ^^^ 1 < 16 :=
    hidx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d.val + 1 ≤ 4))
  rcases bgsAllowed_edge_inv (by decide) (bgsOwner cand ⟨11, by decide⟩).addr_lt d.isLt hidx hst h with
      ⟨src, hsrc, hopen⟩ | ⟨_, hlt11, _, _, _⟩
  · obtain ⟨r, hr, how, htr, hcase⟩ := bgsOpens_edge_inv (by decide)
      (bgsOwner cand ⟨11, by decide⟩).addr_lt d.isLt hidx16 hst hopen
    have hr11 : r = ⟨11, by decide⟩ := Fin.ext hr
    subst hr11
    have hpos : src.pos = cand.pos := bgsTree_injective htr
    have howEq : bgsOwner src ⟨11, by decide⟩ = bgsOwner cand ⟨11, by decide⟩ := Owner.addr_injective how
    have hlfSrc : bgsRoundLeaf src ⟨11, by decide⟩ = src.edge11.val := by simp [bgsRoundLeaf]
    have hdig : bgsRoundDigits src ⟨11, by decide⟩ d.val = rlDigit src.rkL ⟨d.val, by omega⟩ := by
      simp [bgsRoundDigits, show d.val < 4 by omega]
    have hcap : rowCap 11 d.val = capListL d.val := rfl
    refine ⟨src, hsrc, ⟨hpos, howEq⟩, ?_⟩
    rw [show rowDepth 11 - 1 - d.val = 2 - d.val by rfl, hlfSrc] at hcase
    rcases hcase with ⟨h1, _⟩ | ⟨h1, hlo, _⟩
    · exact Or.inr h1.symm
    · rw [hcap, hdig] at hlo
      have h2 := congrArg (fun n => n ^^^ 1) h1
      simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2
      exact Or.inl ⟨h2.symm, hlo⟩
  · omega

private theorem bgsRoundDigits_eq_wordGL (src : HMsgDecoded) (r : Fin 11) (hr5 : r.val ≠ 5) (d : Fin 4) :
    bgsRoundDigits src ⟨r.val, by omega⟩ d.val = bgsWordGL src r hr5 d := by
  unfold bgsRoundDigits bgsWordGL
  by_cases h0 : r.val = 0
  · simp [h0, d.isLt, r0Digit_eq]
  · by_cases hlt5 : r.val < 5
    · simp [h0, hlt5, d.isLt, rglDigit_eq]
    · simp [h0, hlt5, hr5, r.isLt, d.isLt, rglDigit_eq]

theorem bgsAllowed_edgeGL (hist : List HMsgDecoded) (cand : HMsgDecoded)
    (r : Fin 11) (hr5 : r.val ≠ 5) (d : Fin 4) (step : Nat) (hst : step ≤ 32)
    (h : BgsAllowed hist (edgeAt r.val (bgsOwner cand ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr d.val
      (((cand.edges11 r).val / 2 ^ (3 - d.val)) ^^^ 1) step (bgsTree cand))) :
    EdgeExposureGL hist cand r hr5 d step := by
  have hdp4 : rowDepth r.val = 4 := by unfold rowDepth; rw [if_neg (by have := r.isLt; omega)]
  have hidx : ((cand.edges11 r).val / 2 ^ (3 - d.val)) ^^^ 1 < 2 ^ (d.val + 1) := by
    have hs := sibling_lt_pow (cand.edges11 r).isLt (show 3 - d.val < 4 by omega)
    simpa only [show 4 - (3 - d.val) = d.val + 1 by omega] using hs
  have hidx16 : ((cand.edges11 r).val / 2 ^ (3 - d.val)) ^^^ 1 < 16 :=
    hidx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d.val + 1 ≤ 4))
  rcases bgsAllowed_edge_inv (r.isLt.trans (by decide))
      (bgsOwner cand ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr_lt (by rw [hdp4]; exact d.isLt)
      hidx hst h with ⟨src, hsrc, hopen⟩ | ⟨pos, _, _, htr, hall⟩
  · left
    obtain ⟨r', hr', how, htr, hcase⟩ := bgsOpens_edge_inv (r.isLt.trans (by decide))
      (bgsOwner cand ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr_lt (by rw [hdp4]; exact d.isLt)
      hidx16 hst hopen
    have hrEq : r' = ⟨r.val, r.isLt.trans (by decide)⟩ := Fin.ext hr'
    subst hrEq
    have hpos : src.pos = cand.pos := bgsTree_injective htr
    have howEq : bgsOwner src ⟨r.val, by unfold BGS_ROUNDS; omega⟩ =
        bgsOwner cand ⟨r.val, by unfold BGS_ROUNDS; omega⟩ := Owner.addr_injective how
    have hlfSrc : bgsRoundLeaf src ⟨r.val, r.isLt.trans (by decide)⟩ = (src.edges11 r).val := by
      simp [bgsRoundLeaf, show r.val ≠ 11 by have := r.isLt; omega]
    rw [hdp4, show 4 - 1 - d.val = 3 - d.val by omega, hlfSrc] at hcase
    refine ⟨src, hsrc, ⟨hpos, howEq⟩, ?_⟩
    rcases hcase with ⟨h1, _⟩ | ⟨h1, hlo, _⟩
    · exact Or.inl h1.symm
    · rw [bgsRoundDigits_eq_wordGL src r hr5 d] at hlo
      have h2 := congrArg (fun n => n ^^^ 1) h1
      simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2
      exact Or.inr ⟨h2.symm, hlo⟩
  · right
    have hposEq : cand.pos = pos := bgsTree_injective htr
    subst hposEq
    rw [ownerOfNat_of_owner] at hall
    exact fun x hx => hall x hx

/-! ### `GrindSites` Tracking & `wots_opened` -/

def GrindPrefix (t : Tables) (s : SecBlindGame.State Address) (d : HMsgDecoded) (l : Fin 4)
    (c : Nat) : Prop :=
  ∀ j ≤ c, s.cache (wotsWire t.low d l j) ≠ none

theorem GrindPrefix.extend {t : Tables} {s next : SecBlindGame.State Address}
    {d : HMsgDecoded} {l : Fin 4} {c : Nat} (knownPrefix : GrindPrefix t s d l c) (cache : CacheExtends s next) :
    GrindPrefix t next d l c := by
  intro j hj empty
  cases eq : s.cache (wotsWire t.low d l j) with
  | none => exact knownPrefix j hj eq
  | some value => exact Option.some_ne_none value ((cache _ value eq).symm.trans empty)

/-- Lightweight site-origin invariant for WOTS chain extraction (`IsBgsHeader` replaces `bgsOpens`). -/
def GrindSite (t : Tables) (s : SecBlindGame.State Address) (a : Address) : Prop :=
  StartSite a ∨ (∃ d l, a = htInputSite d l) ∨ IsBgsHeader a ∨
    (∃ d l c, wotsStop t.low t.residual d l = some c ∧ GrindPrefix t s d l c ∧
      a ∈ layerOpens d l (t.residual (wotsWire t.low d l c))) ∨
    ∃ d l, a ∈ preMerkleSites d l

abbrev GrindWithin (t : Tables) (s : SecBlindGame.State Address) : Prop :=
  SecBlindGame.Within (fun a => BoundedSite a → GrindSite t s a) s

theorem GrindSite.extend {t : Tables} {s next : SecBlindGame.State Address} {a : Address}
    (site : GrindSite t s a) (cache : CacheExtends s next) : GrindSite t next a := by
  rcases site with keygen | input | bgs | ⟨d, l, c, stop, knownPrefix, opened⟩ | pre
  · exact Or.inl keygen
  · exact Or.inr (Or.inl input)
  · exact Or.inr (Or.inr (Or.inl bgs))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, l, c, stop, knownPrefix.extend cache, opened⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr pre)))

theorem grindSite_closed (t : Tables) (s : SecBlindGame.State Address) (q : Query) (f : Frame Address)
    (p : Address × BlindCore.Label) (decoded : decode q = some f) (head : f.inputs.head? = some p)
    (needed : BoundedSite f.site) (visible : GrindSite t s p.1) : GrindSite t s f.site := by
  have mem := head_mem head
  rcases visible with keygen | ⟨d, l, input⟩ | bgs | ⟨d, l, c, stop, known, opened⟩ | ⟨d, l, pre⟩
  · exact Or.inl (Or.inl (startSite_input decoded p mem keygen))
  · exact (htInput_not_input d l q f p decoded mem input).elim
  · exact Or.inr (Or.inr (Or.inl (bgsHeader_closed decoded mem bgs)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, l, c, stop, known,
      layerOpens_wotsClosed_bound d l _ q f p decoded head needed.2 opened⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, l,
      layerOpens_wotsClosed_bound d l 0 q f p decoded head needed.2 pre⟩)))

theorem request_grindSites (t : Tables) (q : Query) (s : SecBlindGame.State Address)
    (prior : GrindWithin t s) (out : BitVec 256 × SecBlindGame.State Address)
    (ran : out ∈ support (SecBlindGame.request decode t.high q s)) : GrindWithin t out.2 := by
  have cache : CacheExtends s out.2 := by
    rcases request_cache_change t.high q s out ran with same | ⟨empty, changeCache⟩
    · intro p y old; rwa [same]
    · intro p y old
      have ne : p ≠ q := by rintro rfl; rw [empty] at old; cases old
      rw [changeCache, QueryCache.cacheQuery_of_ne _ _ ne]
      exact old
  have source : SecBlindGame.Within (fun a => BoundedSite a → GrindSite t s a) out.2 := by
    refine SecBlindGame.request_within_from_seen decode t.high q s _ prior ?_ out ran
    intro f decoded visible needed
    obtain ⟨p, mem⟩ := frame_has_input decoded
    cases eq : f.inputs with
    | nil => rw [eq] at mem; cases mem
    | cons a rest =>
      have head : f.inputs.head? = some a := by rw [eq]; rfl
      obtain ⟨v, read, _⟩ := visible a (head_mem head)
      have seen : s.seen a.1 ≠ none := by rw [read]; exact Option.some_ne_none _
      exact grindSite_closed t s q f a decoded head needed
        (prior a.1 seen (BoundedSite.parent decoded needed (head_mem head)))
  exact fun a seen needed => (source a seen needed).extend cache

theorem openLayer_grindSites (t : Tables) (d : HMsgDecoded) (l : Fin 4)
    (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode t.low t.residual s)
    (prior : GrindWithin t s) :
    ∃ next : SecBlindGame.State Address, SecBlindGame.Coherent decode t.low t.residual next ∧
      GrindWithin t next ∧
      ((simulateQ (BlindCore.fixedMonitor t.low t.residual) (openLayer d l s)).run (s.seen, bad)) =
        pure ((signLayerReceipt t.low t.residual d l, grindCalls (htGm l + 1) (wotsStop t.low t.residual d l), next),
          next.seen, bad) := by
  let g := t.low
  let r := t.residual
  let circuit := preparedLayer g d l s
  let wire := wotsWire g d l
  let target := tableCarryTarget g d l
  have view := input_view g d l s
  have carry := target_view g d l s
  have noFrame (c : Nat) : decode (wire c) = none :=
    decode_kind_nine (tagOf_reqWotsDigest ..) (kindOf_reqWotsDigest ..)
  have coherentCircuit : SecBlindGame.Coherent decode g r circuit :=
    installLabels_coherent g r s valid (earlySites d l)
  obtain ⟨next, same, validNext, grind⟩ :=
    readWotsGrind_fixed g r wire l target noFrame (htGm l + 1) 0 circuit bad coherentCircuit
  have step :
      ((simulateQ (BlindCore.fixedMonitor g r)
        (readWotsGrind wire l target (htGm l + 1) 0 circuit)).run (circuit.seen, bad)) =
        pure (((wotsStop g r d l).map (fun c => (c, r (wire c))), next), next.seen, bad) := grind
  obtain ⟨kept, knownPrefix, _⟩ := readWotsGrind_cache g r wire l target noFrame (htGm l + 1) 0 circuit bad
    coherentCircuit (((wotsStop g r d l).map (fun c => (c, r (wire c))), next), next.seen, bad)
    (by rw [step, mem_support_pure_iff])
  have source : GrindWithin t next := by
    intro a seen needed
    change next.seen a ≠ none at seen
    rw [same] at seen
    by_cases opened : a ∈ earlySites d l
    · rcases List.mem_cons.mp opened with rfl | priorSite
      · exact Or.inr (Or.inl ⟨d, l, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, l, priorSite⟩)))
    · exact (prior a (by simpa only [circuit, preparedLayer, installLabels, if_neg opened] using seen) needed).extend kept
  simp only [openLayer, simulateQ_bind, StateT.run_bind, exposeSites_fixed, pure_bind]
  change ∃ _, _ ∧ _ ∧ (((simulateQ (BlindCore.fixedMonitor g r)
    (readWotsGrind (wotsWire (recordTable circuit.seen) d l) l
      (tableCarryTarget (recordTable circuit.seen) d l) (htGm l + 1) 0 circuit)).run
      (circuit.seen, bad)) >>= _) = _
  rw [view, carry, step, pure_bind, receipt_stop]
  cases found : wotsStop g r d l with
  | none => exact ⟨next, validNext, source, rfl⟩
  | some c =>
    let ans := r (wire c)
    let sites := layerOpens d l ans
    let final : SecBlindGame.State Address := {next with seen := installLabels g sites next.seen}
    have keepCache : CacheExtends next final := fun _ _ h => h
    have good : receiptValid l ans = true := wotsStop_valid found
    have known : GrindPrefix t final d l c := by
      intro j hj
      have bound := (findCtrAux_some (WotsTest r wire l target) (htGm l + 1) 0 c found).2.1
      have eq := knownPrefix j (Nat.zero_le _) (by omega) (fun k hk =>
        Nat.le_trans hj (Nat.le_of_eq (Option.some.inj (found.symm.trans hk))))
      change final.cache (wire j) ≠ none
      exact fun empty => Option.some_ne_none _ (eq.symm.trans empty)
    refine ⟨final, installLabels_coherent g r next validNext sites, ?_, ?_⟩
    · intro a seen needed
      by_cases opened : a ∈ sites
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, l, c, found, known, opened⟩)))
      · exact (source a (by simpa only [final, installLabels, if_neg opened] using seen) needed).extend keepCache
    · simp only [Option.map_some, simulateQ_bind, StateT.run_bind, exposeSites_fixed, pure_bind,
        simulateQ_pure, StateT.run_pure, layerReceipt_installed, grindCalls, Option.getD_some,
        Nat.succ_eq_add_one, sites, ans, final, g, good]
      rfl

theorem sign_grindSites (t : Tables) (row : Row) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode t.low t.residual s) (prior : GrindWithin t s)
    (out : (Option (Bytes SIG_BYTES) × Nat × SecBlindGame.State Address) × BindingState)
    (ran : out ∈ support ((simulateQ (BlindCore.fixedMonitor t.low t.residual) ((openSign tgt) row s)).run (s.seen, bad))) :
    GrindWithin t out.1.2.2 := by
  cases stop : (SecAdvance.stop tgt) row with
  | none =>
    simp only [openSign, stop, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
    subst out; exact prior
  | some ctr =>
    simp only [openSign, stop] at ran
    generalize decodeHMsg (row.2 (Fin.ofNat _ ctr)) = d at ran
    obtain ⟨s0, valid0, sites0, step0⟩ := openLayer_grindSites t d 0 s bad valid prior
    simp only [simulateQ_bind, StateT.run_bind, step0, pure_bind] at ran
    cases t0 : signLayerReceipt t.low t.residual d 0 with
    | none =>
      simp only [t0, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
      subst out; exact sites0
    | some l0 =>
      obtain ⟨s1, valid1, sites1, step1⟩ := openLayer_grindSites t d 1 s0 bad valid0 sites0
      simp only [t0, simulateQ_bind, StateT.run_bind, step1, pure_bind] at ran
      cases t1 : signLayerReceipt t.low t.residual d 1 with
      | none =>
        simp only [t1, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
        subst out; exact sites1
      | some l1 =>
        obtain ⟨s2, valid2, sites2, step2⟩ := openLayer_grindSites t d 2 s1 bad valid1 sites1
        simp only [t1, simulateQ_bind, StateT.run_bind, step2, pure_bind] at ran
        cases t2 : signLayerReceipt t.low t.residual d 2 with
        | none =>
          simp only [t2, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
          subst out; exact sites2
        | some l2 =>
          obtain ⟨s3, _, sites3, step3⟩ := openLayer_grindSites t d 3 s2 bad valid2 sites2
          simp only [t2, simulateQ_bind, StateT.run_bind, step3, pure_bind] at ran
          cases t3 : signLayerReceipt t.low t.residual d 3 with
          | none =>
            simp only [t3, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
            subst out; exact sites3
          | some l3 =>
            simp only [t3, simulateQ_bind, StateT.run_bind, exposeSites_fixed, pure_bind,
              simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
            subst out
            intro a seen needed
            by_cases opened : a ∈ bgsOpens d
            · exact Or.inr (Or.inr (Or.inl (bgsOpens_tree_and_header d opened).2))
            · have old := sites3 a (by simpa only [installLabels, if_neg opened] using seen) needed
              exact old.extend (fun _ _ h => h)

theorem fixedStep_grindSites (t : Tables) (q : GameSpec.Domain) (s : MonitorState)
    (valid : CircuitValid t s) (sites : GrindWithin t s.1.circuit)
    (out : Option (GameSpec.Range q) × MonitorState) (ran : out ∈ support ((executeStep tgt) t q s)) :
    GrindWithin t out.2.1.circuit := by
  obtain ⟨s, d, b, advance⟩ := s
  obtain ⟨b, bad⟩ := b
  obtain ⟨same, sound⟩ := valid
  change b = s.circuit.seen at same
  subst b
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [executeStep, mem_support_bind_iff, mem_support_pure_iff] at ran
    obtain ⟨_, _, rfl⟩ := ran; exact sites
  · by_cases room : s.remaining = 0
    · simp only [executeStep, room, if_true, mem_support_pure_iff] at ran
      subst out; exact sites
    · by_cases tag : tagOf q = 3
      · simp only [executeStep, room, if_false, tag, if_true, mem_support_bind_iff, mem_support_pure_iff] at ran
        obtain ⟨_, _, rfl⟩ := ran; exact sites
      · simp only [executeStep, room, tag, if_false, mem_support_bind_iff, mem_support_pure_iff] at ran
        obtain ⟨x, step, rfl⟩ := ran
        exact request_grindSites t q s.circuit sites x.1 (fixedRuns_support t.low t.residual _ _ x step)
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [executeStep, cap, if_true, mem_support_pure_iff] at ran
      subst out; exact sites
    · simp only [executeStep, cap, if_false, mem_support_bind_iff] at ran
      obtain ⟨row, _, step, opened, rest⟩ := ran
      have exposure := sign_grindSites t row.1 s.circuit bad sound sites step opened
      split at rest <;> rw [mem_support_pure_iff] at rest <;> subst out <;> exact exposure

open private coherent_reveal from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem fixedGame_grindSites (t : Tables) (a : F5Adversary) (Q : Nat)
    (out : Option GameOutput × MonitorState) (ran : out ∈ support ((executeGame tgt) t a Q))
    (clear : ¬ MonitorHit t out.2) : GrindWithin t out.2.1.circuit := by
  have traverse {α : Type} (p : OracleComp GameSpec α) (s : MonitorState)
      (valid : CircuitValid t s) (sites : GrindWithin t s.1.circuit)
      (out : Option α × MonitorState) (ran : out ∈ support ((executeRun tgt) t p s))
      (clear : ¬ MonitorHit t out.2) : GrindWithin t out.2.1.circuit := by
    induction p using OracleComp.inductionOn generalizing s with
    | pure x =>
      simp only [executeRun, construct_pure, mem_support_pure_iff] at ran
      subst out; exact sites
    | query_bind q f ih =>
      simp only [executeRun, construct_query_bind, mem_support_bind_iff] at ran
      obtain ⟨⟨response, next⟩, step, tail⟩ := ran
      have preserved := fixedStep_grindSites t q s valid sites _ step
      cases response with
      | none => rw [mem_support_pure_iff] at tail; subst out; exact preserved
      | some x =>
        have hb : next.2.2.1.2 = false := Bool.eq_false_iff.mpr fun bad =>
          clear (executeRun_hit t (f x) next (Or.inr (Or.inr bad)) out tail)
        exact ih x next (fixedStep_circuit t q s valid _ step hb) preserved tail
  refine traverse _ _ ⟨rfl, coherent_reveal (coherent_reveal (coherent_reveal
    (SecBlindGame.initial_coherent decode t.low t.residual) keygenRoot) (topSite7 0)) (topSite7 1)⟩ ?_ out ran clear
  intro a seen _
  exact Or.inl (startSite_of_seen seen)

theorem bounded_chain (d : HMsgDecoded) (l : Fin 4) (c : Fin (htL l)) (step : Nat)
    (bound : step < htW l) :
    BoundedSite (chainAt l.val (htLeafIdx d.pos.val l) c.val step (htTreeAddr d.pos.val l)) := by
  constructor
  · apply bgsBound_other
    simp only [chainAt]
    split <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0PrfWots, w0WotsStep,
      BitVec.toNat_ofNat] <;> omega
  · by_cases zero : step = 0
    · simp only [chainAt, zero, if_true, WotsStepBound, field_at, w0PrfWots, BitVec.toNat_ofNat]
      intro h; omega
    · have hsmall : htW l ≤ 69 := by fin_cases l <;> decide
      have layerSmall : l.val < 16 := l.isLt.trans (by decide)
      rw [chainAt, if_neg zero]
      obtain ⟨_, layer, st⟩ :=
        wotsStep_fields l.val (htLeafIdx d.pos.val l) c.val (step - 1) (htTreeAddr d.pos.val l)
      intro kind m eq
      rw [layer, Nat.mod_eq_of_lt layerSmall] at eq
      have same : m = l := Fin.ext eq.symm
      subst m
      rw [st, Nat.mod_eq_of_lt (by omega : step - 1 < 256)]
      omega

theorem wots_opened (t : Tables) (s : SecBlindGame.State Address) (d : HMsgDecoded)
    (l : Fin 4) (c : Fin (htL l)) (step : Nat) (bound : step < htW l)
    (visible : s.seen (chainAt l.val (htLeafIdx d.pos.val l) c.val step (htTreeAddr d.pos.val l)) ≠ none)
    (sites : GrindWithin t s) :
    ∃ ctr, wotsStop t.low t.residual d l = some ctr ∧ GrindPrefix t s d l ctr ∧
      receiptDigit l (t.residual (wotsWire t.low d l ctr)) c ≤ step := by
  let a := chainAt l.val (htLeafIdx d.pos.val l) c.val step (htTreeAddr d.pos.val l)
  have opened := sites a visible (bounded_chain d l c step bound)
  have header := chain_header l.val (htLeafIdx d.pos.val l) c.val step (htTreeAddr d.pos.val l)
  change headerField a 0 8 ∈ ({5, 24} : Set Nat) at header
  rcases opened with root | ⟨e, k, input⟩ | bgs | ⟨e, k, ctr, stop, known, pos⟩ | ⟨e, k, pre⟩
  · rw [startSite_header root] at header
    exact (by decide : 32 ∉ ({5, 24} : Set Nat)) header |>.elim
  · rw [input] at header
    have other := input_header e k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at header other
    omega
  · exact (chainAt_not_bgs _ _ _ _ _ bgs).elim
  · rcases layerOpens_shape e k _ pos with ⟨col, st, lower, upper, eq⟩ | ⟨j, ix, _, _, _, eq⟩
    · have hmax (l : Fin 4) : htW l ≤ 69 := by fin_cases l <;> decide
      have leafSmall (e : HMsgDecoded) (k : Fin 4) : htLeafIdx e.pos.val k < 4096 :=
        (htLeafIdx_lt_pow e.pos.val k).trans_le (by fin_cases k <;> decide)
      have colSmall (k : Fin 4) (c : Fin (htL k)) : c.val < 256 :=
        c.isLt.trans_le ((htL_le_23 k).trans (by decide))
      obtain ⟨layer, leaf, column, steps, tree⟩ := chainAt_coordinates
        (bound.le.trans ((hmax l).trans (by decide))) (upper.le.trans ((hmax k).trans (by decide))) eq
      rw [Nat.mod_eq_of_lt (l.isLt.trans (by decide : 4 < 16)),
        Nat.mod_eq_of_lt (k.isLt.trans (by decide : 4 < 16))] at layer
      have same : l = k := Fin.ext layer
      subst k
      rw [Nat.mod_eq_of_lt (leafSmall d l), Nat.mod_eq_of_lt (leafSmall e l)] at leaf
      rw [Nat.mod_eq_of_lt (colSmall l c), Nat.mod_eq_of_lt (colSmall l col)] at column
      have sameCol : c = col := Fin.ext column
      subst col
      have wire : wotsWire t.low d l = wotsWire t.low e l := by
        funext j
        simp only [wotsWire, leaf, tree, htInputSite_of_position d e l leaf tree]
      have target : tableCarryTarget t.low d l = tableCarryTarget t.low e l :=
        tableCarryTarget_of_position t.low d e l leaf tree
      have stopping : wotsStop t.low t.residual d l = wotsStop t.low t.residual e l := by
        change findCtrAux (WotsTest t.residual (wotsWire t.low d l) l (tableCarryTarget t.low d l)) _ _ =
          findCtrAux (WotsTest t.residual (wotsWire t.low e l) l (tableCarryTarget t.low e l)) _ _
        rw [wire, target]
      refine ⟨ctr, stopping.trans stop, ?_, ?_⟩
      · intro j hj; rw [wire]; exact known j hj
      · rw [wire, steps]; exact lower
    · rw [eq] at header
      have other := xmss_header k.val j ix (htTreeAddr e.pos.val k)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at header other
      omega
  · exact (preMerkle_no_chain e k l (htLeafIdx d.pos.val l) c.val step
      (htTreeAddr d.pos.val l) pre).elim

end ShrincsGolfCandidate.F5_2871.SecFinish
