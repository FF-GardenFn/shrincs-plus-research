import ShrincsGolfCandidate.M167_2832.SecOverlayLaw
import ShrincsGolfCandidate.M167_2832.CapReduce
import ShrincsGolfCandidate.M167_2832.SecHonest
import ShrincsGolfCandidate.M167_2832.BudgetsPad
import ShrincsGolfCandidate.Bgs4.Security.WaveD.WaveDKernel

/-!
# `M167_2832` Detached Game, Part A: Universal Finite Domain & Eager Secrets (`SecDetachedA.lean`)

The finite table covers the capped and plain games and the structural tests for every
key. The good-key test stays inside the continuation of the table-law equality.
-/

namespace ShrincsGolfCandidate.M167_2832.SecDetached

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes tableDraw extend idealProgram)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.CapReduce
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt

theorem finite_seed : Finite Seed := sorry

theorem finite_site : Finite Site := sorry

theorem finite_wotsLeaf : Finite WotsLeaf := sorry

/-- Noncomputable finite set of all elements of a `Finite` type. -/
noncomputable def finsetUniv (α : Type) [Finite α] : Finset α :=
  (Set.finite_univ : (Set.univ : Set α).Finite).toFinset

theorem mem_finsetUniv {α : Type} [Finite α] (x : α) : x ∈ finsetUniv α := sorry

/-- All queries reachable by `adv` across all coin/hash/sign responses within budget `rem`. -/
noncomputable def interactFootprint {α : Type} :
    OracleComp (World + SigningSpec M167Sizes) α → Nat → Finset Query :=
  OracleComp.construct
    (fun _ _ => ∅)
    (fun q _ tails rem =>
      match q with
      | .inl (.inl coin) => (finsetUniv (unifSpec.Range coin)).biUnion (fun x => tails x rem)
      | .inl (.inr hq) =>
          if rem = 0 then ∅
          else insert hq ((finsetUniv (BitVec 256)).biUnion (fun ans => tails ans (rem - 1)))
      | .inr _ =>
          if rem = 0 then ∅
          else (finsetUniv (Option CompactSig)).biUnion (fun osig => tails osig (rem - 1)))

/-- All queries reachable by `cut (fun _ => 1) (idealProgram .verify (msg, pk, sig)) rem`. -/
noncomputable def verifyFootprint (pk : PublicKey) (rem : Nat) : Finset Query :=
  (finsetUniv Message).biUnion fun msg =>
    (finsetUniv CompactSig).biUnion fun sig =>
      footprint (liftM (cut (fun _ => 1) (idealProgram .verify (msg, pk, sig)) rem) : OracleComp World _)

/-- All `H_msg` queries `wireHMsg r m` (97-bit `r`). -/
noncomputable def hmsgDomain : Finset Query :=
  (finsetUniv (RVal × Message)).image fun p => wireHMsg p.1 p.2

theorem wireHMsg_mem_hmsgDomain (r : RVal) (m : Message) : wireHMsg r m ∈ hmsgDomain := sorry

/-- Union over physical headers, not over dense position ranks. It is harmless to
cover more programs than are tested by `Scheme.PadGood`. -/
noncomputable def padDomain : Finset Query := by
  classical
  exact (finsetUniv SecretKey).biUnion fun sk =>
    (finsetUniv TreeKey).biUnion fun k => Budgets.padFootprint sk k.1.val k.2.val

/-- Include even the synthetic lower-root row for every ordered pair. This is a
finite domain, not an enumeration performed during elaboration. -/
noncomputable def pairFrameDomain : Finset Query := by
  classical
  exact (@finsetUniv Site finite_site).biUnion fun s =>
    (finsetUniv (Node × Node)).image fun ab => siteQuery s [ab.1, ab.2]

noncomputable def comparisonDomain (Q : Nat) (adv : Adversary M167Sizes) : Finset Query :=
  (pairFrameDomain ∪ padDomain) ∪ Budgets.Q_fts ∪ Budgets.Q_ht ∪ footprint (gameTrimmed idealProgram Q adv)

/-- **Universal finite query domain** for `M167_2832`'s detached game (`progWith signPlain`). -/
noncomputable def allDomain (Q : Nat) (adv : Adversary M167Sizes) : Finset Query :=
  (comparisonDomain Q adv ∪ footprint (gameTrimmed (progWith signPlain) Q adv)) ∪
    ((finsetUniv PublicKey).biUnion fun pk => interactFootprint (adv pk) Q ∪ verifyFootprint pk Q) ∪
    ((@finsetUniv Site finite_site).image fun s => siteQuery s (List.replicate (parents s).length 0)) ∪
    ((@finsetUniv Seed finite_seed).image fun s => seedPrfQuery 0 s) ∪
    ((@finsetUniv WotsLeaf finite_wotsLeaf).image fun w => wireHWots w.l.val w.tree.val w.leaf.val 0 0 0) ∪
    hmsgDomain

theorem hmsgDomain_subset_allDomain (Q : Nat) (adv : Adversary M167Sizes) :
    hmsgDomain ⊆ allDomain Q adv := sorry

theorem wireHMsg_mem_allDomain (Q : Nat) (adv : Adversary M167Sizes) (r : RVal) (m : Message) :
    wireHMsg r m ∈ allDomain Q adv := sorry

theorem footprint_gameTrimmed_subset_allDomain (Q : Nat) (adv : Adversary M167Sizes) :
    footprint (gameTrimmed (progWith signPlain) Q adv) ⊆ allDomain Q adv := sorry

theorem comparisonDomain_subset_allDomain (Q : Nat) (adv : Adversary M167Sizes) :
    comparisonDomain Q adv ⊆ allDomain Q adv := sorry

theorem allDomain_covers_pad (Q : Nat) (adv : Adversary M167Sizes) (sk : SecretKey) (k : TreeKey) :
    Budgets.padFootprint sk k.1.val k.2.val ⊆ allDomain Q adv := sorry

theorem allDomain_covers_pair_frame (Q : Nat) (adv : Adversary M167Sizes) (s : Site) (a b : Node) :
    siteQuery s [a,b] ∈ allDomain Q adv := sorry

theorem interactFootprint_subset_allDomain (Q : Nat) (adv : Adversary M167Sizes) (pk : PublicKey) :
    interactFootprint (adv pk) Q ⊆ allDomain Q adv := sorry

theorem verifyFootprint_subset_allDomain (Q : Nat) (adv : Adversary M167Sizes) (pk : PublicKey) :
    verifyFootprint pk Q ⊆ allDomain Q adv := sorry

theorem mem_listSite_allDomain (Q : Nat) (adv : Adversary M167Sizes) (s : Site) :
    s ∈ listSite (allDomain Q adv) := sorry

theorem mem_listSeed_allDomain (Q : Nat) (adv : Adversary M167Sizes) (sd : Seed) :
    sd ∈ listSeed (allDomain Q adv) := sorry

theorem mem_listWots_allDomain (Q : Nat) (adv : Adversary M167Sizes) (w : WotsLeaf) :
    w ∈ listWots (allDomain Q adv) := sorry

theorem mem_listMsg_allDomain (Q : Nat) (adv : Adversary M167Sizes) (m : Message) :
    m ∈ listMsg (allDomain Q adv) := sorry

theorem allDomain_containsRepsZ (Q : Nat) (adv : Adversary M167Sizes) :
    ContainsRepsZ (allDomain Q adv) := sorry

theorem footprint_bind_subset {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (x : α) (hx : x ∈ support p) :
    footprint (k x) ⊆ footprint (p >>= k) := sorry

theorem simulateQ_fixed_congr_on_footprint {α : Type} {h1 h2 : Hash}
    (p : OracleComp World α) (hag : ∀ q ∈ footprint p, h1 q = h2 q) :
    simulateQ (fixed h1) p = simulateQ (fixed h2) p := sorry

theorem simulateQ_fixed_liftProb {α : Type} (h : Hash) (p : ProbComp α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = p := sorry

theorem mem_support_liftProb {α : Type} (p : ProbComp α) {x : α} (hx : x ∈ support p) :
    x ∈ support (liftM p : OracleComp World α) := sorry

theorem evalSPMF_bind_congr_support {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (h : ∀ x ∈ support mx, 𝒮[f x] = 𝒮[g x]) :
    𝒮[mx >>= f] = 𝒮[mx >>= g] := sorry

theorem sampleFullSecretsForSk_sk_eq {mFts mWots : Nat} (D : Finset Query) (sk : SecretKey)
    {ω : FullSecrets mFts mWots} (hω : ω ∈ support (sampleFullSecretsForSkZ mFts mWots D sk)) :
    ω.sk = sk := sorry

/-- Kill a win outside a mask. This is a subprobability of winning in the
original key/table distribution; neither the key nor a table is resampled. -/
noncomputable def maskWin (P : Prop) (p : ProbComp Bool) : ProbComp Bool := by
  classical exact if P then p else pure false

private theorem sk_eager (programs : Programs M167Sizes) (Q : Nat) (adv : Adversary M167Sizes)
    (D : Finset Query) (hd : footprint (gameTrimmed programs Q adv) ⊆ D) :
    Pr[= true | (simulateQ shared (gameTrimmed programs Q adv)).run' ∅] =
    Pr[= true | ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
      simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk programs Q adv sk)] := sorry

private theorem overlay_plain_law (Q : Nat) (adv : Adversary M167Sizes)
    (P : SecretKey → Hash → Prop) (T : FullSecrets M_FTS M_WOTS → Prop)
    (mask : ∀ sk ω, ω ∈ support (sampleFullSecretsForSkZ M_FTS M_WOTS (allDomain Q adv) sk) →
      ∀ g : (allDomain Q adv) → BitVec 256,
        P sk (extend (allDomain Q adv) ∅ (fun q =>
          fullOverlayZ (extend (allDomain Q adv) ∅ g) ω q.val)) ↔ T ω) :
    Pr[= true | ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
      tableDraw (allDomain Q adv) >>= fun g => maskWin (P sk (extend (allDomain Q adv) ∅ g))
        (simulateQ (fixed (extend (allDomain Q adv) ∅ g)) (gameTrimmedWithSk (progWith signPlain) Q adv sk))] =
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
      tableDraw (allDomain Q adv) >>= fun g => maskWin (T ω)
        (simulateQ (fixed (fullOverlayZ (extend (allDomain Q adv) ∅ g) ω))
          (gameTrimmedWithSk (progWith signPlain) Q adv ω.sk))] := sorry

/-- An unmasked table identity still holds. Only the masked identity below is
used in the transfer to the detached experiment. -/
theorem trimmed_plain_eq_realOnSecrets (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] =
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
        tableDraw (allDomain Q adv) >>= fun g =>
        simulateQ (fixed (fullOverlayZ (extend (allDomain Q adv) ∅ g) ω))
          (gameTrimmedWithSk (progWith signPlain) Q adv ω.sk)] := sorry

noncomputable def trimmedPlainGood (Q : Nat) (adv : Adversary M167Sizes) : ProbComp Bool :=
  ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw (allDomain Q adv) >>= fun g =>
    let h := extend (allDomain Q adv) ∅ g
    maskWin (Scheme.PadGood h sk) (simulateQ (fixed h) (gameTrimmedWithSk (progWith signPlain) Q adv sk))

noncomputable def realOnSecretsGood (Q : Nat) (adv : Adversary M167Sizes) : ProbComp Bool :=
  sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
    tableDraw (allDomain Q adv) >>= fun g => maskWin (SecHonest.PadGood ω.record)
      (simulateQ (fixed (fullOverlayZ (extend (allDomain Q adv) ∅ g) ω))
        (gameTrimmedWithSk (progWith signPlain) Q adv ω.sk))

theorem trimmed_plain_good_eq_realOnSecrets_good (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[= true | trimmedPlainGood Q adv] = Pr[= true | realOnSecretsGood Q adv] := sorry

private theorem dyadic_fr (n : Nat) : ENNReal.ofReal ((1/2 : ℝ)^n) = fr 1 (2^n) := sorry

/-- Pointwise trimming drops real hash costs; the key-wide failure and the
good-key cap disagreement are each charged once, before the overlay. -/
theorem real_le_trimmedPlainGood_plus_cap_pad (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | trimmedPlainGood Q adv] + fr 1 (2^145) + fr 1 (2^157) := sorry

theorem real_le_realOnSecrets_plus_cap (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | realOnSecretsGood Q adv] + fr 1 (2^145) + fr 1 (2^157) := sorry

end ShrincsGolfCandidate.M167_2832.SecDetached
