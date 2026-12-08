-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecOverlayLaw
import ShrincsGolfCandidate.M167_2832.CapReduce

/-!
# `M167_2832` Detached Game, Part A: Universal Finite Domain & Eager Secrets (`SecDetachedA.lean`)

Zero dependency on `Bgs4.Scheme`. Because `CapReduce.trimmed_ideal_le_plain` already replaces
the capped memoized signer `signIdeal` by `signPlain = signIdealPlain` (at cost `+ 2^-145`),
the detached game works directly with `progWith signPlain` and needs no `overlayRun` or `SignCap`.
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
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt

theorem finite_seed : Finite Seed := by
  let enc : Seed → Fin 2 × Fin D_LAYERS × Fin (2 ^ H_TOTAL) × Fin 1024 × Fin 32 := fun s =>
    match s with
    | .bgs11 pos owner leaf =>
        (0, ⟨0, by decide⟩, pos, ⟨owner.val, lt_trans owner.isLt (by decide)⟩, ⟨leaf.val, lt_trans leaf.isLt (by decide)⟩)
    | .ht l tr lf ci =>
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_28 l.val) (by decide)))
        have hlf : lf.val < 1024 :=
          lt_of_lt_of_le lf.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val))
        have hci : ci.val < 32 := lt_trans (lt_of_lt_of_le ci.isLt (WotsCode.htL_le_22 l.val)) (by decide)
        (1, l, ⟨tr.val, htr⟩, ⟨lf.val, hlf⟩, ⟨ci.val, hci⟩)
  refine Finite.of_injective enc ?_
  intro a b h
  cases a <;> cases b <;> simp only [enc, Prod.mk.injEq] at h
  · rcases h with ⟨_, _, rfl, hown, hlf⟩
    congr 1
    · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hlf)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · rcases h with ⟨_, rfl, htr, hlf, hci⟩
    congr 1
    · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hci)

theorem finite_site : Finite Site := by
  let enc : Site → Fin 8 × Fin BGS_ROUNDS × Fin (2 ^ H_TOTAL) × Fin 1024 × Fin 1024 × Fin 64 × Fin 80 := fun s =>
    match s with
    | .bgsLeaf11 pos owner leaf step =>
        (0, ⟨11, by decide⟩, pos, ⟨owner.val, lt_trans owner.isLt (by decide)⟩,
          ⟨leaf.val, lt_trans leaf.isLt (by decide)⟩, 0, ⟨step.val, lt_trans step.isLt (by decide)⟩)
    | .bgsLeafGL pos lay owner leaf =>
        (1, ⟨lay.val, lt_trans lay.isLt (by decide)⟩, pos,
          ⟨owner.val, lt_of_lt_of_le owner.isLt (le_trans (bgsNumOwners_le_256 lay.val) (by decide))⟩,
          ⟨leaf.val, lt_trans leaf.isLt (by decide)⟩, 0, 0)
    | .bgsEdge pos lay owner d ni step =>
        have hni : ni.val < 1024 :=
          lt_of_lt_of_le ni.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show d.val + 1 ≤ 5 by have := d.isLt; have := bgsRoundL_le_4 lay.val; omega)) (by decide))
        have hd : d.val < 64 := lt_of_lt_of_le d.isLt (le_trans (bgsRoundL_le_4 lay.val) (by decide))
        have hst : step.val < 80 := lt_of_lt_of_le step.isLt (le_trans (bgsRoundCap_le_12 d.isLt) (by decide))
        (2, lay, pos,
          ⟨owner.val, lt_of_lt_of_le owner.isLt (le_trans (bgsNumOwners_le_256 lay.val) (by decide))⟩,
          ⟨ni.val, hni⟩, ⟨d.val, hd⟩, ⟨step.val, hst⟩)
    | .bgsNode pos lay owner d idx =>
        have hidx : idx.val < 1024 :=
          lt_of_lt_of_le idx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show d.val ≤ 4 by have := d.isLt; have := bgsRoundL_le_4 lay.val; omega)) (by decide))
        have hd : d.val < 64 := lt_of_lt_of_le d.isLt (le_trans (bgsRoundL_le_4 lay.val) (by decide))
        (3, lay, pos,
          ⟨owner.val, lt_of_lt_of_le owner.isLt (le_trans (bgsNumOwners_le_256 lay.val) (by decide))⟩,
          ⟨idx.val, hidx⟩, ⟨d.val, hd⟩, 0)
    | .bgsMerkle pos h idx =>
        have hh : h.val < BGS_ROUNDS := lt_trans h.isLt (by decide)
        have hidx : idx.val < 1024 :=
          lt_of_lt_of_le idx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show BGS_U_LOG - 1 - h.val ≤ 4 by unfold BGS_U_LOG; omega)) (by decide))
        (4, ⟨h.val, hh⟩, pos, ⟨idx.val, hidx⟩, 0, 0, 0)
    | .htF l tr lf ci step =>
        have hl : l.val < BGS_ROUNDS := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_28 l.val) (by decide)))
        have hlf : lf.val < 1024 :=
          lt_of_lt_of_le lf.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val))
        have hci : ci.val < 1024 := lt_trans (lt_of_lt_of_le ci.isLt (WotsCode.htL_le_22 l.val)) (by decide)
        have hst : step.val < 80 := lt_of_lt_of_le step.isLt (le_trans (htW_sub_one_le_53 l.val) (by decide))
        (5, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨lf.val, hlf⟩, ⟨ci.val, hci⟩, 0, ⟨step.val, hst⟩)
    | .htLeaf l tr lf =>
        have hl : l.val < BGS_ROUNDS := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_28 l.val) (by decide)))
        have hlf : lf.val < 1024 :=
          lt_of_lt_of_le lf.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val))
        (6, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨lf.val, hlf⟩, 0, 0, 0)
    | .htH l tr h idx =>
        have hl : l.val < BGS_ROUNDS := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_28 l.val) (by decide)))
        have hidx : idx.val < 1024 :=
          lt_of_lt_of_le idx.isLt (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show htHeight l.val - 1 - h.val ≤ 10 by have := htHeight_le_ten l.val; omega))
        have hh : h.val < 64 := lt_trans h.isLt (lt_of_le_of_lt (htHeight_le_ten l.val) (by decide))
        (7, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨idx.val, hidx⟩, 0, ⟨h.val, hh⟩, 0)
  refine Finite.of_injective enc ?_
  intro a b h
  cases a <;> cases b <;> simp only [enc, Prod.mk.injEq] at h
  all_goals try exact absurd h.1 (by decide)
  · rcases h with ⟨_, _, rfl, hown, hlf, _, hst⟩
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, hlay, rfl, hown, hlf, _, _⟩
    have hlayEq : _ = _ := Fin.ext (Fin.mk.inj hlay)
    subst hlayEq
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hlf)
  · rcases h with ⟨_, rfl, rfl, hown, hni, hd, hst⟩
    have hdEq : _ = _ := Fin.ext (Fin.mk.inj hd)
    subst hdEq
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hni)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, rfl, rfl, hown, hidx, hd, _⟩
    have hdEq : _ = _ := Fin.ext (Fin.mk.inj hd)
    subst hdEq
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hidx)
  · rcases h with ⟨_, hh, rfl, hidx, _, _, _⟩
    have hhEq : _ = _ := Fin.ext (Fin.mk.inj hh)
    subst hhEq
    congr 1; exact Fin.ext (Fin.mk.inj hidx)
  · rcases h with ⟨_, hl, htr, hlf, hci, _, hst⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    congr 1; · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hci)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, hl, htr, hlf, _, _, _⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    congr 1; · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
  · rcases h with ⟨_, hl, htr, hidx, _, hh, _⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    have htrEq : _ = _ := Fin.ext (Fin.mk.inj htr)
    have hhEq : _ = _ := Fin.ext (Fin.mk.inj hh)
    subst htrEq; subst hhEq
    congr 1; exact Fin.ext (Fin.mk.inj hidx)

theorem finite_wotsLeaf : Finite WotsLeaf := by
  let enc : WotsLeaf → Fin D_LAYERS × Fin (2 ^ 28) × Fin 1024 := fun w =>
    have htr : w.tree.val < 2 ^ 28 :=
      lt_of_lt_of_le w.tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (htTreeBits_le_28 w.l.val))
    have hlf : w.leaf.val < 1024 :=
      lt_of_lt_of_le w.leaf.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten w.l.val))
    (w.l, ⟨w.tree.val, htr⟩, ⟨w.leaf.val, hlf⟩)
  refine Finite.of_injective enc ?_
  intro a b h
  rcases a with ⟨la, ta, lfa⟩; rcases b with ⟨lb, tb, lfb⟩
  simp only [enc, Prod.mk.injEq] at h
  rcases h with ⟨rfl, htr, hlf⟩
  congr 1
  · exact Fin.ext (Fin.mk.inj htr)
  · exact Fin.ext (Fin.mk.inj hlf)

/-- Noncomputable finite set of all elements of a `Finite` type. -/
noncomputable def finsetUniv (α : Type) [Finite α] : Finset α :=
  (Set.finite_univ : (Set.univ : Set α).Finite).toFinset

theorem mem_finsetUniv {α : Type} [Finite α] (x : α) : x ∈ finsetUniv α := by
  simp [finsetUniv]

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

theorem wireHMsg_mem_hmsgDomain (r : RVal) (m : Message) : wireHMsg r m ∈ hmsgDomain := by
  unfold hmsgDomain
  exact Finset.mem_image.mpr ⟨(r, m), mem_finsetUniv _, rfl⟩

/-- **Universal finite query domain** for `M167_2832`'s detached game (`progWith signPlain`). -/
noncomputable def allDomain (Q : Nat) (adv : Adversary M167Sizes) : Finset Query :=
  footprint (gameTrimmed (progWith signPlain) Q adv) ∪
    ((finsetUniv PublicKey).biUnion fun pk => interactFootprint (adv pk) Q ∪ verifyFootprint pk Q) ∪
    ((@finsetUniv Site finite_site).image fun s => siteQuery s (List.replicate (parents s).length 0)) ∪
    ((@finsetUniv Seed finite_seed).image fun s => seedPrfQuery 0 s) ∪
    ((@finsetUniv WotsLeaf finite_wotsLeaf).image fun w => wireHWots w.l.val w.tree.val w.leaf.val 0 0 0) ∪
    hmsgDomain

theorem hmsgDomain_subset_allDomain (Q : Nat) (adv : Adversary M167Sizes) :
    hmsgDomain ⊆ allDomain Q adv := by
  intro q hq; unfold allDomain; exact Finset.mem_union_right _ hq

theorem wireHMsg_mem_allDomain (Q : Nat) (adv : Adversary M167Sizes) (r : RVal) (m : Message) :
    wireHMsg r m ∈ allDomain Q adv :=
  hmsgDomain_subset_allDomain Q adv (wireHMsg_mem_hmsgDomain r m)

theorem footprint_gameTrimmed_subset_allDomain (Q : Nat) (adv : Adversary M167Sizes) :
    footprint (gameTrimmed (progWith signPlain) Q adv) ⊆ allDomain Q adv := by
  unfold allDomain; intro q hq; simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))

theorem interactFootprint_subset_allDomain (Q : Nat) (adv : Adversary M167Sizes) (pk : PublicKey) :
    interactFootprint (adv pk) Q ⊆ allDomain Q adv := by
  unfold allDomain; intro q hq; simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨pk, mem_finsetUniv pk, Or.inl hq⟩))))

theorem verifyFootprint_subset_allDomain (Q : Nat) (adv : Adversary M167Sizes) (pk : PublicKey) :
    verifyFootprint pk Q ⊆ allDomain Q adv := by
  unfold allDomain; intro q hq; simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨pk, mem_finsetUniv pk, Or.inr hq⟩))))

theorem mem_listSite_allDomain (Q : Nat) (adv : Adversary M167Sizes) (s : Site) :
    s ∈ listSite (allDomain Q adv) := by
  rw [mem_listSite]
  have hqMem : siteQuery s (List.replicate (parents s).length 0) ∈ allDomain Q adv := by
    unfold allDomain; simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, @mem_finsetUniv Site finite_site s, rfl⟩)))
  exact mem_domSite_of_frame hqMem (frame_siteQuery s _ (List.length_replicate))

theorem mem_listSeed_allDomain (Q : Nat) (adv : Adversary M167Sizes) (sd : Seed) :
    sd ∈ listSeed (allDomain Q adv) := by
  rw [mem_listSeed]
  have hqMem : seedPrfQuery 0 sd ∈ allDomain Q adv := by
    unfold allDomain; simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inr ⟨sd, @mem_finsetUniv Seed finite_seed sd, rfl⟩))
  cases sd with
  | bgs11 pos owner leaf =>
    have hlf4 : leaf.val < 4 := leaf.isLt
    have hprf := prfFrame_wireBgsPrf 0 pos owner ⟨leaf.val / 2, by omega⟩
    have hqEq : seedPrfQuery 0 (.bgs11 pos owner leaf) = wireBgsPrf pos.val 11 owner.val (leaf.val / 2) 0 := rfl
    rw [hqEq] at hqMem
    have hm := mem_domSeed_of_prfFrame hqMem hprf
    by_cases hev : leaf.val % 2 = 0
    · have hc : (⟨2 * (leaf.val / 2), by omega⟩ : Fin 4) = leaf := Fin.ext (by dsimp only; omega)
      simpa [hc] using hm.1
    · have hc : (⟨2 * (leaf.val / 2) + 1, by omega⟩ : Fin 4) = leaf := Fin.ext (by dsimp only; omega)
      have h2 := hm.2 (.bgs11 pos owner ⟨2 * (leaf.val / 2) + 1, by omega⟩) rfl
      simpa [hc] using h2
  | ht l tr lf ci =>
    have hp : ci.val / 2 < (htL l.val + 1) / 2 := by have := ci.isLt; omega
    have hprf := prfFrame_wirePrfHt 0 l tr lf ⟨ci.val / 2, hp⟩
    have hqEq : seedPrfQuery 0 (.ht l tr lf ci) = wirePrfHt l.val tr.val lf.val (ci.val / 2) 0 := rfl
    rw [hqEq] at hqMem
    have hm := mem_domSeed_of_prfFrame hqMem hprf
    by_cases hev : ci.val % 2 = 0
    · have hc : (⟨2 * (ci.val / 2), by have := ci.isLt; omega⟩ : Fin (htL l.val)) = ci := Fin.ext (by dsimp only; omega)
      simpa [hc] using hm.1
    · have h1 : 2 * (ci.val / 2) + 1 < htL l.val := by have := ci.isLt; omega
      have hc : (⟨2 * (ci.val / 2) + 1, h1⟩ : Fin (htL l.val)) = ci := Fin.ext (by dsimp only; omega)
      have h2 := hm.2 (.ht l tr lf ⟨2 * (ci.val / 2) + 1, h1⟩) (by simp [h1])
      simpa [hc] using h2

theorem mem_listWots_allDomain (Q : Nat) (adv : Adversary M167Sizes) (w : WotsLeaf) :
    w ∈ listWots (allDomain Q adv) := by
  rw [mem_listWots]
  have hqMem : wireHWots w.l.val w.tree.val w.leaf.val 0 0 0 ∈ allDomain Q adv := by
    unfold allDomain; simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨w, @mem_finsetUniv WotsLeaf finite_wotsLeaf w, rfl⟩)
  exact mem_domWots_of_wotsFrame hqMem (wotsFrame_wireHWots w 0 0 0)

theorem mem_listMsg_allDomain (Q : Nat) (adv : Adversary M167Sizes) (m : Message) :
    m ∈ listMsg (allDomain Q adv) := by
  rw [mem_listMsg]
  exact mem_domMsg_of_hMsgFrame (wireHMsg_mem_allDomain Q adv 0 m) (hMsgFrame_wireHMsg 0 m)

theorem footprint_bind_subset {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (x : α) (hx : x ∈ support p) :
    footprint (k x) ⊆ footprint (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx; simp only [pure_bind]; exact Finset.Subset.refl _
  | query_bind q f ih =>
    rw [mem_support_bind_iff] at hx
    rcases hx with ⟨v, _, hv⟩
    rw [bind_assoc]
    intro r hr
    cases q with
    | inl coin => exact (mem_footprint_query_inl coin _ r).mpr ⟨v, ih v hv hr⟩
    | inr hq => exact (mem_footprint_query_inr hq _ r).mpr (Or.inr ⟨v, ih v hv hr⟩)

theorem simulateQ_fixed_congr_on_footprint {α : Type} {h1 h2 : Hash}
    (p : OracleComp World α) (hag : ∀ q ∈ footprint p, h1 q = h2 q) :
    simulateQ (fixed h1) p = simulateQ (fixed h2) p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
    cases q with
    | inl coin =>
      change (query (spec := unifSpec) coin >>= fun v => simulateQ (fixed h1) (k v)) =
        (query (spec := unifSpec) coin >>= fun v => simulateQ (fixed h2) (k v))
      congr 1; funext v
      exact ih v (fun r hr => hag r ((mem_footprint_query_inl coin k r).mpr ⟨v, hr⟩))
    | inr hq =>
      have heq : h1 hq = h2 hq := hag hq ((mem_footprint_query_inr hq k hq).mpr (Or.inl rfl))
      change (pure (h1 hq) >>= fun v => simulateQ (fixed h1) (k v)) =
        (pure (h2 hq) >>= fun v => simulateQ (fixed h2) (k v))
      simp only [pure_bind, ← heq]
      exact ih (h1 hq) (fun r hr => hag r ((mem_footprint_query_inr hq k r).mpr (Or.inr ⟨h1 hq, hr⟩)))

theorem simulateQ_fixed_liftProb {α : Type} (h : Hash) (p : ProbComp α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind coin k ih =>
    change simulateQ (fixed h) ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => liftM (k x)) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    change (query (spec := unifSpec) coin >>= fun x => simulateQ (fixed h) (liftM (k x) : OracleComp World α)) = _
    simp_rw [ih]; rfl

theorem mem_support_liftProb {α : Type} (p : ProbComp α) {x : α} (hx : x ∈ support p) :
    x ∈ support (liftM p : OracleComp World α) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hx
  | query_bind coin k ih =>
    rw [mem_support_bind_iff] at hx
    rcases hx with ⟨v, hv, hkv⟩
    change x ∈ support ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun u => liftM (k u))
    rw [mem_support_bind_iff]
    exact ⟨v, by simp, ih v hkv⟩

theorem evalSPMF_bind_congr_support {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (h : ∀ x ∈ support mx, 𝒮[f x] = 𝒮[g x]) :
    𝒮[mx >>= f] = 𝒮[mx >>= g] :=
  bind_law_on_support mx f g h

theorem sampleFullSecretsForSk_sk_eq {mFts mWots : Nat} (D : Finset Query) (sk : SecretKey)
    {ω : FullSecrets mFts mWots} (hω : ω ∈ support (sampleFullSecretsForSk mFts mWots D sk)) :
    ω.sk = sk := by
  unfold sampleFullSecretsForSk at hω
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hω
  rcases hω with ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  rfl

/-- Replace the shared lazy random oracle of the trimmed plain game by eager
    `ω ← sampleFullSecrets M_FTS M_WOTS (allDomain Q adv)` and `g ← tableDraw (allDomain Q adv)`. -/
theorem trimmed_plain_eq_realOnSecrets (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] =
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
        tableDraw (allDomain Q adv) >>= fun g =>
        simulateQ (fixed (fullOverlay (extend (allDomain Q adv) ∅ g) ω))
          (gameTrimmedWithSk (progWith signPlain) Q adv ω.sk)] := by
  set D := allDomain Q adv
  rw [← probOutput_evalSPMF, shared_eager (gameTrimmed (progWith signPlain) Q adv) D
      (footprint_gameTrimmed_subset_allDomain Q adv) ∅]
  have hStep1 :
      𝒮[tableDraw D >>= fun g => simulateQ (fixed (extend D ∅ g)) (gameTrimmed (progWith signPlain) Q adv)] =
      𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
        simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk (progWith signPlain) Q adv sk)] := by
    have hgm : ∀ g : D → BitVec 256,
        simulateQ (fixed (extend D ∅ g)) (gameTrimmed (progWith signPlain) Q adv) =
        (($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
          simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk (progWith signPlain) Q adv sk)) := by
      intro g; unfold gameTrimmed; rw [simulateQ_bind, simulateQ_fixed_liftProb]
    simp_rw [hgm]
    exact evalSPMF_bind_bind_swap _ _ _
  rw [hStep1]
  have hStep2 :
      𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
        simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk (progWith signPlain) Q adv sk)] =
      𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω => tableDraw D >>= fun g =>
        simulateQ (fixed (fullOverlay (extend D ∅ g) ω)) (gameTrimmedWithSk (progWith signPlain) Q adv ω.sk)] := by
    unfold sampleFullSecrets
    simp only [bind_assoc]
    apply evalSPMF_bind_congr' _; intro sk
    rw [← fullOverlay_law M_WOTS_le_pow24 D sk
      (fun t => simulateQ (fixed (extend D ∅ t)) (gameTrimmedWithSk (progWith signPlain) Q adv sk))]
    apply evalSPMF_bind_congr_support; intro ω hω
    have hskEq : ω.sk = sk := sampleFullSecretsForSk_sk_eq D sk hω
    rw [hskEq]
    apply evalSPMF_bind_congr' _; intro g
    have hfpSub : footprint (gameTrimmedWithSk (progWith signPlain) Q adv sk) ⊆ D := by
      have hskMem : sk ∈ support (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) :=
        mem_support_liftProb ($ᵗ SecretKey) (by simp)
      have hsub1 : footprint (gameTrimmedWithSk (progWith signPlain) Q adv sk) ⊆
          footprint (gameTrimmed (progWith signPlain) Q adv) :=
        footprint_bind_subset (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey)
          (gameTrimmedWithSk (progWith signPlain) Q adv) sk hskMem
      exact hsub1.trans (footprint_gameTrimmed_subset_allDomain Q adv)
    have hsimEq :
        simulateQ (fixed (extend D ∅ (fun q : D => fullOverlay (extend D ∅ g) ω q.val)))
          (gameTrimmedWithSk (progWith signPlain) Q adv sk) =
        simulateQ (fixed (fullOverlay (extend D ∅ g) ω))
          (gameTrimmedWithSk (progWith signPlain) Q adv sk) := by
      apply simulateQ_fixed_congr_on_footprint
      intro q hq
      have hqD : q ∈ D := hfpSub hq
      simp [extend, hqD]
    rw [hsimEq]
  rw [hStep2, probOutput_evalSPMF]

/-- Trimming + CapReduce (`+ 2^-145`) + Eager Secrets: real experiment bounded by eager plain game. -/
theorem real_le_realOnSecrets_plus_cap (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
        tableDraw (allDomain Q adv) >>= fun g =>
        simulateQ (fixed (fullOverlay (extend (allDomain Q adv) ∅ g) ω))
          (gameTrimmedWithSk (progWith signPlain) Q adv ω.sk)] +
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := by
  calc Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv]
      ≤ Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] := real_le_trimmed adv Q
    _ ≤ Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := trimmed_ideal_le_plain adv Q
    _ = _ := by rw [trimmed_plain_eq_realOnSecrets]

end ShrincsGolfCandidate.M167_2832.SecDetached
