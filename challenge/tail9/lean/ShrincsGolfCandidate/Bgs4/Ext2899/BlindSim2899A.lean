import ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899Sign
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.OverlayLaw

/-!
# EXT-15B · `BlindSim2899A.lean`: §5a, the universal finite domain and `trimmed_eq_realOnSecrets`

Port of Wave D's `BlindGame.lean` §5a onto EXT-13's §4c (`fullOverlay`, `fullOverlay_law`), for any sign program
`sgn` (`progWith sgn`, `BlindSim2899Sign.lean`).

Changes from Wave D:
* `allDomain sgn Q adv` also contains `signFootprint sgn`, every query any run of `sgn (sk, msg)` can make (over all
  `sk`, `msg` and oracle answers). §5b's detached game runs the sign program itself on the planted secrets, so its
  footprint is covered without any analysis of the sign program's queries.
* `H_msg` queries are `wireHMsg r m` with 97-bit `r : RVal`.
* `finite_site`'s step bounds use local copies of Circuit's private `bgsCap ≤ 9` / `htL ≤ 24`.

§5a uses no fact about the sign program: `trimmed_eq_realOnSecrets` holds for every `sgn`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal verifyIdeal footprint tableDraw extend

private theorem bgsCap_le_nine' (d : Nat) : bgsCap d ≤ 9 := by
  rcases d with _ | _ | _ | _ | _ | _ | n <;> simp [bgsCap]

private theorem htL_le_24' (l : Nat) : htL l ≤ 24 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

private theorem finite_seed : Finite Seed := by
  let enc : Seed → Fin 2 × Fin BGS_R × Fin (2 ^ H_TOTAL) × Fin 1024 × Fin BGS_T := fun s =>
    match s with
    | .bgs pos layer owner leaf =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        (0, layer, pos, ⟨owner.val, hown⟩, leaf)
    | .ht l tr lf ci =>
        have hl : l.val < BGS_R := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_28 l.val) (by decide)))
        have hlf : lf.val < 1024 :=
          lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
        have hci : ci.val < BGS_T := lt_trans (lt_of_lt_of_le ci.isLt (htL_le_24' l.val)) (by decide)
        (1, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨lf.val, hlf⟩, ⟨ci.val, hci⟩)
  refine Finite.of_injective enc ?_
  intro a b h
  cases a <;> cases b <;> simp only [enc, Prod.mk.injEq] at h
  · rcases h with ⟨_, rfl, rfl, hown, rfl⟩
    congr 1; exact Fin.ext (Fin.mk.inj hown)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · rcases h with ⟨_, hl, htr, hlf, hci⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    congr 1
    · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hci)

private theorem finite_site : Finite Site := by
  let enc : Site → Fin 8 × Fin BGS_R × Fin (2 ^ H_TOTAL) × Fin 1024 × Fin 1024 × Fin 64 × Fin 80 := fun s =>
    match s with
    | .bgsLeafChain pos layer owner leaf step =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        have hlf : leaf.val < 1024 := lt_trans leaf.isLt (by decide)
        have hst : step.val < 80 := lt_trans step.isLt (by decide)
        (0, layer, pos, ⟨owner.val, hown⟩, ⟨leaf.val, hlf⟩, 0, ⟨step.val, hst⟩)
    | .bgsLeaf pos layer owner leaf =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        have hlf : leaf.val < 1024 := lt_trans leaf.isLt (by decide)
        (1, layer, pos, ⟨owner.val, hown⟩, ⟨leaf.val, hlf⟩, 0, 0)
    | .bgsEdgeChain pos layer owner depth nodeIdx step =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        have hni : nodeIdx.val < 1024 :=
          lt_of_lt_of_le nodeIdx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show depth.val + 1 ≤ 10 by have := depth.isLt; unfold BGS_L at *; omega)) (by decide))
        have hd : depth.val < 64 := lt_trans depth.isLt (by decide)
        have hst : step.val < 80 := lt_trans (lt_of_lt_of_le step.isLt (bgsCap_le_nine' depth.val)) (by decide)
        (2, layer, pos, ⟨owner.val, hown⟩, ⟨nodeIdx.val, hni⟩, ⟨depth.val, hd⟩, ⟨step.val, hst⟩)
    | .bgsNode pos layer owner depth nodeIdx =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        have hni : nodeIdx.val < 1024 :=
          lt_of_lt_of_le nodeIdx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show depth.val ≤ 10 by have := depth.isLt; unfold BGS_L at *; omega)) (by decide))
        have hd : depth.val < 64 := lt_trans depth.isLt (by decide)
        (3, layer, pos, ⟨owner.val, hown⟩, ⟨nodeIdx.val, hni⟩, ⟨depth.val, hd⟩, 0)
    | .bgsMerkle pos h idx =>
        have hh : h.val < BGS_R := lt_trans h.isLt (by decide)
        have hidx : idx.val < 1024 :=
          lt_of_lt_of_le idx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show BGS_U - 1 - h.val ≤ 10 by unfold BGS_U at *; omega)) (by decide))
        (4, ⟨h.val, hh⟩, pos, ⟨idx.val, hidx⟩, 0, 0, 0)
    | .htF l tr lf ci step =>
        have hl : l.val < BGS_R := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_28 l.val) (by decide)))
        have hlf : lf.val < 1024 :=
          lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
        have hci : ci.val < 1024 := lt_trans (lt_of_lt_of_le ci.isLt (htL_le_24' l.val)) (by decide)
        have hst : step.val < 80 := lt_of_lt_of_le step.isLt (le_trans (htW_sub_one_le_79 l.val) (by decide))
        (5, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨lf.val, hlf⟩, ⟨ci.val, hci⟩, 0, ⟨step.val, hst⟩)
    | .htLeaf l tr lf =>
        have hl : l.val < BGS_R := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_28 l.val) (by decide)))
        have hlf : lf.val < 1024 :=
          lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
        (6, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨lf.val, hlf⟩, 0, 0, 0)
    | .htH l tr h idx =>
        have hl : l.val < BGS_R := lt_trans l.isLt (by decide)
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
  · rcases h with ⟨_, rfl, rfl, hown, hlf, _, hst⟩
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, rfl, rfl, hown, hlf, _, _⟩
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hlf)
  · rcases h with ⟨_, rfl, rfl, hown, hni, hd, hst⟩
    have hdEq : _ = _ := Fin.ext (Fin.mk.inj hd)
    subst hdEq
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hni)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, rfl, rfl, hown, hni, hd, _⟩
    have hdEq : _ = _ := Fin.ext (Fin.mk.inj hd)
    subst hdEq
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hni)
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

private theorem finite_wotsLeaf : Finite WotsLeaf := by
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

/-- Noncomputable finite set of all elements of a `Finite` type (never evaluated by kernel). -/
noncomputable def finsetUniv (α : Type) [Finite α] : Finset α :=
  (Set.finite_univ : (Set.univ : Set α).Finite).toFinset

theorem mem_finsetUniv {α : Type} [Finite α] (x : α) : x ∈ finsetUniv α := by
  simp [finsetUniv]

/-- All queries reachable by `adv` across all coin/hash/sign responses within budget `rem`. -/
noncomputable def interactFootprint {α : Type} :
    OracleComp (World + SigningSpec bgs4Sizes) α → Nat → Finset Query :=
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
          else (finsetUniv (Option (Bytes S_BYTES))).biUnion (fun osig => tails osig (rem - 1)))

/-- All queries reachable by `cut (fun _ => 1) (verifyIdeal (msg, pk, sig)) rem` across all `(msg, sig)`. -/
noncomputable def verifyFootprint (pk : PublicKey) (rem : Nat) : Finset Query :=
  (finsetUniv Message).biUnion fun msg =>
    (finsetUniv (Bytes S_BYTES)).biUnion fun sig =>
      footprint (liftM (cut (fun _ => 1) (verifyIdeal (msg, pk, sig)) rem) : OracleComp World _)

/-- All queries any run of the sign program `sgn` can make, over every key, message and oracle answer. -/
noncomputable def signFootprint (sgn : SignProg) : Finset Query :=
  (finsetUniv (SecretKey × Message)).biUnion fun x =>
    footprint (liftM (sgn x) : OracleComp World _)

/-- All `H_msg` queries `wireHMsg r m` (97-bit `r`). -/
noncomputable def hmsgDomain : Finset Query :=
  (finsetUniv (RVal × Message)).image fun p => wireHMsg p.1 p.2

theorem wireHMsg_mem_hmsgDomain (r : RVal) (m : Message) : wireHMsg r m ∈ hmsgDomain := by
  unfold hmsgDomain
  exact Finset.mem_image.mpr ⟨(r, m), mem_finsetUniv _, rfl⟩

/-- Tail7 overlay patch (not in the parent): the queries of Tail7's weight. The handle frame `wireH 3 j 7 5 a b` for
    every tree word `j ≤ 12288` (the search cap `SEARCH_CAP`, written as a literal so this file does not import
    Tail7), the two shared frames `wireH 3 0 3 6 a b` and `wireH 3 0 1 7 a b` for all inputs, and every query of the
    honest builds of the top tree's five subtrees for every key (the weight's honest recomputation rebuilds them:
    leaves `0..255`, `256..383`, `384..447`, `448..479`, `480..511`, by `treehashM` without a target). -/
noncomputable def tailDomain : Finset Query :=
  ((Finset.range 12289 ×ˢ finsetUniv (Node × Node)).image fun p => wireH 3 p.1 7 5 p.2.1 p.2.2) ∪
    ((finsetUniv (Node × Node)).image fun p => wireH 3 0 3 6 p.1 p.2) ∪
    ((finsetUniv (Node × Node)).image fun p => wireH 3 0 1 7 p.1 p.2) ∪
    (finsetUniv SecretKey).biUnion fun sk =>
      (([(8, 0), (7, 2), (6, 6), (5, 14), (5, 15)] : List (Nat × Nat)).toFinset.biUnion fun hb =>
        footprint (liftM (treehashM (skSeedOf sk) 3 0 none none hb.1 hb.2) :
          OracleComp World (BitVec 256 × List Node × List Node)))

/-- **Universal finite query domain** for sign program `sgn`: the trimmed game, every adversary interaction and
    verification, every circuit `Site`/`Seed`/`WotsLeaf`, every `H_msg` query and every sign-program query.
    Tail7 overlay patch: also `tailDomain`, as one union term beside the first component. -/
noncomputable def allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) : Finset Query :=
  footprint (gameTrimmed (progWith sgn) Q adv) ∪ tailDomain ∪
    ((finsetUniv PublicKey).biUnion fun pk => interactFootprint (adv pk) Q ∪ verifyFootprint pk Q) ∪
    ((@finsetUniv Site finite_site).image fun s => siteQuery s (List.replicate (parents s).length 0)) ∪
    ((@finsetUniv Seed finite_seed).image fun s => seedPrfQuery 0 s) ∪
    ((@finsetUniv WotsLeaf finite_wotsLeaf).image fun w => wireHWots w.l.val w.tree.val w.leaf.val 0 0 0) ∪
    hmsgDomain ∪
    signFootprint sgn

theorem hmsgDomain_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) :
    hmsgDomain ⊆ allDomain sgn Q adv := by
  intro q hq; unfold allDomain
  simp only [Finset.mem_union]
  exact Or.inl (Or.inr hq)

theorem wireHMsg_mem_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) (r : RVal) (m : Message) :
    wireHMsg r m ∈ allDomain sgn Q adv :=
  hmsgDomain_subset_allDomain sgn Q adv (wireHMsg_mem_hmsgDomain r m)

theorem signFootprint_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) :
    signFootprint sgn ⊆ allDomain sgn Q adv := by
  intro q hq; unfold allDomain
  simp only [Finset.mem_union]
  exact Or.inr hq

theorem footprint_sign_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes)
    (x : SecretKey × Message) :
    footprint (liftM (sgn x) : OracleComp World _) ⊆ allDomain sgn Q adv := by
  intro q hq
  apply signFootprint_subset_allDomain
  unfold signFootprint
  exact Finset.mem_biUnion.mpr ⟨x, mem_finsetUniv _, hq⟩

theorem footprint_gameTrimmed_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) :
    footprint (gameTrimmed (progWith sgn) Q adv) ⊆ allDomain sgn Q adv := by
  unfold allDomain
  intro q hq
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))))

/-- Tail7 overlay patch: the weight's queries are in the universal domain. -/
theorem tailDomain_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) :
    tailDomain ⊆ allDomain sgn Q adv := by
  unfold allDomain
  intro q hq
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq))))))

theorem interactFootprint_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes)
    (pk : PublicKey) : interactFootprint (adv pk) Q ⊆ allDomain sgn Q adv := by
  unfold allDomain
  intro q hq
  simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨pk, mem_finsetUniv pk, Or.inl hq⟩)))))

theorem verifyFootprint_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes)
    (pk : PublicKey) : verifyFootprint pk Q ⊆ allDomain sgn Q adv := by
  unfold allDomain
  intro q hq
  simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨pk, mem_finsetUniv pk, Or.inr hq⟩)))))

theorem mem_listSite_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) (s : Site) :
    s ∈ listSite (allDomain sgn Q adv) := by
  rw [mem_listSite]
  have hqMem : siteQuery s (List.replicate (parents s).length 0) ∈ allDomain sgn Q adv := by
    unfold allDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, @mem_finsetUniv Site finite_site s, rfl⟩))))
  exact mem_domSite_of_frame hqMem (frame_siteQuery s _ (List.length_replicate))

theorem mem_listSeed_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) (sd : Seed) :
    sd ∈ listSeed (allDomain sgn Q adv) := by
  rw [mem_listSeed]
  have hqMem : seedPrfQuery 0 sd ∈ allDomain sgn Q adv := by
    unfold allDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨sd, @mem_finsetUniv Seed finite_seed sd, rfl⟩)))
  cases sd with
  | bgs pos layer owner leaf =>
    have hlf64 : leaf.val < BGS_T := leaf.isLt
    have hprf := prfFrame_wireBgsPrf 0 pos layer owner ⟨leaf.val / 2, by unfold BGS_T at *; omega⟩
    have hqEq : seedPrfQuery 0 (.bgs pos layer owner leaf) =
        wireBgsPrf pos.val 0 layer.val owner.val (leaf.val / 2) 0 := rfl
    rw [hqEq] at hqMem
    have hm := mem_domSeed_of_prfFrame hqMem hprf
    by_cases hev : leaf.val % 2 = 0
    · have hc : (⟨2 * (leaf.val / 2), by unfold BGS_T at *; omega⟩ : Fin BGS_T) = leaf := Fin.ext (by dsimp only; omega)
      simpa [hc] using hm.1
    · have hc : (⟨2 * (leaf.val / 2) + 1, by unfold BGS_T at *; omega⟩ : Fin BGS_T) = leaf := Fin.ext (by dsimp only; omega)
      have h2 := hm.2 (.bgs pos layer owner ⟨2 * (leaf.val / 2) + 1, by unfold BGS_T at *; omega⟩) rfl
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

theorem mem_listWots_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) (w : WotsLeaf) :
    w ∈ listWots (allDomain sgn Q adv) := by
  rw [mem_listWots]
  have hqMem : wireHWots w.l.val w.tree.val w.leaf.val 0 0 0 ∈ allDomain sgn Q adv := by
    unfold allDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inr ⟨w, @mem_finsetUniv WotsLeaf finite_wotsLeaf w, rfl⟩))
  exact mem_domWots_of_wotsFrame hqMem (wotsFrame_wireHWots w 0 0 0)

theorem mem_listMsg_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) (m : Message) :
    m ∈ listMsg (allDomain sgn Q adv) := by
  rw [mem_listMsg]
  exact mem_domMsg_of_hMsgFrame (wireHMsg_mem_allDomain sgn Q adv 0 m) (hMsgFrame_wireHMsg 0 m)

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
    𝒮[mx >>= f] = 𝒮[mx >>= g] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply tsum_congr; intro x
  by_cases hx : x ∈ support mx
  · congr 1
    rw [← probOutput_evalSPMF, h x hx, probOutput_evalSPMF]
  · have hz : Pr[= x | mx] = 0 := probOutput_eq_zero mx x hx
    rw [hz, zero_mul, zero_mul]

theorem sampleFullSecretsForSk_sk_eq {mFts mWots : Nat} (D : Finset Query) (sk : SecretKey)
    {ω : FullSecrets mFts mWots} (hω : ω ∈ support (sampleFullSecretsForSk mFts mWots D sk)) :
    ω.sk = sk := by
  unfold sampleFullSecretsForSk at hω
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hω
  rcases hω with ⟨_, _, _, _, _, _, _, _, rfl⟩
  rfl

/-- **§5a.** Replace the shared lazy random oracle of the trimmed game by eager
    `ω ← sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv)` and `g ← tableDraw (allDomain sgn Q adv)`, combined by
    `fullOverlay`. Holds for every sign program `sgn`. -/
theorem trimmed_eq_realOnSecrets (sgn : SignProg) (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed (progWith sgn) Q adv)).run' ∅] =
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        tableDraw (allDomain sgn Q adv) >>= fun g =>
        simulateQ (fixed (fullOverlay (extend (allDomain sgn Q adv) ∅ g) ω))
          (gameTrimmedWithSk (progWith sgn) Q adv ω.sk)] := by
  set D := allDomain sgn Q adv
  rw [← probOutput_evalSPMF, shared_eager (gameTrimmed (progWith sgn) Q adv) D
      (footprint_gameTrimmed_subset_allDomain sgn Q adv) ∅]
  have hStep1 :
      𝒮[tableDraw D >>= fun g => simulateQ (fixed (extend D ∅ g)) (gameTrimmed (progWith sgn) Q adv)] =
      𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
        simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk (progWith sgn) Q adv sk)] := by
    have hgm : ∀ g : D → BitVec 256,
        simulateQ (fixed (extend D ∅ g)) (gameTrimmed (progWith sgn) Q adv) =
        (($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
          simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk (progWith sgn) Q adv sk)) := by
      intro g
      unfold gameTrimmed
      rw [simulateQ_bind, simulateQ_fixed_liftProb]
    simp_rw [hgm]
    exact evalSPMF_bind_bind_swap _ _ _
  rw [hStep1]
  have hStep2 :
      𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
        simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk (progWith sgn) Q adv sk)] =
      𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω => tableDraw D >>= fun g =>
        simulateQ (fixed (fullOverlay (extend D ∅ g) ω)) (gameTrimmedWithSk (progWith sgn) Q adv ω.sk)] := by
    unfold sampleFullSecrets
    simp only [bind_assoc]
    apply evalSPMF_bind_congr' _; intro sk
    rw [← fullOverlay_law M_WOTS_le_pow24 D sk
      (fun t => simulateQ (fixed (extend D ∅ t)) (gameTrimmedWithSk (progWith sgn) Q adv sk))]
    apply evalSPMF_bind_congr_support; intro ω hω
    have hskEq : ω.sk = sk := sampleFullSecretsForSk_sk_eq D sk hω
    rw [hskEq]
    apply evalSPMF_bind_congr' _; intro g
    have hfpSub : footprint (gameTrimmedWithSk (progWith sgn) Q adv sk) ⊆ D := by
      have hskMem : sk ∈ support (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) :=
        mem_support_liftProb ($ᵗ SecretKey) (by simp)
      have hsub1 : footprint (gameTrimmedWithSk (progWith sgn) Q adv sk) ⊆
          footprint (gameTrimmed (progWith sgn) Q adv) :=
        footprint_bind_subset (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey)
          (gameTrimmedWithSk (progWith sgn) Q adv) sk hskMem
      exact hsub1.trans (footprint_gameTrimmed_subset_allDomain sgn Q adv)
    have hsimEq :
        simulateQ (fixed (extend D ∅ (fun q : D => fullOverlay (extend D ∅ g) ω q.val)))
          (gameTrimmedWithSk (progWith sgn) Q adv sk) =
        simulateQ (fixed (fullOverlay (extend D ∅ g) ω))
          (gameTrimmedWithSk (progWith sgn) Q adv sk) := by
      apply simulateQ_fixed_congr_on_footprint
      intro q hq
      have hqD : q ∈ D := hfpSub hq
      simp [extend, hqD]
    rw [hsimEq]
  rw [hStep2, probOutput_evalSPMF]

/-- §3 then §5a: the real experiment within `Q` queries is at most the eager game on the planted secrets. -/
theorem real_le_realOnSecrets (sgn : SignProg) (hI : SignIface sgn) (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (progWith sgn) adv] ≤
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        tableDraw (allDomain sgn Q adv) >>= fun g =>
        simulateQ (fixed (fullOverlay (extend (allDomain sgn Q adv) ∅ g) ω))
          (gameTrimmedWithSk (progWith sgn) Q adv ω.sk)] :=
  (real_le_trimmed_with sgn hI adv Q).trans (le_of_eq (trimmed_eq_realOnSecrets sgn adv Q))

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
