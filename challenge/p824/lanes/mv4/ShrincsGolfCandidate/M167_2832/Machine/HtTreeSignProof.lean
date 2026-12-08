import ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeRec

/-!
# `M167_2832` Recursive HT Subtree Sign Proof (`HtTreeSignProof.lean`)

Proves `htSubtree_spec` (`CODE_ht_subtree`, 88 insns at `SG_PC_ht_subtree = 0x2a10`),
matching `Scheme.htSubtreeM` for HT layers `0..2` (`h ≤ 9`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.HtTreeSignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeRec

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Main Recursive Specification (`h ≤ 9`) -/

def joinOut (f b k : Nat) (l r : HtSubOut) (nd : Node) : HtSubOut :=
  (nd, if b ≤ f ∧ f < b + 2^(k+1) then
          if f < b + 2^k then l.2.1 ++ [r.1] else r.2.1 ++ [l.1]
        else [],
       if b ≤ f ∧ f < b + 2^(k+1) then
          if f < b + 2^k then l.2.2 else r.2.2
        else none)

/-- Read the left child once and observe the unwind of the right child. The extra
component is pure: it contains operands of queries already issued by this walk. -/
def rightWalkM (seed : BitVec 128) (ly u f : Nat) (ds : WotsDigits) (sib : Nat) (a : Node) :
    Nat → Nat → OracleComp HashSpec (HtSubOut × RightRows)
  | 0, b => (fun v => (v, emptyRows)) <$> htSubtreeM seed ly u f ds sib a 0 b
  | k+1, b => do
    let l ← htSubtreeM seed ly u f ds sib a k b
    let (r,rs) ← rightWalkM seed ly u f ds sib a k (b+2^k)
    let raw ← hQuery (wireH ly u (b/2^(k+1)) k l.1 r.1)
    pure (joinOut f b k l r (merkleNodeOf raw), extendRows rs k l.1 r.1)

/-- Equality of oracle programs (and hence their ordered queries, even with repeats). -/
theorem rightWalkM_project (seed : BitVec 128) (ly u f : Nat) (ds : WotsDigits)
    (sib : Nat) (a : Node) (h b : Nat) :
    Prod.fst <$> rightWalkM seed ly u f ds sib a h b = htSubtreeM seed ly u f ds sib a h b := by
  induction h generalizing b with
  | zero =>
    rw [rightWalkM, Functor.map_map]
    exact id_map _
  | succ k ih =>
    conv_rhs => rw [htSubtreeM]
    rw [rightWalkM, map_bind]
    apply congrArg (Bind.bind _); funext v; rcases v with ⟨ln,la,lc⟩
    conv_rhs => rw [← ih (b+2^k)]
    simp only [map_bind, bind_map_left, Function.comp_apply]
    apply congrArg (Bind.bind _); funext v; rcases v with ⟨⟨rn,ra,rc⟩,rs⟩
    simp only [map_bind]; apply congrArg (Bind.bind _); funext raw
    simp only [map_pure, joinOut, Function.comp_apply, Nat.pow_succ']
    split_ifs <;> rfl

/-- The base of the four-level decoration is an ordinary height-five walk.
No label or extra oracle action is needed inside either height-five child. -/
theorem rightWalkM_below (seed : BitVec 128) (ly u f : Nat) (ds : WotsDigits)
    (sib : Nat) (a : Node) (h : Nat) : ∀ b, h ≤ 5 →
    rightWalkM seed ly u f ds sib a h b =
      (fun v => (v,emptyRows)) <$> htSubtreeM seed ly u f ds sib a h b := by
  induction h with
  | zero => intro b _; rw [rightWalkM]
  | succ k ih =>
    intro b hh
    conv_rhs => rw [htSubtreeM, map_bind]
    rw [rightWalkM]
    apply congrArg (Bind.bind _); funext v; rcases v with ⟨ln,la,lc⟩
    rw [ih (b+2^k) (by omega)]
    simp only [bind_map_left,map_bind,Function.comp_apply]
    apply congrArg (Bind.bind _); funext v; rcases v with ⟨rn,ra,rc⟩
    simp only [map_bind]; apply congrArg (Bind.bind _); funext raw
    simp only [joinOut,extendRows,if_pos (by omega : k<5),Nat.pow_succ']
    split_ifs <;> simp only [map_pure,Function.comp_apply]

/-- The indices in DEF's postorder list are physical *node* indices. The
height-nine root is the ordinary return and is not fetched from the list. -/
def capturedNode (cs : Captures) (k j : Nat) : Node :=
  cs.foldr (fun e n => if e.1=(k,j) then e.2 else n) 0

def captureRows (cs : Captures) : RightRows := fun k =>
  if 5 ≤ k ∧ k ≤ 8 then
    (capturedNode cs k (1024 / 2^k - 2), capturedNode cs k (1024 / 2^k - 1))
  else (0,0)

/-- DEF boundary: projection of the second walk on the searched layers. This
is an equality of programs; no second run, hash evaluation or equality of
only marginal outputs suffices here. -/
def CaptureEquation : Prop :=
  ∀ (seed : BitVec 128) (ly tree f : Nat) (ds : WotsDigits) (sib : Nat) (a : Node),
    ly < 2 →
    (fun v => (v.1,captureRows v.2)) <$> htSubtreeCapM seed ly tree f ds sib a 9 512 =
      rightWalkM seed ly tree f ds sib a 9 512

/-- At positive heights the parent is reduced. Even when an arbitrary auth0
was supplied, every non-bottom sibling in the active authentication path is reduced. -/
def PositiveNodes (h : Nat) (v : HtSubOut) : Prop :=
  (0 < h → InMerkle v.1) ∧
  (∀ k, 0 < k → k < v.2.1.length → InMerkle (v.2.1.getD k 0))

private theorem positive_append {h : Nat} {a : List Node} {n : Node}
    (ha : a.length = h) (hp : ∀ k, 0 < k → k < a.length → InMerkle (a.getD k 0))
    (hn : 0 < h → InMerkle n) :
    ∀ k, 0 < k → k < (a ++ [n]).length → InMerkle ((a ++ [n]).getD k 0) := by
  intro k hk hlen
  rw [List.length_append, List.length_singleton] at hlen
  by_cases ha' : k < a.length
  · simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left ha'] using hp k hk ha'
  · have he : k = a.length := by omega
    subst k
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl] using hn (by omega)

private theorem positive_zero (v : HtSubOut) (hlen : v.2.1.length = 0) : PositiveNodes 0 v := by
  constructor
  · intro h; exact (Nat.lt_irrefl 0 h).elim
  · intro k _ hk
    rw [hlen] at hk
    exact (Nat.not_lt_zero k hk).elim

private theorem positive_join (f b k : Nat) (l r : HtSubOut) (raw : BitVec 256)
    (lp : PositiveNodes k l) (rp : PositiveNodes k r)
    (hlenL : b ≤ f ∧ f < b + 2^k → l.2.1.length = k)
    (hlenR : b + 2^k ≤ f ∧ f < b + 2^k + 2^k → r.2.1.length = k) :
    PositiveNodes (k+1) (joinOut f b k l r (merkleNodeOf raw)) := by
  refine ⟨fun _ => inMerkle_merkleNodeOf raw, ?_⟩
  by_cases inside : b ≤ f ∧ f < b + 2^(k+1)
  · by_cases left : f < b + 2^k
    · simpa only [joinOut, if_pos inside, if_pos left] using
        positive_append (hlenL ⟨inside.1, left⟩) lp.2 rp.1
    · have hi := inside.2
      rw [Nat.pow_succ] at hi
      have len := hlenR ⟨by omega, by omega⟩
      simpa only [joinOut, if_pos inside, if_neg left] using positive_append len rp.2 lp.1
  · intro j _ hj
    have hj0 : j < 0 := by simpa only [joinOut, if_neg inside, List.length_nil] using hj
    exact (Nat.not_lt_zero j hj0).elim

/-- All three words of each chain slot lie in the one allocated chain array. -/
private theorem chains_of_disjoint {s t : MachineState} {xs : List Node} {ranges : List (Nat × Nat)}
    (h : SgChainsInMem s xs) (hlen : xs.length ≤ 22) (hm : MemEqOutside ranges s t)
    (sep : ∀ r ∈ ranges, r.2 ≤ 0x5c800 ∨ 0x5cac0 ≤ r.1) : SgChainsInMem t xs := by
  have arr : NodeArrayAt s ADDR_SG_CHAINS xs.length xs := ⟨rfl, h⟩
  have base : ADDR_SG_CHAINS.toNat = 0x5c800 := rfl
  have stop : 0x5c800 + 32 * xs.length ≤ 0x5cac0 := by omega
  have fits : ADDR_SG_CHAINS.toNat + 32 * xs.length ≤ MEMORY_BYTES := by
    rw [base]; change 0x5c800 + 32 * xs.length ≤ 0x1000000; omega
  have arr' := arr.of_memEqOutside hm fits (fun r hr => by
    rw [base]
    rcases sep r hr with hlo | hhi
    · exact Or.inl hlo
    · exact Or.inr (stop.trans hhi))
  exact arr'.2

/-- The newest row uses the two retained right words. All older rows are below
the two epilogue stores and use the same addresses as in the child frame. -/
private theorem returnedRows_join {p q : Word} {s t : MachineState} {h : Nat}
    {rs : RightRows} {l r : Node}
    (hq : q.toNat = p.toNat - 64) (lo : 0x100000 + 64*(h+1) + 16 ≤ p.toNat)
    (hi : p.toNat ≤ 0x1000000) (child : ReturnedRows q s h rs)
    (kept : ∀ a : Word, 0x5cac0 ≤ a.toNat → a.toNat < p.toNat - 16 → t.getMem a = s.getMem a)
    (left : twoAt s q 32 l) (right : twoAt t q 48 r)
    (gl : 0 < h → InMerkle l) (gr : 0 < h → InMerkle r) :
    ReturnedRows p t (h+1) (extendRows rs h l r) := by
  have inWord : p.toNat < 2^64 := lt_of_le_of_lt hi (by decide)
  have baseN (k : Nat) : (frameAt p (h+1) k).toNat = p.toNat - 64*(h+1-k) :=
    bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.sub_le p.toNat (64*(h+1-k))) inWord)
  have offN (k off : Nat) (ho : off ≤ 56) :
      (frameAt p (h+1) k + BitVec.ofNat 64 off).toNat = p.toNat - 64*(h+1-k) + off := by
    have hbase := Nat.sub_le p.toNat (64*(h+1-k))
    have fits : p.toNat - 64*(h+1-k) + off < 2^64 := by omega
    rw [BitVec.toNat_add, baseN k, bv_ofNat_toNat_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt fits]
  intro k hk kh
  have active : ¬ h < 5 := by omega
  by_cases last : k = h
  · subst k
    have row : extendRows rs h l r h = (l,r) := by
      rw [extendRows, if_neg active, if_pos rfl]
    have gap : h+1-h = 1 := by omega
    have frame : frameAt p (h+1) h = q := by
      apply BitVec.eq_of_toNat_eq
      rw [baseN h, gap, Nat.mul_one, hq]
    have read (off : Nat) (ho : off ≤ 40) :
        t.getMem (q + BitVec.ofNat 64 off) = s.getMem (q + BitVec.ofNat 64 off) := by
      have hn := offN h off (by omega)
      rw [frame, gap, Nat.mul_one] at hn
      exact kept (q + BitVec.ofNat 64 off) (by rw [hn]; omega) (by rw [hn]; omega)
    rw [row, frame]
    exact ⟨⟨(read 32 (by decide)).trans left.1, (read 40 le_rfl).trans left.2⟩,
      right, gl (by omega), gr (by omega)⟩
  · have earlier : k < h := by omega
    have gapLo : 2 ≤ h+1-k := by omega
    have gapHi : h+1-k ≤ h+1 := Nat.sub_le _ _
    have row : extendRows rs h l r k = rs k := by
      rw [extendRows, if_neg active, if_neg last]
    have frame : frameAt p (h+1) k = frameAt q h k := by
      unfold frameAt
      apply congrArg (BitVec.ofNat 64)
      rw [hq, show h+1-k = (h-k)+1 by omega, Nat.mul_succ, Nat.sub_sub, Nat.add_comm (64*(h-k)) 64]
    have read (off : Nat) (ho : off ≤ 56) :
        t.getMem (frameAt p (h+1) k + BitVec.ofNat 64 off) =
          s.getMem (frameAt q h k + BitVec.ofNat 64 off) := by
      have hn := offN k off ho
      have same := kept (frameAt p (h+1) k + BitVec.ofNat 64 off)
        (by rw [hn]; omega) (by rw [hn]; omega)
      exact same.trans (congrArg (fun f : Word => s.getMem (f + BitVec.ofNat 64 off)) frame)
    obtain ⟨⟨l0,l1⟩, ⟨r0,r1⟩, hl, hr⟩ := child k hk earlier
    rw [row]
    exact ⟨⟨(read 32 (by decide)).trans l0, (read 40 (by decide)).trans l1⟩,
      ⟨(read 48 (by decide)).trans r0, (read 56 le_rfl).trans r1⟩, hl, hr⟩

theorem htSubtree_right_spec {image : Image} (hc : HtSubtreeCode image)
    (skSeed : BitVec 128) (layer tree targetLf : Nat) (digs : WotsDigits)
    (precompSib : Nat) (precompNode : Node)
    (hly : layer < 3) (htgt : targetLf < htN layer) (hpre_ne : precompSib ≠ targetLf)
    (hpre_lt : precompSib < 1024)
    (hdigB : ∀ c < htL layer, wotsNat digs c ≤ htW layer - 1) :
    ∀ (h : Nat), h ≤ 9 →
      ∀ (baseIdx : Nat) (sp : Word) (s : MachineState),
        baseIdx + 2 ^ h ≤ 1024 →
        sp.toNat % 8 = 0 →
        0x100000 + 64 * h + 16 ≤ sp.toNat →
        sp.toNat ≤ 0x1000000 →
        s.pc = SG_PC_ht_subtree →
        s.getReg .x2 = sp →
        s.getReg .x10 = BitVec.ofNat 64 h →
        s.getReg .x11 = BitVec.ofNat 64 baseIdx →
        s.getReg .x20 = BitVec.ofNat 64 layer →
        s.getReg .x21 = BitVec.ofNat 64 tree →
        s.getReg .x22 = BitVec.ofNat 64 targetLf →
        s.getReg .x23 = BitVec.ofNat 64 precompSib →
        s.getReg .x24 = BitVec.ofNat 64 (htN layer) →
        s.getReg .x25 = BitVec.ofNat 64 (htL layer) →
        s.getReg .x26 = BitVec.ofNat 64 (htW layer - 1) →
        SkSeedInMem s skSeed →
        WotsDigsInMem s digs (htL layer) →
        NodeAt s ADDR_AUTH0 precompNode →
        SimRun image s (rightWalkM skSeed layer tree targetLf digs precompSib precompNode h baseIdx)
          (htsStepBound (htW layer - 1) h)
          (fun t res c =>
            t.pc = s.getReg .x1 &&& ~~~1#64 ∧
            t.getReg .x10 = nodeLo0 res.1.1 ∧
            t.getReg .x11 = nodeLo1 res.1.1 ∧
            t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1.1) ∧
            (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h →
              NodeArrayAt t ADDR_SG_AUTH h res.1.2.1 ∧
              ∃ chs, res.1.2.2 = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs) ∧
            (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h) →
              res.1.2.1 = [] ∧ res.1.2.2 = none) ∧
            RegsPreserved callerClob s t ∧
            MemEqOutside (htsRange sp h (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h))) s t ∧
            PositiveNodes h res.1 ∧ ReturnedRows sp t h res.2 ∧
            c.steps ≤ htsStepBound (htW layer - 1) h ∧
            c.cycles ≤ htsCycBound (htW layer - 1) h) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set pcBase := SG_PC_ht_subtree
  have hL_le : htL layer ≤ 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide
  have htgt_lt : targetLf < 1024 := lt_of_lt_of_le htgt (by
    unfold htN; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide)
  intro h
  induction h with
  | zero =>
    intro _ baseIdx sp s hbase hsp8 hspLo hspHi hpc hsp ha0 ha1 h20 h21 h22 h23 h24 h25 h26 hsk hdigs hpre
    have hb := htSubtree_base_spec hc skSeed layer tree targetLf digs precompSib precompNode
      hly htgt hpre_ne hpre_lt hdigB baseIdx sp s hbase hsp8 hspLo hspHi hpc hsp ha0 ha1
      h20 h21 h22 h23 h24 h25 h26 hsk hdigs hpre
    rw [rightWalkM]
    apply (SimRun.map (fun v => (v, emptyRows)) hb).conseq le_rfl
    rintro t _ c ⟨v, ⟨hpc', a0, a1, a2, hin, hout, pr, mem, st, cy⟩, rfl⟩ _
    have len : v.2.1.length = 0 := by
      by_cases hp : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2^0
      · exact (hin hp).1.1
      · rw [(hout hp).1]; rfl
    have rows : ReturnedRows sp t 0 emptyRows := fun k _ hk => (Nat.not_lt_zero k hk).elim
    exact ⟨hpc',a0,a1,a2,hin,hout,pr,mem,positive_zero v len,rows,st,cy⟩
  | succ h' ih =>
    intro hh baseIdx sp s hbase hsp8 hspLo hspHi hpc hsp ha0 ha1 h20 h21 h22 h23 h24 h25 h26 hsk hdigs hpre
    have hpow_pos : 1 ≤ 2 ^ h' := Nat.one_le_pow h' 2 (by decide)
    have hpow_le : 2 ^ h' ≤ 512 := by have : 2 ^ h' * 2 ≤ 1024 := (by rw [← Nat.pow_succ]; omega); omega
    have hbase_lt : baseIdx < 1024 := by rw [Nat.pow_succ] at hbase; omega
    set sp64 := sp + 0xffffffffffffffc0#64
    have hsp64_n : sp64.toNat = sp.toNat - 64 := hts_sp64_n sp (by omega) hspHi
    have hsp64_off : ∀ off : Nat, off ≤ 56 → (sp64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
      fun off ho => hts_sp_off sp 64 0xffffffffffffffc0#64 (by omega) hspHi (by decide) off (by omega)
    have hsp64_sub : sp.toNat - (64 * (h' + 1) + 144) ≤ sp.toNat - 64 := by omega
    have hsp32_sub : sp.toNat - (64 * (h' + 1) + 144) ≤ sp.toNat - 32 := by omega
    have hspChild_lo : sp.toNat - (64 * (h' + 1) + 144) ≤ sp64.toNat - (64 * h' + 144) := by omega
    have hspChild_hi : sp64.toNat ≤ sp.toNat := by omega
    have hsp64_gt : ∀ off : Nat, off ≤ 24 → 0x5c800 ≤ (sp64 + BitVec.ofNat 64 off).toNat :=
      fun off ho => by rw [hsp64_off off (by omega)]; omega
    have hauth9_sub : 0x5c600 + 32 * h' + 24 ≤ 0x5c600 + 32 * (h' + 1) := by omega
    have hauth9_lt_ch : 0x5c600 + 32 * h' + 24 ≤ 0x5c800 := by omega
    have hfr_out : ∀ (b : Bool) (off : Nat), off ≤ 56 →
        ∀ r ∈ htsRange sp64 h' b, (sp64 + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (sp64 + BitVec.ofNat 64 off).toNat :=
      fun b off ho r hr => by
        rw [hsp64_off off ho]
        cases b <;> simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
        · rcases hr with rfl | rfl | rfl <;> omega
        · rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega
    -- 1. Prologue (`0`, `28..38`) + `jal ht_subtree` (left)
    obtain ⟨s2, hstPro, hs2pc, hs2_2, hs2_8, hs2_9, hs2_10, hs2_11, hs2_18, hs2pr, hs2m,
      hfr0, hfr8, hfr16, hfr24⟩ := hts_rec_pro hc h' baseIdx sp s (by omega) hpow_le hsp8 (by omega) hspHi hpc hsp ha0 ha1
    have hjalL := sg_jal hc.hts 39 0xf65ff0ef#32 0x1fff64#21 rfl rfl s2 hs2pc
    set s3 := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 0x1fff64#21)
    have hs3pc : s3.pc = pcBase := by dsimp only [s3, MachineState.setPC]; rw [hs2pc]; decide
    have hs3_ra : s3.getReg .x1 = pcBase + 0xa0#64 := by
      dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs2pc]; decide
    have hs3m : MemEqOutside [(sp.toNat - 64, sp.toNat)] s s3 := fun a ha => by
      dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hs2m a ha
    have hs3pr : RegsPreserved (.x2 :: .x8 :: .x9 :: .x18 :: callerClob) s s3 := fun r hr => by
      have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
      have h2 : r ∉ [.x2, .x5, .x8, .x9, .x10, .x11, .x18] := by revert hr; cases r <;> decide
      dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hs2pr r h2]
    have hsk3 : SkSeedInMem s3 skSeed := hsk.of_memEqOutside hs3m
      (fun r hr => by simp at hr; subst hr; omega) (fun r hr => by simp at hr; subst hr; omega)
    have hdigs3 : WotsDigsInMem s3 digs (htL layer) := hdigs.of_memEqOutside hs3m
      (fun c hc' r hr => by simp at hr; subst hr; left; rw [hts_wotsDigs_toNat c (by omega)]; omega)
    have hpre3 : NodeAt s3 ADDR_AUTH0 precompNode := hpre.of_memEqOutside hs3m
      (fun r hr => by simp at hr; subst hr; left; rw [show (ADDR_AUTH0 : Word).toNat = 0x1360 from rfl]; omega)
      (fun r hr => by simp at hr; subst hr; left; rw [show (ADDR_AUTH0 + 8#64 : Word).toNat = 0x1368 from rfl]; omega)
      (fun r hr => by simp at hr; subst hr; left; rw [show (ADDR_AUTH0 + 16#64 : Word).toNat = 0x1370 from rfl]; omega)
    have hrecL := ih (by omega) baseIdx sp64 s3 (by rw [Nat.pow_succ] at hbase; omega)
      (by omega) (by omega) (by omega) hs3pc
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_2])
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_10])
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_11])
      ((hs3pr .x20 (by decide)).trans h20) ((hs3pr .x21 (by decide)).trans h21)
      ((hs3pr .x22 (by decide)).trans h22) ((hs3pr .x23 (by decide)).trans h23)
      ((hs3pr .x24 (by decide)).trans h24) ((hs3pr .x25 (by decide)).trans h25)
      ((hs3pr .x26 (by decide)).trans h26) hsk3 hdigs3 hpre3
    have hleft := SimRun.map Prod.fst hrecL
    rw [rightWalkM_project] at hleft
    rw [rightWalkM]
    have hrunL := SimRun.steps_then (hstPro.trans hjalL) hleft
    have hbindL := hrunL.bind
      (ideal₂ := fun lRes => do
        let (rRes,rs) ← rightWalkM skSeed layer tree targetLf digs precompSib precompNode h' (baseIdx + 2^h')
        let raw ← hQuery (wireH layer tree (baseIdx / 2^(h'+1)) h' lRes.1 rRes.1)
        pure (joinOut targetLf baseIdx h' lRes rRes (merkleNodeOf raw), extendRows rs h' lRes.1 rRes.1))
      (m₂ := htsStepBound (htW layer - 1) h' + 89)
      (P₂ := fun _ _ _ t res c2 =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res.1.1 ∧ t.getReg .x11 = nodeLo1 res.1.1 ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1.1) ∧
        (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1) →
          NodeArrayAt t ADDR_SG_AUTH (h' + 1) res.1.2.1 ∧
          ∃ chs, res.1.2.2 = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs) ∧
        (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) → res.1.2.1 = [] ∧ res.1.2.2 = none) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s t ∧
        PositiveNodes (h' + 1) res.1 ∧ ReturnedRows sp t (h' + 1) res.2 ∧
        c2.steps ≤ htsStepBound (htW layer - 1) h' + 89 ∧
        c2.cycles ≤ htsCycBound (htW layer - 1) h' + 89 + ORACLE_QUERY_RISCV_CYCLES)
      (fun s4 lRes _ hP4 _ => by
        obtain ⟨c4', ⟨⟨leftOut,_⟩, ⟨hs4pc, hl0, hl1, hl2, hlIn0, _, hs4pr3, hs4m3, hlPos, _, _, _⟩, heq⟩, _, rfl⟩ := hP4
        change lRes = leftOut at heq
        subst lRes
        have hlIn : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h' →
            NodeArrayAt s4 ADDR_SG_AUTH h' leftOut.2.1 ∧ HasHtsChains s4 layer leftOut.2.2 := hlIn0
        clear hlIn0
        have hs4pc' : s4.pc = pcBase + 0xa0#64 := by rw [hs4pc, hs3_ra]; decide
        have hs4_2 : s4.getReg .x2 = sp64 := by
          rw [hs4pr3 .x2 (by decide)]; dsimp only [s3]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_2]
        have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (h' + 1) := by
          rw [hs4pr3 .x8 (by decide)]; dsimp only [s3]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_8]
        have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 baseIdx := by
          rw [hs4pr3 .x9 (by decide)]; dsimp only [s3]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_9]
        have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 (2 ^ h') := by
          rw [hs4pr3 .x18 (by decide)]; dsimp only [s3]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_18]
        -- 2. Save lNd (`40..44`) + `jal ht_subtree` (right)
        obtain ⟨s5, hstMid, hs5pc, hs5_10, hs5_11, hs5pr4, hs5m4, hlNd0, hlNd1, hlNd2⟩ :=
          hts_rec_mid hc h' baseIdx leftOut.1 sp s4 (by omega) hsp8 (by omega) hspHi hs4pc' hs4_2 hs4_8 hs4_9 hs4_18 hl0 hl1 hl2
        have hjalR := sg_jal hc.hts 45 0xf4dff0ef#32 0x1fff4c#21 rfl rfl s5 hs5pc
        set s6 := (s5.setReg .x1 (s5.pc + 4#64)).setPC (s5.pc + signExtend21 0x1fff4c#21)
        have hs6pc : s6.pc = pcBase := by dsimp only [s6, MachineState.setPC]; rw [hs5pc]; decide
        have hs6_ra : s6.getReg .x1 = pcBase + 0xb8#64 := by
          dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs5pc]; decide
        have hs6m4 : MemEqOutside [(sp.toNat - 32, sp.toNat)] s4 s6 := fun a ha => by
          dsimp only [s6]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hs5m4 a ha
        have hs6pr3 : RegsPreserved callerClob s3 s6 := fun r hr => by
          have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
          have h5 : r ∉ [.x10, .x11] := by revert hr; cases r <;> decide
          dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hs5pr4 r h5, hs4pr3 r hr]
        obtain ⟨hsk4, hdigs4, hpre4⟩ := hts_preserve_inputs hs4m3 (by omega) hly hsk3 hdigs3 hpre3
        have hrecR := ih (by omega) (baseIdx + 2 ^ h') sp64 s6 (by rw [Nat.pow_succ] at hbase; omega)
          (by omega) (by omega) (by omega) hs6pc
          (by dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5pr4 .x2 (by simp), hs4_2])
          (by dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_10])
          (by dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_11])
          ((hs6pr3 .x20 (by decide)).trans ((hs3pr .x20 (by decide)).trans h20))
          ((hs6pr3 .x21 (by decide)).trans ((hs3pr .x21 (by decide)).trans h21))
          ((hs6pr3 .x22 (by decide)).trans ((hs3pr .x22 (by decide)).trans h22))
          ((hs6pr3 .x23 (by decide)).trans ((hs3pr .x23 (by decide)).trans h23))
          ((hs6pr3 .x24 (by decide)).trans ((hs3pr .x24 (by decide)).trans h24))
          ((hs6pr3 .x25 (by decide)).trans ((hs3pr .x25 (by decide)).trans h25))
          ((hs6pr3 .x26 (by decide)).trans ((hs3pr .x26 (by decide)).trans h26))
          (hsk4.of_memEqOutside hs6m4 (fun r hr => by simp at hr; subst hr; omega) (fun r hr => by simp at hr; subst hr; omega))
          (hdigs4.of_memEqOutside hs6m4 (fun c hc' r hr => by simp at hr; subst hr; left; rw [hts_wotsDigs_toNat c (by omega)]; omega))
          (hpre4.of_memEqOutside hs6m4
            (fun r hr => by simp at hr; subst hr; left; rw [show (ADDR_AUTH0 : Word).toNat = 0x1360 from rfl]; omega)
            (fun r hr => by simp at hr; subst hr; left; rw [show (ADDR_AUTH0 + 8#64 : Word).toNat = 0x1368 from rfl]; omega)
            (fun r hr => by simp at hr; subst hr; left; rw [show (ADDR_AUTH0 + 16#64 : Word).toNat = 0x1370 from rfl]; omega))
        have hrunR := SimRun.steps_then (hstMid.trans hjalR) hrecR
        have hbindR := hrunR.bind
          (ideal₂ := fun ⟨rRes, rs⟩ => do
            let raw ← hQuery (wireH layer tree (baseIdx / 2^(h'+1)) h' leftOut.1 rRes.1)
            pure (joinOut targetLf baseIdx h' leftOut rRes (merkleNodeOf raw), extendRows rs h' leftOut.1 rRes.1))
          (m₂ := 82)
          (P₂ := fun _ _ _ t res c2 =>
            t.pc = s.getReg .x1 &&& ~~~1#64 ∧
            t.getReg .x10 = nodeLo0 res.1.1 ∧ t.getReg .x11 = nodeLo1 res.1.1 ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1.1) ∧
            (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1) →
              NodeArrayAt t ADDR_SG_AUTH (h' + 1) res.1.2.1 ∧
              ∃ chs, res.1.2.2 = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs) ∧
            (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) → res.1.2.1 = [] ∧ res.1.2.2 = none) ∧
            RegsPreserved callerClob s t ∧
            MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s t ∧
            PositiveNodes (h' + 1) res.1 ∧ ReturnedRows sp t (h' + 1) res.2 ∧
            c2.steps ≤ 82 ∧ c2.cycles ≤ 82 + ORACLE_QUERY_RISCV_CYCLES)
          (fun s7 rr _ hP7 _ => by
            rcases rr with ⟨rRes,rs⟩
            obtain ⟨c7', ⟨hs7pc, hr0, hr1, hr2, hrIn0, _, hs7pr6, hs7m6, hrPos, hrows, _, _⟩, _, rfl⟩ := hP7
            have hrIn : baseIdx + 2 ^ h' ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h' + 2 ^ h' →
                NodeArrayAt s7 ADDR_SG_AUTH h' rRes.2.1 ∧ HasHtsChains s7 layer rRes.2.2 := hrIn0
            clear hrIn0
            have hs7pc' : s7.pc = pcBase + 0xb8#64 := by rw [hs7pc, hs6_ra]; decide
            have hs7pr3 : RegsPreserved callerClob s3 s7 := hs6pr3.sgComp hs7pr6
            have hs7_2 : s7.getReg .x2 = sp64 := by
              rw [hs7pr3 .x2 (by decide)]; dsimp only [s3]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_2]
            have hs7_8 : s7.getReg .x8 = BitVec.ofNat 64 (h' + 1) := by
              rw [hs7pr3 .x8 (by decide)]; dsimp only [s3]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_8]
            have hs7_9 : s7.getReg .x9 = BitVec.ofNat 64 baseIdx := by
              rw [hs7pr3 .x9 (by decide)]; dsimp only [s3]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_9]
            have hs7_18 : s7.getReg .x18 = BitVec.ofNat 64 (2 ^ h') := by
              rw [hs7pr3 .x18 (by decide)]; dsimp only [s3]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_18]
            have hs7_fr : ∀ off : Nat, off ≤ 24 → s7.getMem (sp64 + BitVec.ofNat 64 off) = s2.getMem (sp64 + BitVec.ofNat 64 off) := fun off ho => by
              rw [hs7m6 _ (hfr_out _ off (by omega)), hs6m4 _ (fun r hr => by simp at hr; subst hr; left; rw [hsp64_off off (by omega)]; omega),
                hs4m3 _ (hfr_out _ off (by omega))]; dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
            have hs7m_s : MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s s7 := by
              have h1 : MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s s3 :=
                hs3m.sgWeaken (fun r hr => by
                  simp at hr; subst hr
                  cases decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) <;>
                    exact ⟨(sp.toNat - (64 * (h' + 1) + 144), sp.toNat), by simp [htsRange], hsp64_sub, le_rfl⟩)
              have h2 := hts_range_weaken hs4m3 (sp2 := sp) (h2 := h' + 1)
                (b2 := decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1))) hspChild_lo hspChild_hi (Nat.le_succ h')
                (fun hL => decide_eq_true (by have := of_decide_eq_true hL; rw [Nat.pow_succ]; omega))
              have h3 : MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s4 s6 :=
                hs6m4.sgWeaken (fun r hr => by
                  simp at hr; subst hr
                  cases decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) <;>
                    exact ⟨(sp.toNat - (64 * (h' + 1) + 144), sp.toNat), by simp [htsRange], hsp32_sub, le_rfl⟩)
              have h4 := hts_range_weaken hs7m6 (sp2 := sp) (h2 := h' + 1)
                (b2 := decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1))) hspChild_lo hspChild_hi (Nat.le_succ h')
                (fun hR => decide_eq_true (by have := of_decide_eq_true hR; rw [Nat.pow_succ]; omega))
              exact h1.trans (h2.trans (h3.trans h4))
            have hL7 : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h' →
                NodeArrayAt s7 ADDR_SG_AUTH h' leftOut.2.1 ∧ HasHtsChains s7 layer leftOut.2.2 := fun hL => by
              have hR_false : decide (baseIdx + 2 ^ h' ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h' + 2 ^ h') = false :=
                decide_eq_false (by omega)
              have hm6' : MemEqOutside (htsRange sp64 h' false) s6 s7 := by rw [← hR_false]; exact hs7m6
              obtain ⟨hlAuth, chs, hlChEq, hchsLen, hlChMem⟩ := hlIn hL
              have hlen : chs.length ≤ 22 := hchsLen.le.trans hL_le
              have ch6 := chains_of_disjoint hlChMem hlen hs6m4 (fun r hr => by
                obtain rfl := List.mem_singleton.mp hr
                exact Or.inr (show 0x5cac0 ≤ sp.toNat - 32 by omega))
              refine ⟨(hlAuth.of_memEqOutside hs6m4 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
                  simp at hr; subst hr; right; simp [ADDR_SG_AUTH]; omega)).of_memEqOutside hm6'
                (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
                  simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl
                  · left; simp [ADDR_SG_AUTH]
                  · left; simp [ADDR_SG_AUTH]
                  · right; simp [ADDR_SG_AUTH]; omega),
                chs, hlChEq, hchsLen, sgChains_of_memEq_hts ch6 hm6' hlen (by omega)⟩
            -- 3. Post-rec auth capture (`46..69`) + header (`70..79`) + `hash_merge_m` (`80`)
            have midRead (off : Nat) (ho : off ≤ 56) :
                s7.getMem (sp64 + BitVec.ofNat 64 off) = s5.getMem (sp64 + BitVec.ofNat 64 off) := by
              have callRead : s6.getMem (sp64 + BitVec.ofNat 64 off) = s5.getMem (sp64 + BitVec.ofNat 64 off) := by
                simp only [s6, MachineState.getMem_setPC, MachineState.getMem_setReg]
              exact (hs7m6 _ (hfr_out _ off ho)).trans callRead
            have leftAt7 : twoAt s7 sp64 32 leftOut.1 :=
              ⟨(midRead 32 (by decide)).trans hlNd0, (midRead 40 (by decide)).trans hlNd1⟩
            obtain ⟨s9, k9, hk9, hstAuth, hs9pc, hs9pr7, h9_12, h9_13, h9_14, h9_15, h9_16, h9_17, hs9In, hs9Out⟩ :=
              hts_rec_auth hc layer h' baseIdx targetLf leftOut.1 rRes.1 leftOut.2.1 rRes.2.1 leftOut.2.2 rRes.2.2 sp s7
                hly (by omega) hbase htgt_lt hsp8 hspLo hspHi hs7pc' hs7_2 hs7_8 hs7_9 hs7_18
                ((hs7pr3 .x22 (by decide)).trans ((hs3pr .x22 (by decide)).trans h22)) hr0 hr1 hr2
                ⟨leftAt7.1, leftAt7.2, (midRead 48 (by decide)).trans hlNd2⟩
                hL7 hrIn
            obtain ⟨s10, hstHdr, hs10pc, hs10_10, hs10_11, hs10pr9, hs10m9⟩ :=
              hts_rec_hdr hc layer tree h' baseIdx s9 hly (by omega) hbase_lt hs9pc
                ((hs9pr7 .x8 (by decide)).trans hs7_8) ((hs9pr7 .x9 (by decide)).trans hs7_9)
                ((hs9pr7 .x20 (by decide)).trans ((hs7pr3 .x20 (by decide)).trans ((hs3pr .x20 (by decide)).trans h20)))
                ((hs9pr7 .x21 (by decide)).trans ((hs7pr3 .x21 (by decide)).trans ((hs3pr .x21 (by decide)).trans h21)))
            have hjalM := sg_jal hc.hts 80 0xfecfe0ef#32 0x1fe7ec#21 rfl rfl s10 hs10pc
            set s11 := (s10.setReg .x1 (s10.pc + 4#64)).setPC (s10.pc + signExtend21 0x1fe7ec#21)
            have hs11pc : s11.pc = SG_PC_hout_nodem + 0x34#64 := by dsimp only [s11, MachineState.setPC]; rw [hs10pc]; decide
            have hs11_ra : s11.getReg .x1 = pcBase + 0x144#64 := by
              dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs10pc]; decide
            have hhm := hashMergeM_spec hc.htl.hmm s11 hs11pc KIND_H_HT layer tree (baseIdx / 2 ^ (h' + 1)) h' leftOut.1 rRes.1
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10_10])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10_11])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x12 (by simp), h9_12])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x13 (by simp), h9_13])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x14 (by simp), h9_14])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x15 (by simp), h9_15])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x16 (by simp), h9_16])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x17 (by simp), h9_17])
            have hrunM := SimRun.steps_then ((hstAuth.trans hstHdr).trans hjalM) hhm
            have hbindM := hrunM.bind
              (ideal₂ := fun raw => pure
                (joinOut targetLf baseIdx h' leftOut rRes (merkleNodeOf raw), extendRows rs h' leftOut.1 rRes.1))
              (m₂ := 24)
              (P₂ := fun _ _ _ t res c2 =>
                t.pc = s.getReg .x1 &&& ~~~1#64 ∧
                t.getReg .x10 = nodeLo0 res.1.1 ∧ t.getReg .x11 = nodeLo1 res.1.1 ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1.1) ∧
                (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1) →
                  NodeArrayAt t ADDR_SG_AUTH (h' + 1) res.1.2.1 ∧
                  ∃ chs, res.1.2.2 = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs) ∧
                (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) → res.1.2.1 = [] ∧ res.1.2.2 = none) ∧
                RegsPreserved callerClob s t ∧
                MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s t ∧
                PositiveNodes (h' + 1) res.1 ∧ ReturnedRows sp t (h' + 1) res.2 ∧
                c2.steps = 24 ∧ c2.cycles = 27)
              (fun s12 raw _ hP12 _ => by
                obtain ⟨c12', ⟨hs12pc, hm0, hm8, hm16, _, hs12pr11, hs12m11, _⟩, _, rfl⟩ := hP12
                have hs12pc' : s12.pc = pcBase + 0x144#64 := by rw [hs12pc, hs11_ra]; decide
                have hs12pr0 : RegsPreserved (.x2 :: .x8 :: .x9 :: .x18 :: callerClob) s s12 := fun r hr => by
                  have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
                  have h12 : r ∉ hashMergeMClob := by revert hr; cases r <;> decide
                  have h10 : r ∉ [.x5, .x10, .x11] := by revert hr; cases r <;> decide
                  have h9  : r ∉ [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17] := by revert hr; cases r <;> decide
                  have hcc : r ∉ callerClob := by revert hr; cases r <;> decide
                  rw [hs12pr11 r h12]; dsimp only [s11]
                  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm,
                    hs10pr9 r h10, hs9pr7 r h9, hs7pr3 r hcc, hs3pr r hr]
                have hs12_2 : s12.getReg .x2 = sp64 := by
                  rw [hs12pr11 .x2 (by decide)]; dsimp only [s11]
                  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                    hs10pr9 .x2 (by simp), hs9pr7 .x2 (by simp), hs7_2]
                have hs12m9 : MemEqOutside [(0x1000, 0x1060)] s9 s12 := fun a ha => by
                  rw [hs12m11 a ha]; dsimp only [s11]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs10m9 a]
                have hfr12 : ∀ off : Nat, off ≤ 24 → s12.getMem (sp64 + BitVec.ofNat 64 off) = s2.getMem (sp64 + BitVec.ofNat 64 off) := fun off ho => by
                  rw [hs12m9 _ (fun r hr => by simp at hr; subst hr; right; exact Nat.le_trans (by decide) (hsp64_gt off ho))]
                  by_cases hIn : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)
                  · rw [(hs9In hIn).1 _ (fun r hr => by simp at hr; subst hr; right; exact Nat.le_trans hauth9_lt_ch (hsp64_gt off ho)), hs7_fr off ho]
                  · rw [hs9Out hIn, hs7_fr off ho]
                have hfr12_0 : s12.getMem sp64 = s.getReg .x1 := by
                  have h := hfr12 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h.trans hfr0
                obtain ⟨t, hstEp, htpc, h10, h11, h12, htpr, htm12, keep0, keep1⟩ :=
                  hts_rec_ep hc raw rRes.1 sp s s12 hsp8 (by omega) hspHi hsp hs12pc' hs12_2 hs12pr0 hm0 hm8 hm16
                    (by rw [hs12pr11 .x15 (by decide)]; dsimp only [s11]; rw [MachineState.getReg_setPC,
                        MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x15 (by simp), h9_15])
                    (by rw [hs12pr11 .x16 (by decide)]; dsimp only [s11]; rw [MachineState.getReg_setPC,
                        MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x16 (by simp), h9_16])
                    hfr12_0 ((hfr12 8 (by omega)).trans hfr8) ((hfr12 16 (by omega)).trans hfr16) ((hfr12 24 (by omega)).trans hfr24)

                have epRead (a : Word) (ha : a.toNat < sp.toNat - 16) : t.getMem a = s12.getMem a :=
                  htm12 a (fun r hr => by
                    obtain rfl := List.mem_singleton.mp hr
                    exact Or.inl ha)
                have frameRead (a : Word) (lo : 0x5cac0 ≤ a.toNat) :
                    s12.getMem a = s7.getMem a := by
                  rw [hs12m9 _ (fun r hr => by simp at hr; subst hr; right; omega)]
                  by_cases inc : baseIdx ≤ targetLf ∧ targetLf < baseIdx+2^(h'+1)
                  · exact (hs9In inc).1 a (fun r hr => by simp at hr; subst hr; right; omega)
                  · exact hs9Out inc a
                have retained := returnedRows_join (p := sp) (q := sp64) (h := h') hsp64_n hspLo hspHi hrows
                  (fun a lo hi => (epRead a hi).trans (frameRead a lo)) leftAt7
                  (show twoAt t sp64 48 rRes.1 from ⟨keep0,keep1⟩) hlPos.1 hrPos.1
                refine (SimRun.of_steps_val
                  (joinOut targetLf baseIdx h' leftOut rRes (merkleNodeOf raw),
                    extendRows rs h' leftOut.1 rRes.1) hstEp).conseq le_rfl ?_
                rintro u out cost ⟨hu, ho, hcst⟩ _
                subst u
                subst out
                subst cost
                dsimp only [joinOut, Prod.fst, Prod.snd]
                refine ⟨htpc, h10, h11, h12, ?_, fun hOut => ⟨if_neg hOut, if_neg hOut⟩,
                  htpr, ?_, ?_, retained, rfl, rfl⟩
                · intro hIn; obtain ⟨_, hauth9, chs, hchEq, hchsLen, hch9⟩ := hs9In hIn
                  have hlen : chs.length ≤ 22 := hchsLen.le.trans hL_le
                  have ch12 := chains_of_disjoint hch9 hlen hs12m9 (fun r hr => by
                    obtain rfl := List.mem_singleton.mp hr
                    exact Or.inl (show 0x1060 ≤ 0x5c800 by decide))
                  have cht := chains_of_disjoint ch12 hlen htm12 (fun r hr => by
                    obtain rfl := List.mem_singleton.mp hr
                    exact Or.inr (show 0x5cac0 ≤ sp.toNat - 16 by omega))
                  simp only [if_pos hIn]
                  exact ⟨(hauth9.of_memEqOutside hs12m9 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
                      simp at hr; subst hr; left; simp [ADDR_SG_AUTH])).of_memEqOutside htm12
                      (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by simp at hr; subst hr; right; simp [ADDR_SG_AUTH]; omega),
                    chs, hchEq, hchsLen, cht⟩
                · have hs9m7 : MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s7 s9 := by
                    by_cases hIn : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)
                    · rw [decide_eq_true hIn]; intro a ha
                      have hauth := ha (0x5c600, 0x5c600 + 32 * (h' + 1)) (by simp [htsRange])
                      exact (hs9In hIn).1 a (fun r hr => by
                        simp at hr; subst hr
                        rcases hauth with h | h
                        · left; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
                        · right; exact Nat.le_trans hauth9_sub h)
                    · intro a _; exact hs9Out hIn a
                  have hs12m9' : MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s9 s12 :=
                    hs12m9.sgWeaken (fun r hr => by
                      simp at hr; subst hr
                      cases decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) <;>
                        exact ⟨(0x1000, 0x1060), by simp [htsRange], le_rfl, le_rfl⟩)
                  have epLo : sp.toNat-(64*(h'+1)+144) ≤ sp.toNat-16 := by omega
                  exact (hs7m_s.trans (hs9m7.trans hs12m9')).trans (htm12.sgWeaken (fun r hr => by
                    obtain rfl := List.mem_singleton.mp hr
                    cases decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx+2^(h'+1)) <;>
                      exact ⟨(sp.toNat-(64*(h'+1)+144),sp.toNat), by simp [htsRange], epLo, le_rfl⟩))
                · exact positive_join targetLf baseIdx h' leftOut rRes raw hlPos hrPos
                    (fun h => (hlIn h).1.1) (fun h => (hrIn h).1.1))
            apply hbindM.conseq
            · omega
            · rintro t res c ⟨_, raw, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, hc1eq⟩, _, rfl⟩, _,
                ⟨htpc, h10, h11, h12, hin, hout, htpr, htm, pos, rows, hst2, hcyc2⟩, _, rfl⟩ _
              subst hc1eq
              exact ⟨htpc, h10, h11, h12, hin, hout, htpr, htm, pos, rows,
                by dsimp only [ExecCost.add]; omega, by dsimp only [ExecCost.add]; omega⟩)
        apply hbindR.conseq
        · omega
        · rintro t res c ⟨_, rRes, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
            ⟨htpc, h10, h11, h12, hin, hout, htpr, htm, pos, rows, hst2, hcyc2⟩, _, rfl⟩ _
          exact ⟨htpc, h10, h11, h12, hin, hout, htpr, htm, pos, rows,
            by dsimp only [ExecCost.add]; omega, by dsimp only [ExecCost.add]; omega⟩)
    rw [htsStepBound_succ, htsCycBound_succ]
    apply hbindL.conseq
    · omega
    · rintro t res c ⟨_, lRes, c1, c2, ⟨c1', ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, hst1, hcyc1⟩, _⟩, _, rfl⟩, _,
        ⟨htpc, h10, h11, h12, hin, hout, htpr, htm, pos, rows, hst2, hcyc2⟩, _, rfl⟩ _
      exact ⟨htpc, h10, h11, h12, hin, hout, htpr, htm, pos, rows,
        by dsimp only [ExecCost.add]; omega, by dsimp only [ExecCost.add]; omega⟩

/-- The return reached via the second JAL, at both searched layers.  This
specialization advertises exactly the labels the lower detour will read. -/
theorem htSubtree_right_half_spec {image : Image} (hc : HtSubtreeCode image) (caps : CaptureEquation)
    (seed : BitVec 128) (ly tree lf : Nat) (ds : WotsDigits) (sib : Nat) (a : Node)
    (on : ly < 2) (hf : lf < htN ly) (hs : sib ≠ lf) (hs' : sib < 1024)
    (hd : ∀ c < htL ly, wotsNat ds c ≤ htW ly - 1)
    (p : Word) (s : MachineState) (ha : p.toNat%8 = 0)
    (lo : 0x100000 + 64*9 + 16 ≤ p.toNat) (hi : p.toNat ≤ 0x1000000)
    (pc : s.pc = SG_PC_ht_subtree) (sp : s.getReg .x2=p)
    (a0 : s.getReg .x10=9#64) (a1 : s.getReg .x11=512#64)
    (s4 : s.getReg .x20=BitVec.ofNat 64 ly) (s5 : s.getReg .x21=BitVec.ofNat 64 tree)
    (s6 : s.getReg .x22=BitVec.ofNat 64 lf) (s7 : s.getReg .x23=BitVec.ofNat 64 sib)
    (s8 : s.getReg .x24=BitVec.ofNat 64 (htN ly)) (s9 : s.getReg .x25=BitVec.ofNat 64 (htL ly))
    (s10 : s.getReg .x26=BitVec.ofNat 64 (htW ly-1)) (sk : SkSeedInMem s seed)
    (dig : WotsDigsInMem s ds (htL ly)) (pre : NodeAt s ADDR_AUTH0 a) :
    SimRun image s ((fun v => (v.1,captureRows v.2)) <$> htSubtreeCapM seed ly tree lf ds sib a 9 512)
      (htsStepBound (htW ly-1) 9) (fun t v c =>
        t.pc=s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10=nodeLo0 v.1.1 ∧
        t.getReg .x11=nodeLo1 v.1.1 ∧ t.getReg .x12=BitVec.ofNat 64 (nodeHiBit v.1.1) ∧
        (512 ≤ lf ∧ lf < 1024 → NodeArrayAt t ADDR_SG_AUTH 9 v.1.2.1 ∧
          ∃ chs, v.1.2.2=some chs ∧ chs.length=htL ly ∧ SgChainsInMem t chs) ∧
        (¬ (512 ≤ lf ∧ lf < 1024) → v.1.2.1=[] ∧ v.1.2.2=none) ∧
        RegsPreserved callerClob s t ∧ MemEqOutside (htsRange p 9 (decide (512 ≤ lf ∧ lf < 1024))) s t ∧
        RightSpineAt p t v.2 ∧ PositiveNodes 9 v.1 ∧
        (∀ k, 5 ≤ k → k ≤ 8 → InMerkle (v.2 k).1 ∧ InMerkle (v.2 k).2) ∧
        c.steps ≤ htsStepBound (htW ly-1) 9 ∧ c.cycles ≤ htsCycBound (htW ly-1) 9) := by
  rw [caps seed ly tree lf ds sib a on]
  apply (htSubtree_right_spec hc seed ly tree lf ds sib a (by omega) hf hs hs' hd 9
    (by decide) 512 p s (by decide) ha lo hi pc sp a0 a1 s4 s5 s6 s7 s8 s9 s10 sk dig pre).conseq le_rfl
  rintro t v c ⟨hpc,h0,h1,h2,hin,hout,pr,mem,pos,rows,st,cy⟩ _
  exact ⟨hpc,h0,h1,h2,hin,hout,pr,mem,rows.spine,pos,fun k kl kh => (rows k kl (by omega)).2.2,st,cy⟩

theorem htSubtree_positive_spec {image : Image} (hc : HtSubtreeCode image)
    (skSeed : BitVec 128) (layer tree targetLf : Nat) (digs : WotsDigits)
    (precompSib : Nat) (precompNode : Node)
    (hly : layer < 3) (htgt : targetLf < htN layer) (hpre_ne : precompSib ≠ targetLf)
    (hpre_lt : precompSib < 1024)
    (hdigB : ∀ c < htL layer, wotsNat digs c ≤ htW layer - 1) :
    ∀ (h : Nat), h ≤ 9 →
      ∀ (baseIdx : Nat) (sp : Word) (s : MachineState),
        baseIdx + 2 ^ h ≤ 1024 →
        sp.toNat % 8 = 0 →
        0x100000 + 64 * h + 16 ≤ sp.toNat →
        sp.toNat ≤ 0x1000000 →
        s.pc = SG_PC_ht_subtree →
        s.getReg .x2 = sp →
        s.getReg .x10 = BitVec.ofNat 64 h →
        s.getReg .x11 = BitVec.ofNat 64 baseIdx →
        s.getReg .x20 = BitVec.ofNat 64 layer →
        s.getReg .x21 = BitVec.ofNat 64 tree →
        s.getReg .x22 = BitVec.ofNat 64 targetLf →
        s.getReg .x23 = BitVec.ofNat 64 precompSib →
        s.getReg .x24 = BitVec.ofNat 64 (htN layer) →
        s.getReg .x25 = BitVec.ofNat 64 (htL layer) →
        s.getReg .x26 = BitVec.ofNat 64 (htW layer - 1) →
        SkSeedInMem s skSeed →
        WotsDigsInMem s digs (htL layer) →
        NodeAt s ADDR_AUTH0 precompNode →
        SimRun image s (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode h baseIdx)
          (htsStepBound (htW layer - 1) h)
          (fun t res c =>
            t.pc = s.getReg .x1 &&& ~~~1#64 ∧
            t.getReg .x10 = nodeLo0 res.1 ∧
            t.getReg .x11 = nodeLo1 res.1 ∧
            t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
            (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h →
              NodeArrayAt t ADDR_SG_AUTH h res.2.1 ∧
              ∃ chs, res.2.2 = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs) ∧
            (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h) →
              res.2.1 = [] ∧ res.2.2 = none) ∧
            RegsPreserved callerClob s t ∧
            MemEqOutside (htsRange sp h (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h))) s t ∧
            PositiveNodes h res ∧
            c.steps ≤ htsStepBound (htW layer - 1) h ∧
            c.cycles ≤ htsCycBound (htW layer - 1) h) := by
  intro h hh b p s hb ha hlo hhi hpc hsp h10 h11 h20 h21 h22 h23 h24 h25 h26 hsk hds hpre
  have run := htSubtree_right_spec hc skSeed layer tree targetLf digs precompSib precompNode
    hly htgt hpre_ne hpre_lt hdigB h hh b p s hb ha hlo hhi hpc hsp h10 h11 h20 h21 h22 h23 h24 h25 h26 hsk hds hpre
  have ordinary := SimRun.map Prod.fst run
  rw [rightWalkM_project] at ordinary
  apply ordinary.conseq le_rfl
  rintro t _ c ⟨r, ⟨pc,a0,a1,a2,hin,hout,pr,mem,pos,_,st,cy⟩, rfl⟩ _
  exact ⟨pc,a0,a1,a2,hin,hout,pr,mem,pos,st,cy⟩

/-- Retain the old ordinary interface for callers that do not consume labels. -/
theorem htSubtree_spec {image : Image} (hc : HtSubtreeCode image)
    (skSeed : BitVec 128) (layer tree targetLf : Nat) (digs : WotsDigits)
    (precompSib : Nat) (precompNode : Node)
    (hly : layer < 3) (htgt : targetLf < htN layer) (hpre_ne : precompSib ≠ targetLf)
    (hpre_lt : precompSib < 1024)
    (hdigB : ∀ c < htL layer, wotsNat digs c ≤ htW layer - 1) :
    ∀ (h : Nat), h ≤ 9 →
      ∀ (baseIdx : Nat) (sp : Word) (s : MachineState),
        baseIdx + 2 ^ h ≤ 1024 →
        sp.toNat % 8 = 0 →
        0x100000 + 64 * h + 16 ≤ sp.toNat →
        sp.toNat ≤ 0x1000000 →
        s.pc = SG_PC_ht_subtree →
        s.getReg .x2 = sp →
        s.getReg .x10 = BitVec.ofNat 64 h →
        s.getReg .x11 = BitVec.ofNat 64 baseIdx →
        s.getReg .x20 = BitVec.ofNat 64 layer →
        s.getReg .x21 = BitVec.ofNat 64 tree →
        s.getReg .x22 = BitVec.ofNat 64 targetLf →
        s.getReg .x23 = BitVec.ofNat 64 precompSib →
        s.getReg .x24 = BitVec.ofNat 64 (htN layer) →
        s.getReg .x25 = BitVec.ofNat 64 (htL layer) →
        s.getReg .x26 = BitVec.ofNat 64 (htW layer - 1) →
        SkSeedInMem s skSeed →
        WotsDigsInMem s digs (htL layer) →
        NodeAt s ADDR_AUTH0 precompNode →
        SimRun image s (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode h baseIdx)
          (htsStepBound (htW layer - 1) h)
          (fun t res c =>
            t.pc = s.getReg .x1 &&& ~~~1#64 ∧
            t.getReg .x10 = nodeLo0 res.1 ∧
            t.getReg .x11 = nodeLo1 res.1 ∧
            t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
            (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h →
              NodeArrayAt t ADDR_SG_AUTH h res.2.1 ∧
              ∃ chs, res.2.2 = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs) ∧
            (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h) →
              res.2.1 = [] ∧ res.2.2 = none) ∧
            RegsPreserved callerClob s t ∧
            MemEqOutside (htsRange sp h (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h))) s t ∧
            c.steps ≤ htsStepBound (htW layer - 1) h ∧
            c.cycles ≤ htsCycBound (htW layer - 1) h) := by
  intro h hh b p s hb ha hlo hhi hpc hsp h10 h11 h20 h21 h22 h23 h24 h25 h26 hsk hds hpre
  apply (htSubtree_positive_spec hc skSeed layer tree targetLf digs precompSib precompNode
    hly htgt hpre_ne hpre_lt hdigB h hh b p s hb ha hlo hhi hpc hsp h10 h11 h20 h21
    h22 h23 h24 h25 h26 hsk hds hpre).conseq le_rfl
  rintro t v c ⟨pc,a0,a1,a2,hin,hout,pr,mem,_,st,cy⟩ _
  exact ⟨pc,a0,a1,a2,hin,hout,pr,mem,st,cy⟩

end ShrincsGolfCandidate.M167_2832.Machine.HtTreeSignProof
