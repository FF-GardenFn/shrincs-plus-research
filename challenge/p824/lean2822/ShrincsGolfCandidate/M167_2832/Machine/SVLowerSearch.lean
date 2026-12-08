import ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase

/-! The lower detour (359c .. 3690). All intermediate labels come from the
right walk. Positive trials reuse its four dead frames; neither the selected
path nor the result of a stopped search is computed by the kernel. -/
namespace ShrincsGolfCandidate.M167_2832.Machine.SVLowerSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open Wire Scheme
open ShrincsGolfCandidate.M167_2832.Machine
open Rv AutoLayout Base LeafHashSpecs MemPreds HtLeafChain SgBgsCommon SgUnrankCwProof SgHtSubtreeBase SVLowerCode

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

abbrev LowerCode (image : Image) := CodeAt image 0x359c#64 lowerWords
abbrev w64 := BitVec.ofNat 64

def inputs (ly : Nat) (left right : Node) (rs : RightRows) : PadInputs ly where
  left := left
  basePath j := if j.val = padJoins ly then right else (rs (5+j.val)).2
  sibling j := (rs (5+j.val)).1

abbrev Path := Node × Node × Node × Node × Node

def pathNode (v : Path) : Nat → Node
  | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2.1 | 3 => v.2.2.2.1 | _ => v.2.2.2.2

def spine (ly t : Nat) (v : Path) : PadSpine ly := ⟨t, fun j => pathNode v j.val⟩

def atHeight {ly} (w : PadSpine ly) (k : Nat) : Node :=
  w.path ⟨min (k-5) (padJoins ly), by have := Nat.min_le_right (k-5) (padJoins ly); omega⟩

def patchHeight (lf : Nat) := if lf < 768 then 8 else if lf < 896 then 7 else if lf < 960 then 6 else 5

def selectedAuth {ly} (lf : Nat) (auth : List Node) (w : PadSpine ly) :=
  if w.tweak = 0 ∨ lf < 512 then auth else auth.set (patchHeight lf) (atHeight w (patchHeight lf))

def merge (ly tree k : Nat) (left right : Node) : OracleComp HashSpec Node :=
  merkleNodeOf <$> hQuery (wireH ly tree (512 / 2^k - 1) k left right)

def candidate (ly tree : Nat) (rs : RightRows) (t : Nat) : OracleComp HashSpec Path := do
  let d := (rs 5).2 ^^^ BitVec.ofNat 129 t
  let n6 ← merge ly tree 5 (rs 5).1 d
  let n7 ← merge ly tree 6 (rs 6).1 n6
  let n8 ← merge ly tree 7 (rs 7).1 n7
  let y ← merge ly tree 8 (rs 8).1 n8
  pure (d,n6,n7,n8,y)

/-- Equations at the boundary to DEF. They compare oracle programs before
interpretation, including the zero-cost, unmodified baseline. -/
structure PadEquations : Prop where
  succ : ∀ ly tree l r rs fuel t, ly < 2 → 0 < t → t + fuel < PAD_TRIALS →
    padNonzeroM ly tree (inputs ly l r rs) (fuel+1) t =
      (candidate ly tree rs t >>= fun v =>
        if v.2.2.2.2.toNat % 256 = l.toNat % 256 then pure (.found (spine ly t v))
        else padNonzeroM ly tree (inputs ly l r rs) fuel (t+1))
  entry : ∀ ly tree l r rs, ly < 2 →
    searchPadM ly tree (inputs ly l r rs) =
      (if r.toNat % 256 = l.toNat % 256 then pure (.found ⟨0,(inputs ly l r rs).basePath⟩)
       else padNonzeroM ly tree (inputs ly l r rs) (PAD_TRIALS-1) 1)

def selectM (ly u : Nat) (l r : Node) (rs : RightRows) : OracleComp HashSpec (PadResult (PadSpine ly)) :=
  if padEnabled ly then searchPadM ly u (inputs ly l r rs)
  else pure (.found ⟨0,(inputs ly l r rs).basePath⟩)

def selectedRight {ly} (ordinary : Node) (w : PadSpine ly) :=
  if w.tweak = 0 then ordinary else atHeight w 9

def scratch (p : Word) : List (Nat × Nat) :=
  [(0x1000,0x1060),(p.toNat-256,p.toNat-240),(p.toNat-192,p.toNat-176),
   (p.toNat-128,p.toNat-112),(p.toNat-64,p.toNat-48)]

def lowerRange (p : Word) : List (Nat × Nat) :=
  scratch p ++ [(0x5c6a0,0x5c710),(p.toNat+128,p.toNat+136)]

structure Stack (p : Word) : Prop where
  align : p.toNat % 8 = 0
  lo : 0x100000 ≤ p.toNat
  hi : p.toNat+192 ≤ 0x1000000

private theorem atN {p : Word} (hp : Stack p) {k : Nat} (hk : 5 ≤ k) (hh : k ≤ 9)
    (n : Nat) (hn : n ≤ 56) :
    (frameAt p 9 k + w64 n).toNat = p.toNat-64*(9-k)+n := by
  have := hp.lo; have := hp.hi
  simp only [frameAt,w64,BitVec.toNat_add,BitVec.toNat_ofNat]; omega

private theorem at0 {p : Word} (hp : Stack p) {k : Nat} (hk : 5 ≤ k) (hh : k ≤ 9) :
    (frameAt p 9 k).toNat = p.toNat-64*(9-k) := by simpa using atN hp hk hh 0 (by decide)

private theorem at8 {p : Word} (hp : Stack p) {k : Nat} (hk : 5 ≤ k) (hh : k ≤ 9) :
    (frameAt p 9 k + 8#64).toNat = p.toNat-64*(9-k)+8 :=
  atN hp hk hh 8 (by decide)

private theorem addr_ne {a b : Word} {m n : Nat}
    (ha : a.toNat = m) (hb : b.toNat = n) (hne : m ≠ n) : a ≠ b :=
  fun e => hne (ha.symm.trans ((congrArg BitVec.toNat e).trans hb))

private theorem validWordAt {a : Word} {n : Nat} (ha : a.toNat = n)
    (hhi : n + 8 ≤ 0x1000000) (hal : n % 8 = 0) : accessValid a 8 = true :=
  bgsAccessValid8 (by rw [ha]; exact hhi) (by rw [ha]; exact hal)

theorem RightSpineAt.transport {p : Word} (hp : Stack p) {s t : MachineState} {rs : RightRows}
    (h : RightSpineAt p s rs) (hm : MemEqOutside (scratch p) s t) : RightSpineAt p t rs := by
  have read (k off : Nat) (hk : 5 ≤ k) (h8 : k ≤ 8) (ho : off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 56) :
      t.getMem (frameAt p 9 k + w64 off) = s.getMem (frameAt p 9 k + w64 off) := by
    apply hm; intro r hr; rw [atN hp hk (by omega) off (by omega)]
    simp only [scratch,List.mem_cons,List.not_mem_nil,or_false] at hr
    have := hp.lo; interval_cases k <;> rcases hr with rfl|rfl|rfl|rfl|rfl <;> omega
  exact ⟨fun k hk h8 => ⟨(read k 32 hk (by omega) (by decide)).trans (h.1 k hk h8).1,
    (read k 40 hk (by omega) (by decide)).trans (h.1 k hk h8).2⟩,
    ⟨(read 5 48 (by decide) (by decide) (by decide)).trans h.2.1,
     (read 5 56 (by decide) (by decide) (by decide)).trans h.2.2⟩⟩

theorem node_lo0_xor (d : Node) (t : Nat) :
    nodeLo0 (d ^^^ BitVec.ofNat 129 t) = nodeLo0 d ^^^ BitVec.ofNat 64 t := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
  simp [hi, show i < 129 by omega]

theorem node_lo1_xor (d : Node) (t : Nat) (ht : t < 2 ^ 64) :
    nodeLo1 (d ^^^ BitVec.ofNat 129 t) = nodeLo1 d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt : t < 2 ^ (64 + i) := lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega))
  have htb : t.testBit (64 + i) = false := by
    first
      | exact Nat.testBit_lt_two_pow hlt
      | exact Nat.testBit_eq_false_of_lt hlt
  simp only [nodeLo1, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, htb]
  simp

theorem byte0_zext (w : Word) : (extractByte w 0).zeroExtend 64 = BitVec.ofNat 64 (w.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (by omega)]
  unfold extractByte
  simp <;> omega

theorem and255 (w : Word) : w &&& 255#64 = BitVec.ofNat 64 (w.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 (w.toNat % 256)).toNat = w.toNat % 256 := bv_ofNat_toNat_of_lt (by omega)
  have h2 : (255#64 : Word).toNat = 2 ^ 8 - 1 := rfl
  rw [h1, BitVec.toNat_and, h2, Nat.and_two_pow_sub_one_eq_mod]

theorem nodeLo0_mod256 (x : Node) : (nodeLo0 x).toNat % 256 = x.toNat % 256 := by
  rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 64)]

theorem ofNat64_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
  · intro h; rw [h]

theorem srl15_lt (n : Nat) (hn : n < 32768) :
    BitVec.ofNat 64 n >>> ((15#64 : Word).toNat % 64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]
  show n / 32768 = 0
  omega

theorem srl15_lt' (n : Nat) (hn : n < 32768) : BitVec.ofNat 64 n >>> 15 = 0#64 := srl15_lt n hn

theorem srl15_top : BitVec.ofNat 64 32768 >>> ((15#64 : Word).toNat % 64) = 1#64 := by decide
theorem srl15_top' : BitVec.ofNat 64 32768 >>> 15 = 1#64 := by decide

theorem inMerkle_xor_small {d : Node} (hd : InMerkle d) {t : Nat} (ht : t < 2 ^ 120) :
    InMerkle (d ^^^ BitVec.ofNat 129 t) := by
  unfold InMerkle MERKLE_RADIX HI_A LO_A at *
  have ht129 : t < 2 ^ 129 := lt_trans ht (by decide)
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht129]
  have hdiv : (d.toNat ^^^ t) / 2 ^ 120 = d.toNat / 2 ^ 120 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor]
    have hlt : t < 2 ^ (i + 120) := lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega))
    have hti : t.testBit (i + 120) = false := by
      first
        | exact Nat.testBit_lt_two_pow hlt
        | exact Nat.testBit_eq_false_of_lt hlt
    rw [hti, Bool.xor_false]
  have hd' : d.toNat / 2 ^ 120 < 136 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hd
  omega

private theorem call_step {image : Image} {base pc target ra : Word} {code : List (BitVec 32)} (idx : Nat)
    (hcode : CodeAt image base code) (w : BitVec 32) (off : BitVec 21) (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (hpc : base + BitVec.ofNat 64 (4 * idx) = pc) (htarget : pc + signExtend21 off = target)
    (hra : pc + 4#64 = ra) :
    ∀ s : MachineState, s.pc = pc → ∃ t, Steps image s 1 1 t ∧ t.pc = target ∧
      t.getReg .x1 = ra ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro s hs
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hcode idx w hw s (hs.trans hpc.symm), hdec]
  refine ⟨_, Steps.of_jal_ra hf, ?_, ?_, ?_, ?_⟩
  · show s.pc + signExtend21 off = target
    rw [hs, htarget]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs, hra]
  · intro r hr
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]


def pairClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12]

private theorem callPair_spec {image : Image} {hmmPC hnmPC X Y Z : Word}
    (hmm : CodeAt image hmmPC CODE_hash_merge_m) (hnm : CodeAt image hnmPC CODE_hout_nodem)
    (hY : Y &&& ~~~1#64 = Y) (hZ : Z &&& ~~~1#64 = Z)
    (c1 : ∀ s : MachineState, s.pc = X → ∃ t, Steps image s 1 1 t ∧ t.pc = hmmPC ∧
      t.getReg .x1 = Y ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a)
    (c2 : ∀ s : MachineState, s.pc = Y → ∃ t, Steps image s 1 1 t ∧ t.pc = hnmPC ∧
      t.getReg .x1 = Z ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a)
    (ly tree idx1 idx2 : Nat) (l r : Node) (s : MachineState) (hpc : s.pc = X)
    (ha0 : s.getReg .x10 = packHdr0 0 KIND_H_HT ly idx1 idx2 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = nodeLo0 l) (ha3 : s.getReg .x13 = nodeLo1 l)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r) (ha6 : s.getReg .x16 = nodeLo1 r)
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    SimRun image s (hQuery (wireH ly tree idx1 idx2 l r)) 35
      (fun u ans c =>
        u.pc = Z ∧
        u.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
        u.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
        u.getReg .x12 = 0#64 ∧
      RegsPreserved pairClob s u ∧
        MemEqOutside hashBufRange s u ∧
        c = ⟨35, 37 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  obtain ⟨u1, hst1, hu1pc, hu1ra, hu1reg, hu1mem⟩ := c1 s hpc
  have hmerge := hashMergeM_spec hmm u1 hu1pc KIND_H_HT ly tree idx1 idx2 l r
    (by rw [hu1reg .x10 (by decide), ha0]) (by rw [hu1reg .x11 (by decide), ha1])
    (by rw [hu1reg .x12 (by decide), ha2]) (by rw [hu1reg .x13 (by decide), ha3])
    (by rw [hu1reg .x14 (by decide), ha4]) (by rw [hu1reg .x15 (by decide), ha5])
    (by rw [hu1reg .x16 (by decide), ha6]) (by rw [hu1reg .x17 (by decide), ha7])
  have hrunM := SimRun.steps_then hst1 hmerge
  have hfin := SimRun.then_exists_steps hrunM (k := 14)
    (Q := fun u ans c =>
      u.pc = Z ∧
      u.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      u.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      u.getReg .x12 = 0#64 ∧
      RegsPreserved pairClob s u ∧
      MemEqOutside hashBufRange s u ∧
      c = ⟨35, 37 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩)
    (fun u2 ans c hP _ => by
      obtain ⟨c', ⟨hu2pc, ho0, ho8, ho16, _, hregM, hmemM, rfl⟩, _, rfl⟩ := hP
      have hu2pc' : u2.pc = Y := by rw [hu2pc, hu1ra, hY]
      obtain ⟨u3, hst3, hu3pc, hu3ra, hu3reg, hu3mem⟩ := c2 u2 hu2pc'
      obtain ⟨u4, hst4, hu4pc, hu4_10, hu4_11, hu4_12, hreg4, hmem4⟩ := houtNodeM_spec hnm u3 hu3pc ans
        (by rw [hu3mem]; exact ho0) (by rw [hu3mem]; exact ho8) (by rw [hu3mem]; exact ho16)
      refine ⟨u4, 14, 17, le_rfl, Steps.of_eq (hst3.trans hst4) rfl rfl, ?_, hu4_10, hu4_11, by simpa only [merkle_hiBit_zero (inMerkle_merkleNodeOf ans)] using hu4_12, ?_, ?_, ?_⟩
      · rw [hu4pc, hu3ra, hZ]
      · intro r hr
        have hrN : r ∉ houtNodeC1Clob := fun h => hr (by
          simp only [houtNodeC1Clob, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have hrM : r ∉ hashMergeMClob := fun h => hr (by
          simp only [hashMergeMClob, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have hr1 : r ∉ [Reg.x1] := fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide)
        rw [hreg4 r hrN, hu3reg r hr1, hregM r hrM, hu1reg r hr1]
      · intro a ha
        rw [hmem4, hu3mem, hmemM a ha, hu1mem]
      · rfl)
  exact hfin.conseq (by decide) (fun _ _ _ h _ => h)
/-- Relocating a conditional jump adds the same displacement to either destination. -/
private theorem relocateBranch {c : Bool} {yes no delta taken fallthrough : Word}
    (ht : yes + delta = taken) (hf : no + delta = fallthrough) :
    (if c then yes else no) + delta = (if c then taken else fallthrough) := by
  cases c with
  | false => exact hf
  | true => exact ht

private def dispatchBlk := (lowerWords.drop 0).take 2
shrincs_block dispatchSym := symRun {} dispatchBlk 0x1000#64 4
private theorem dispatchStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x359c#64) :
    ∃ u, Steps image s 2 2 u ∧ u.pc = (if !BitVec.ult (s.getReg .x20) 2#64 then 0x3688#64 else 0x35a4#64) ∧
      RegsPreserved [.x5] s u ∧
      (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = 2#64 := by
  have hs := symRun_reloc dispatchSym (by rfl) (CodeAt.sub hc 0 2 (by decide)) s hpc (by trivial)
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := dispatchSym.res.st) (by rfl) s _, ?_, ?_⟩
  · rw [SymState.toState_pc]
    simp only [dispatchSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add]
    exact relocateBranch rfl rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [dispatchSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [dispatchSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def zeroTestBlk := (lowerWords.drop 2).take 3
shrincs_block zeroTestSym := symRun {} zeroTestBlk 0x1000#64 5
private theorem zeroTestStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x35a4#64) (ok : zeroTestSym.res.obligs s) :
    ∃ u, Steps image s 3 3 u ∧ u.pc = (if ((s.getReg .x10) &&& 255#64) == (extractByte (s.getMem ((s.getReg .x2) + 0x68#64)) 0).zeroExtend 64 then 0x3688#64 else 0x35b0#64) ∧
      RegsPreserved [.x5,.x31] s u ∧
      (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x31 = (extractByte (s.getMem ((s.getReg .x2) + 0x68#64)) 0).zeroExtend 64 := by
  have hs := symRun_reloc zeroTestSym (by rfl) (CodeAt.sub hc 2 3 (by decide)) s hpc ok
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := zeroTestSym.res.st) (by rfl) s _, ?_, ?_⟩
  · rw [SymState.toState_pc]
    simp only [zeroTestSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add]
    exact relocateBranch rfl rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [zeroTestSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [zeroTestSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def initBlk := (lowerWords.drop 5).take 3
shrincs_block initSym := symRun {} initBlk 0x1000#64 5
private theorem initStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x35b0#64) :
    ∃ u, Steps image s 3 3 u ∧ u.pc = 0x35bc#64 ∧
      RegsPreserved [.x29,.x14,.x17] s u ∧
      (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x29 = 1#64 ∧
      u.getReg .x14 = 0#64 ∧
      u.getReg .x17 = 0#64 := by
  have hs := symRun_reloc initSym (by rfl) (CodeAt.sub hc 5 3 (by decide)) s hpc (by trivial)
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := initSym.res.st) (by rfl) s _, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc] <;>
    simp only [initSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [initSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [initSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [initSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [initSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def beginTrialBlk := (lowerWords.drop 8).take 5
shrincs_block beginTrialSym := symRun {} beginTrialBlk 0x1000#64 7
private theorem beginTrialStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x35bc#64) (ok : beginTrialSym.res.obligs s) :
    ∃ u, Steps image s 5 5 u ∧ u.pc = 0x35d0#64 ∧
      RegsPreserved [.x28,.x30,.x15,.x16] s u ∧
      (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x28 = ((s.getReg .x2) + 0xffffffffffffff00#64) ∧
      u.getReg .x30 = 5#64 ∧
      u.getReg .x15 = (s.getMem ((s.getReg .x2) + 0xffffffffffffff30#64) ^^^ (s.getReg .x29)) ∧
      u.getReg .x16 = s.getMem ((s.getReg .x2) + 0xffffffffffffff38#64) := by
  have hs := symRun_reloc beginTrialSym (by rfl) (CodeAt.sub hc 8 5 (by decide)) s hpc ok
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := beginTrialSym.res.st) (by rfl) s _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc] <;>
    simp only [beginTrialSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [beginTrialSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [beginTrialSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [beginTrialSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [beginTrialSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [beginTrialSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def prepareBlk := (lowerWords.drop 13).take 14
shrincs_block prepareSym := symRun {} prepareBlk 0x1000#64 16
private theorem prepareStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x35d0#64) (ok : prepareSym.res.obligs s) :
    ∃ u, Steps image s 14 14 u ∧ u.pc = 0x3608#64 ∧
      RegsPreserved [.x5,.x10,.x11,.x12,.x13] s u ∧
      (∀ a, u.getMem a = if a = ((s.getReg .x28) + 0x8#64) then (s.getReg .x16) else if a = (s.getReg .x28) then (s.getReg .x15) else s.getMem a) ∧
      u.getReg .x10 = ((((((512#64 >>> ((s.getReg .x30).toNat % 64)) + 0xffffffffffffffff#64) <<< 16) ||| ((s.getReg .x30) <<< 28)) ||| ((s.getReg .x20) <<< 12)) ||| 512#64) ∧
      u.getReg .x11 = (s.getReg .x21) ∧
      u.getReg .x12 = s.getMem ((s.getReg .x28) + 0x20#64) ∧
      u.getReg .x13 = s.getMem ((s.getReg .x28) + 0x28#64) := by
  have hs := symRun_reloc prepareSym (by rfl) (CodeAt.sub hc 13 14 (by decide)) s hpc ok
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := prepareSym.res.st) (by rfl) s _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc] <;>
    simp only [prepareSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [prepareSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [prepareSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [prepareSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [prepareSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [prepareSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def advanceBlk := (lowerWords.drop 29).take 5
shrincs_block advanceSym := symRun {} advanceBlk 0x1000#64 7
private theorem advanceStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x3610#64) :
    ∃ u, Steps image s 5 5 u ∧ u.pc = (if ((s.getReg .x28) + 0x40#64) != (s.getReg .x2) then 0x35d0#64 else 0x3624#64) ∧
      RegsPreserved [.x15,.x16,.x28,.x30] s u ∧
      (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x15 = (s.getReg .x10) ∧
      u.getReg .x16 = (s.getReg .x11) ∧
      u.getReg .x28 = ((s.getReg .x28) + 0x40#64) ∧
      u.getReg .x30 = ((s.getReg .x30) + 0x1#64) := by
  have hs := symRun_reloc advanceSym (by rfl) (CodeAt.sub hc 29 5 (by decide)) s hpc (by trivial)
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := advanceSym.res.st) (by rfl) s _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    simp only [advanceSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add]
    exact relocateBranch rfl rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [advanceSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [advanceSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [advanceSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [advanceSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [advanceSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def checkYBlk := (lowerWords.drop 34).take 2
shrincs_block checkYSym := symRun {} checkYBlk 0x1000#64 4
private theorem checkYStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x3624#64) :
    ∃ u, Steps image s 2 2 u ∧ u.pc = (if ((s.getReg .x10) &&& 255#64) == (s.getReg .x31) then 0x3640#64 else 0x362c#64) ∧
      RegsPreserved [.x5] s u ∧
      ∀ a, u.getMem a = s.getMem a := by
  have hs := symRun_reloc checkYSym (by rfl) (CodeAt.sub hc 34 2 (by decide)) s hpc (by trivial)
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := checkYSym.res.st) (by rfl) s _, ?_⟩
  · rw [SymState.toState_pc]
    simp only [checkYSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add]
    exact relocateBranch rfl rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [checkYSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def bumpBlk := (lowerWords.drop 36).take 3
shrincs_block bumpSym := symRun {} bumpBlk 0x1000#64 5
private theorem bumpStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x362c#64) :
    ∃ u, Steps image s 3 3 u ∧ u.pc = (if (((s.getReg .x29) + 0x1#64) >>> 15) == 0#64 then 0x35bc#64 else 0x3638#64) ∧
      RegsPreserved [.x5,.x29] s u ∧
      (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x29 = ((s.getReg .x29) + 0x1#64) := by
  have hs := symRun_reloc bumpSym (by rfl) (CodeAt.sub hc 36 3 (by decide)) s hpc (by trivial)
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := bumpSym.res.st) (by rfl) s _, ?_, ?_⟩
  · rw [SymState.toState_pc]
    simp only [bumpSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add]
    exact relocateBranch rfl rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [bumpSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [bumpSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def abortBlk := (lowerWords.drop 39).take 2
shrincs_block abortSym := symRun {} abortBlk 0x1000#64 4
private theorem abortStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x3638#64) :
    ∃ u, Steps image s 2 2 u ∧ u.pc = 0x30c8#64 ∧
      RegsPreserved [.x10] s u ∧
      (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x10 = 0xfffffffffffffffe#64 := by
  have hs := symRun_reloc abortSym (by rfl) (CodeAt.sub hc 39 2 (by decide)) s hpc (by trivial)
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := abortSym.res.st) (by rfl) s _, ?_, ?_⟩
  · rw [SymState.toState_pc] <;>
    simp only [abortSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [abortSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [abortSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def hitBlk := (lowerWords.drop 41).take 1
shrincs_block hitSym := symRun {} hitBlk 0x1000#64 3
private theorem hitStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x3640#64) :
    ∃ u, Steps image s 1 1 u ∧ u.pc = (if BitVec.ult (s.getReg .x22) (s.getReg .x18) then 0x3688#64 else 0x3644#64) ∧
      RegsPreserved [] s u ∧
      ∀ a, u.getMem a = s.getMem a := by
  have hs := symRun_reloc hitSym (by rfl) (CodeAt.sub hc 41 1 (by decide)) s hpc (by trivial)
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := hitSym.res.st) (by rfl) s _, ?_⟩
  · rw [SymState.toState_pc]
    simp only [hitSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add]
    exact relocateBranch rfl rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [hitSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def heightInitBlk := (lowerWords.drop 42).take 3
shrincs_block heightInitSym := symRun {} heightInitBlk 0x1000#64 5
private theorem heightInitStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x3644#64) :
    ∃ u, Steps image s 3 3 u ∧ u.pc = 0x3650#64 ∧
      RegsPreserved [.x5,.x6,.x7] s u ∧
      (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = 8#64 ∧
      u.getReg .x6 = 768#64 ∧
      u.getReg .x7 = ((s.getReg .x2) + 0xffffffffffffffc0#64) := by
  have hs := symRun_reloc heightInitSym (by rfl) (CodeAt.sub hc 42 3 (by decide)) s hpc (by trivial)
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := heightInitSym.res.st) (by rfl) s _, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc] <;>
    simp only [heightInitSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [heightInitSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [heightInitSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [heightInitSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [heightInitSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def heightTestBlk := (lowerWords.drop 45).take 1
shrincs_block heightTestSym := symRun {} heightTestBlk 0x1000#64 3
private theorem heightTestStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x3650#64) :
    ∃ u, Steps image s 1 1 u ∧ u.pc = (if BitVec.ult (s.getReg .x22) (s.getReg .x6) then 0x3668#64 else 0x3654#64) ∧
      RegsPreserved [] s u ∧
      ∀ a, u.getMem a = s.getMem a := by
  have hs := symRun_reloc heightTestSym (by rfl) (CodeAt.sub hc 45 1 (by decide)) s hpc (by trivial)
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := heightTestSym.res.st) (by rfl) s _, ?_⟩
  · rw [SymState.toState_pc]
    simp only [heightTestSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add]
    exact relocateBranch rfl rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [heightTestSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def heightNextBlk := (lowerWords.drop 46).take 5
shrincs_block heightNextSym := symRun {} heightNextBlk 0x1000#64 7
private theorem heightNextStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x3654#64) :
    ∃ u, Steps image s 5 5 u ∧ u.pc = 0x3650#64 ∧
      RegsPreserved [.x5,.x6,.x7] s u ∧
      (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = ((s.getReg .x5) + 0xffffffffffffffff#64) ∧
      u.getReg .x6 = (((s.getReg .x6) + 0x400#64) >>> 1) ∧
      u.getReg .x7 = ((s.getReg .x7) + 0xffffffffffffffc0#64) := by
  have hs := symRun_reloc heightNextSym (by rfl) (CodeAt.sub hc 46 5 (by decide)) s hpc (by trivial)
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := heightNextSym.res.st) (by rfl) s _, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc] <;>
    simp only [heightNextSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [heightNextSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [heightNextSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [heightNextSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [heightNextSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def patchLoBlk := (lowerWords.drop 51).take 6
shrincs_block patchLoSym := symRun {} patchLoBlk 0x1000#64 8
private theorem patchLoStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x3668#64) (ok : patchLoSym.res.obligs s) :
    ∃ u, Steps image s 6 6 u ∧ u.pc = 0x3680#64 ∧
      RegsPreserved [.x5,.x6] s u ∧
      (∀ a, u.getMem a = if a = (((s.getReg .x5) <<< 5) + 0x5c600#64) then s.getMem (s.getReg .x7) else s.getMem a) ∧
      u.getReg .x6 = (((s.getReg .x5) <<< 5) + 0x5c600#64) := by
  have hs := symRun_reloc patchLoSym (by rfl) (CodeAt.sub hc 51 6 (by decide)) s hpc ok
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := patchLoSym.res.st) (by rfl) s _, ?_, ?_⟩
  · rw [SymState.toState_pc] <;>
    simp only [patchLoSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [patchLoSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · rw [SymState.toState_getReg] <;> simp only [patchLoSym.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def patchHiBlk := (lowerWords.drop 57).take 2
shrincs_block patchHiSym := symRun {} patchHiBlk 0x1000#64 4
private theorem patchHiStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x3680#64) (ok : patchHiSym.res.obligs s) :
    ∃ u, Steps image s 2 2 u ∧ u.pc = 0x3688#64 ∧
      RegsPreserved [.x5] s u ∧
      (∀ a, u.getMem a = if a = ((s.getReg .x6) + 0x8#64) then s.getMem ((s.getReg .x7) + 0x8#64) else s.getMem a) := by
  have hs := symRun_reloc patchHiSym (by rfl) (CodeAt.sub hc 57 2 (by decide)) s hpc ok
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := patchHiSym.res.st) (by rfl) s _, ?_⟩
  · rw [SymState.toState_pc] <;>
    simp only [patchHiSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [patchHiSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def rejoinBlk := (lowerWords.drop 59).take 2
shrincs_block rejoinSym := symRun {} rejoinBlk 0x1000#64 4
private theorem rejoinStep {image : Image} (hc : LowerCode image) (s : MachineState)
    (hpc : s.pc = 0x3688#64) (ok : rejoinSym.res.obligs s) :
    ∃ u, Steps image s 2 2 u ∧ u.pc = 0x2f54#64 ∧
      RegsPreserved [] s u ∧
      (∀ a, u.getMem a = if a = ((s.getReg .x2) + 0x80#64) then (s.getReg .x10) else s.getMem a) := by
  have hs := symRun_reloc rejoinSym (by rfl) (CodeAt.sub hc 59 2 (by decide)) s hpc ok
  refine ⟨_, Steps.of_eq hs rfl rfl, ?_, SymState.regsPreserved (st := rejoinSym.res.st) (by rfl) s _, ?_⟩
  · rw [SymState.toState_pc] <;>
    simp only [rejoinSym.res, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl
  · intro a; rw [SymState.toState_getMem] <;> simp only [rejoinSym.res, memEval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval, Addr.eval, BitVec.add_zero, BitVec.zero_add] <;> rfl

private def trialClob : List Reg :=
  [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x28,.x30]

private theorem scratch_hash {p : Word} {s t : MachineState} (hm : MemEqOutside hashBufRange s t) :
    MemEqOutside (scratch p) s t :=
  hm.sgWeaken (fun r hr => by
    change r ∈ [(0x1000, 0x1060)] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨(0x1000,0x1060),List.mem_cons_self ..,le_rfl,le_rfl⟩)

private theorem scratch_slot {p : Word} (hp : Stack p) {k : Nat} (hk : 5 ≤ k) (hh : k < 9)
    (off : Nat) (ho : off = 0 ∨ off = 8) {a : Word}
    (ha : ∀ r ∈ scratch p, a.toNat < r.1 ∨ r.2 ≤ a.toNat) :
    a ≠ frameAt p 9 k + w64 off := by
  intro eq; subst a; have := hp.lo
  have hn := atN hp hk (by omega) off (by omega)
  interval_cases k
  · have h := ha (p.toNat-256,p.toNat-240) (by simp [scratch])
    dsimp only at h; omega
  · have h := ha (p.toNat-192,p.toNat-176) (by simp [scratch])
    dsimp only at h; omega
  · have h := ha (p.toNat-128,p.toNat-112) (by simp [scratch])
    dsimp only at h; omega
  · have h := ha (p.toNat-64,p.toNat-48) (by simp [scratch])
    dsimp only at h; omega

private theorem advanceFrame {p : Word} (hp : Stack p) {k : Nat} (hk : 5 ≤ k) (hh : k < 9) :
    frameAt p 9 k + 64#64 = frameAt p 9 (k+1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, at0 hp hk (by omega), at0 hp (by omega) (by omega)]
  have := hp.lo; have := hp.hi; change (_ + 64) % 2^64 = _; omega

private structure TrialInv (p : Word) (rs : RightRows) (ly tree wanted t : Nat) (s : MachineState) : Prop where
  sp : s.getReg .x2 = p
  layer : s.getReg .x20 = w64 ly
  treeR : s.getReg .x21 = w64 tree
  target : s.getReg .x31 = w64 wanted
  ctr : s.getReg .x29 = w64 t
  zeroL : s.getReg .x14 = 0#64
  zeroR : s.getReg .x17 = 0#64
  rows : RightSpineAt p s rs

private theorem TrialInv.transport {p rs ly tree wanted n s t} (hp : Stack p)
    (i : TrialInv p rs ly tree wanted n s) (pr : RegsPreserved trialClob s t)
    (hm : MemEqOutside (scratch p) s t) : TrialInv p rs ly tree wanted n t :=
  ⟨(pr _ (by decide)).trans i.sp,(pr _ (by decide)).trans i.layer,(pr _ (by decide)).trans i.treeR,
   (pr _ (by decide)).trans i.target,(pr _ (by decide)).trans i.ctr,(pr _ (by decide)).trans i.zeroL,
   (pr _ (by decide)).trans i.zeroR,RightSpineAt.transport hp i.rows hm⟩

private structure Incoming (p : Word) (k : Nat) (r : Node) (s : MachineState) : Prop where
  lo : s.getReg .x15 = nodeLo0 r
  hi : s.getReg .x16 = nodeLo1 r
  frame : s.getReg .x28 = frameAt p 9 k
  height : s.getReg .x30 = w64 k

private theorem join_spec {image : Image} (hc : LowerCode image) (hl : HtLeafCode image SG_PC_hout_nodem)
    {p : Word} {rs : RightRows} {ly tree wanted t : Nat} (hp : Stack p) (hly : ly < 2)
    (k : Nat) (hk : 5 ≤ k) (hh : k < 9)
    (r : Node) (hr : InMerkle r) (hsib : InMerkle (rs k).1)
    (s : MachineState) (hpc : s.pc = 0x35d0#64) (i : TrialInv p rs ly tree wanted t s)
    (inc : Incoming p k r s) :
    SimRun image s (merge ly tree k (rs k).1 r) 54
      (fun v n c => v.pc = (if k=8 then 0x3624#64 else 0x35d0#64) ∧
        RegsPreserved trialClob s v ∧ MemEqOutside (scratch p) s v ∧
        Incoming p (k+1) n v ∧ v.getReg .x10 = nodeLo0 n ∧ v.getReg .x11 = nodeLo1 n ∧
        v.getReg .x12 = 0#64 ∧ InMerkle n ∧ twoAt v (frameAt p 9 k) 0 r ∧
        (∀ j, 5 ≤ j → j < k → ∀ x, twoAt s (frameAt p 9 j) 0 x → twoAt v (frameAt p 9 j) 0 x) ∧
        c = ⟨54,186,1,1⟩) := by
  have hlo := hp.lo; have hhi := hp.hi; have hal := hp.align
  have valid (off : Nat) (hh' : off ≤ 56) (ha : off % 8 = 0) :
      accessValid (frameAt p 9 k + w64 off) 8 = true :=
    bgsAccessValid8 (by rw [atN hp hk (by omega) off hh']; change _ ≤ 0x1000000; omega)
      (by rw [atN hp hk (by omega) off hh']; omega)
  obtain ⟨u,st,upc,ur,um,u10,u11,u12,u13⟩ := prepareStep hc s hpc (by
    dsimp only [Result.obligs, Oblig.all, prepareSym.res, Oblig.holds, Addr.eval, E.eval]
    rw [inc.frame]
    exact ⟨valid 40 (by decide) (by decide), valid 32 (by decide) (by decide),
           valid 8 (by decide) (by decide), valid 0 (by decide) (by decide)⟩)
  have hdr : u.getReg .x10 = packHdr0 0 KIND_H_HT ly (512/2^k-1) k 0 0 := by
    rw [u10, inc.height, i.layer]
    interval_cases ly <;> interval_cases k <;> decide
  have pair := callPair_spec (X := 0x3608#64) (Y := 0x360c#64) (Z := 0x3610#64)
    hl.hmm hl.hnm (by decide) (by decide)
    (call_step 27 hc 0xd35fd0ef#32 0x1fdd34#21 rfl rfl rfl rfl rfl)
    (call_step 28 hc 0xcfdfd0ef#32 0x1fdcfc#21 rfl rfl rfl rfl rfl)
    ly tree (512/2^k-1) k (rs k).1 r u upc hdr (u11.trans i.treeR)
    (by rw [u12,inc.frame]; exact (i.rows.1 k hk hh).1)
    (by rw [u13,inc.frame]; exact (i.rows.1 k hk hh).2)
    (by rw [ur _ (by decide),i.zeroL,merkle_hiBit_zero hsib] <;> rfl)
    ((ur _ (by decide)).trans inc.lo) ((ur _ (by decide)).trans inc.hi)
    (by rw [ur _ (by decide),i.zeroR,merkle_hiBit_zero hr] <;> rfl)
  have run := SimRun.map merkleNodeOf (SimRun.steps_then st pair)
  apply SimRun.then_exists_steps (k := 5) run
  rintro z n _ ⟨raw,⟨c,⟨pcz,z0,z1,z2,pr,hm,rfl⟩,_,rfl⟩,rfl⟩ _
  obtain ⟨v,sv,pcv,vr,vm,v0,v1,vf,vk⟩ := advanceStep hc z pcz
  have hzf := (pr .x28 (by decide)).trans ((ur .x28 (by decide)).trans inc.frame)
  have hzh := (pr .x30 (by decide)).trans ((ur .x30 (by decide)).trans inc.height)
  have hzp := (pr .x2 (by decide)).trans ((ur .x2 (by decide)).trans i.sp)
  have stMem (a : Word) (ha : 0x1060 ≤ a.toNat) :
      v.getMem a = (if a = frameAt p 9 k + 8#64 then nodeLo1 r else
                    if a = frameAt p 9 k then nodeLo0 r else s.getMem a) := by
    rw [vm,hm a (by intro R hR; simp [hashBufRange] at hR; subst hR; right; exact ha),um,
        inc.frame, inc.lo, inc.hi]
  have pr' : RegsPreserved trialClob s v :=
    (ur.sgWeaken (by decide)).sgComp ((pr.sgWeaken (by decide)).sgComp (vr.sgWeaken (by decide)))
  have f0 := at0 hp hk (by omega)
  have f8 := at8 hp hk (by omega)
  refine ⟨v,5,5,le_rfl,sv,?_,pr',?_,⟨v0.trans z0,v1.trans z1,?_,?_⟩,
    (vr _ (by decide)).trans z0,(vr _ (by decide)).trans z1,(vr _ (by decide)).trans z2,
    inMerkle_merkleNodeOf _,?_,?_,rfl⟩
  · rw [pcv,hzf,hzp,advanceFrame hp hk hh]
    by_cases h8 : k=8
    · subst k; simp [frameAt, w64]
    · have hn : frameAt p 9 (k+1) ≠ p := by
        intro e; have := congrArg BitVec.toNat e; rw [at0 hp (by omega) (by omega)] at this; omega
      simp [h8,hn]
  · intro a ha
    have ne0 : a ≠ frameAt p 9 k := by simpa using scratch_slot hp hk hh 0 (Or.inl rfl) ha
    have ne8 := scratch_slot hp hk hh 8 (Or.inr rfl) ha
    rw [vm, hm a (fun R hR => ha R (by simp [hashBufRange] at hR; subst hR; exact List.mem_cons_self ..)),
        um, inc.frame, if_neg ne8, if_neg ne0]
  · rw [vf,hzf,advanceFrame hp hk hh]
  · rw [vk,hzh]; exact bv_ofNat_add k 1
  · have ne := addr_ne f0 f8 (by omega)
    constructor
    · change v.getMem (frameAt p 9 k + 0#64) = nodeLo0 r
      rw [BitVec.add_zero, stMem (frameAt p 9 k) (by rw [f0]; omega), if_neg ne, if_pos rfl]
    · change v.getMem (frameAt p 9 k + 8#64) = nodeLo1 r
      rw [stMem (frameAt p 9 k + 8#64) (by rw [f8]; omega), if_pos rfl]
  · intro j hj hjk x hx
    have read (off : Nat) (ho : off = 0 ∨ off = 8) :
        v.getMem (frameAt p 9 j + w64 off) = s.getMem (frameAt p 9 j + w64 off) := by
      have hn := atN hp hj (by omega) off (by omega)
      have ne8 := addr_ne hn f8 (by omega)
      have ne0 := addr_ne hn f0 (by omega)
      rw [stMem (frameAt p 9 j + w64 off) (by rw [hn]; omega), if_neg ne8, if_neg ne0]
    exact ⟨(read 0 (Or.inl rfl)).trans hx.1,(read 8 (Or.inr rfl)).trans hx.2⟩
private theorem seqExact {image s α β} {m : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {P : MachineState → α → Prop} {Q : MachineState → β → Prop} {a b : ExecCost}
    (run : SimRun image s m a.steps (fun t x c => P t x ∧ c=a))
    (next : ∀ t x, P t x → SimRun image t (f x) b.steps (fun u y c => Q u y ∧ c=b)) :
    SimRun image s (m >>= f) (a.steps+b.steps) (fun u y c => Q u y ∧ c=a.add b) := by
  apply (run.bind (P₂ := fun _ _ _ u y c => Q u y ∧ c=b) (fun t x _ h _ => next t x h.1)).conseq le_rfl
  rintro u y _ ⟨_,_,_,_,⟨_,rfl⟩,_,⟨hy,rfl⟩,_,rfl⟩ _; exact ⟨hy,rfl⟩

private def pathSaved (p : Word) (s : MachineState) (v : Path) : Prop :=
  ∀ k, 5 ≤ k → k ≤ 8 → twoAt s (frameAt p 9 k) 0 (pathNode v (k-5))

private structure CandidatePost (p : Word) (s u : MachineState) (v : Path) : Prop where
  pc : u.pc = 0x3624#64
  pr : RegsPreserved trialClob s u
  mem : MemEqOutside (scratch p) s u
  lo : u.getReg .x10 = nodeLo0 v.2.2.2.2
  hi : u.getReg .x11 = nodeLo1 v.2.2.2.2
  high : u.getReg .x12 = 0#64
  saved : pathSaved p u v
  good : ∀ k, InMerkle (pathNode v k)

private theorem candidate_spec {image} (hc : LowerCode image) (hl : HtLeafCode image SG_PC_hout_nodem)
    {p : Word} {rs : RightRows} {ly tree wanted t : Nat} (hp : Stack p) (hly : ly < 2) (ht : t < PAD_TRIALS)
    (hg : ∀ k, 5 ≤ k → k ≤ 8 → InMerkle (rs k).1 ∧ InMerkle (rs k).2)
    (s : MachineState) (hpc : s.pc = 0x35bc#64) (inv : TrialInv p rs ly tree wanted t s) :
    SimRun image s (candidate ly tree rs t) 221 (fun u v c => CandidatePost p s u v ∧ c=⟨221,749,4,4⟩) := by
  have hlo := hp.lo; have hhi := hp.hi; have ha := hp.align
  have frame : p + 0xffffffffffffff00#64 = frameAt p 9 5 := by
    rw [bv_add_neg_const p _ 256 (by omega) (by omega) (by decide)] <;> rfl
  have ptr (x y : Word) (e : 0xffffffffffffff00#64 + x = y) :
      p+y = frameAt p 9 5+x := by rw [← frame, BitVec.add_assoc,e]
  have e0 := ptr 48#64 0xffffffffffffff30#64 (by decide)
  have e1 := ptr 56#64 0xffffffffffffff38#64 (by decide)
  have ok (off : Nat) (hh : off=48 ∨ off=56) :
      accessValid (frameAt p 9 5 + w64 off) 8 = true := by
    have hn := atN hp (k:=5) (by decide) (by decide) off (by omega)
    exact bgsAccessValid8 (by rw [hn]; change _ ≤ 0x1000000; omega) (by rw [hn]; omega)
  obtain ⟨s5,st,pc5,pr5,m5,f5,k5,d0,d1⟩ := beginTrialStep hc s hpc (by
    dsimp only [Result.obligs,Oblig.all,beginTrialSym.res,Oblig.holds,Addr.eval,E.eval]
    rw [inv.sp,e0,e1]; exact ⟨ok _ (Or.inr rfl),ok _ (Or.inl rfl)⟩)
  let d := (rs 5).2 ^^^ BitVec.ofNat 129 t
  have gd : InMerkle d := inMerkle_xor_small (hg 5 (by decide) (by decide)).2 (by change t < 32768 at ht; omega)
  have i5 := inv.transport hp (pr5.sgWeaken (by decide)) (show MemEqOutside (scratch p) s s5 from fun a _ => m5 a)
  have in5 : Incoming p 5 d s5 := ⟨by rw [d0,inv.sp,e0,inv.rows.2.1,inv.ctr,node_lo0_xor],
    by rw [d1,inv.sp,e1,inv.rows.2.2,node_lo1_xor _ t (by change t < 32768 at ht; omega)],
    by rw [f5,inv.sp,frame],k5⟩
  have stages : SimRun image s5 (candidate ly tree rs t) 216
      (fun u v c => CandidatePost p s u v ∧ c=⟨216,744,4,4⟩) := by
    unfold candidate
    have j5 := join_spec hc hl hp hly 5 (by decide) (by decide) d gd (hg 5 (by decide) (by decide)).1 s5 pc5 i5 in5
    apply seqExact (a := ⟨54,186,1,1⟩) (b := ⟨162,558,3,3⟩)
      (P := fun v n => v.pc = 0x35d0#64 ∧
        RegsPreserved trialClob s5 v ∧
        MemEqOutside (scratch p) s5 v ∧
        Incoming p 6 n v ∧
        v.getReg .x10 = nodeLo0 n ∧
        v.getReg .x11 = nodeLo1 n ∧
        v.getReg .x12 = 0#64 ∧
        InMerkle n ∧
        twoAt v (frameAt p 9 5) 0 d ∧
        ∀ j, 5 ≤ j → j < 5 → ∀ x, twoAt s5 (frameAt p 9 j) 0 x → twoAt v (frameAt p 9 j) 0 x)
      (j5.conseq le_rfl (fun v n c ⟨a,b,d,e,f,g,h,i,j,k,m⟩ _ => ⟨⟨a,b,d,e,f,g,h,i,j,k⟩,m⟩))
    rintro s6 n6 ⟨pc6,pr5j,m5j,in6,lo6,hi6,z6,g6,save5,prev5⟩
    have i6 := i5.transport hp pr5j m5j
    have j6 := join_spec hc hl hp hly 6 (by decide) (by decide) n6 g6 (hg 6 (by decide) (by decide)).1 s6 pc6 i6 in6
    apply seqExact (a := ⟨54,186,1,1⟩) (b := ⟨108,372,2,2⟩)
      (P := fun v n => v.pc = 0x35d0#64 ∧
        RegsPreserved trialClob s6 v ∧
        MemEqOutside (scratch p) s6 v ∧
        Incoming p 7 n v ∧
        v.getReg .x10 = nodeLo0 n ∧
        v.getReg .x11 = nodeLo1 n ∧
        v.getReg .x12 = 0#64 ∧
        InMerkle n ∧
        twoAt v (frameAt p 9 6) 0 n6 ∧
        ∀ j, 5 ≤ j → j < 6 → ∀ x, twoAt s6 (frameAt p 9 j) 0 x → twoAt v (frameAt p 9 j) 0 x)
      (j6.conseq le_rfl (fun v n c ⟨a,b,d,e,f,g,h,i,j,k,m⟩ _ => ⟨⟨a,b,d,e,f,g,h,i,j,k⟩,m⟩))
    rintro s7 n7 ⟨pc7,pr6j,m6j,in7,lo7,hi7,z7,g7,save6,prev6⟩
    have i7 := i6.transport hp pr6j m6j
    have j7 := join_spec hc hl hp hly 7 (by decide) (by decide) n7 g7 (hg 7 (by decide) (by decide)).1 s7 pc7 i7 in7
    apply seqExact (a := ⟨54,186,1,1⟩) (b := ⟨54,186,1,1⟩)
      (P := fun v n => v.pc = 0x35d0#64 ∧
        RegsPreserved trialClob s7 v ∧
        MemEqOutside (scratch p) s7 v ∧
        Incoming p 8 n v ∧
        v.getReg .x10 = nodeLo0 n ∧
        v.getReg .x11 = nodeLo1 n ∧
        v.getReg .x12 = 0#64 ∧
        InMerkle n ∧
        twoAt v (frameAt p 9 7) 0 n7 ∧
        ∀ j, 5 ≤ j → j < 7 → ∀ x, twoAt s7 (frameAt p 9 j) 0 x → twoAt v (frameAt p 9 j) 0 x)
      (j7.conseq le_rfl (fun v n c ⟨a,b,d,e,f,g,h,i,j,k,m⟩ _ => ⟨⟨a,b,d,e,f,g,h,i,j,k⟩,m⟩))
    rintro s8 n8 ⟨pc8,pr7j,m7j,in8,lo8,hi8,z8,g8,save7,prev7⟩
    have i8 := i7.transport hp pr7j m7j
    have j8 := join_spec hc hl hp hly 8 (by decide) (by decide) n8 g8 (hg 8 (by decide) (by decide)).1 s8 pc8 i8 in8
    apply seqExact (a := ⟨54,186,1,1⟩) (b := ⟨0,0,0,0⟩)
      (P := fun v n => v.pc = 0x3624#64 ∧
        RegsPreserved trialClob s8 v ∧
        MemEqOutside (scratch p) s8 v ∧
        Incoming p 9 n v ∧
        v.getReg .x10 = nodeLo0 n ∧
        v.getReg .x11 = nodeLo1 n ∧
        v.getReg .x12 = 0#64 ∧
        InMerkle n ∧
        twoAt v (frameAt p 9 8) 0 n8 ∧
        ∀ j, 5 ≤ j → j < 8 → ∀ x, twoAt s8 (frameAt p 9 j) 0 x → twoAt v (frameAt p 9 j) 0 x)
      (j8.conseq le_rfl (fun v n c ⟨a,b,d,e,f,g,h,i,j,k,m⟩ _ => ⟨⟨a,b,d,e,f,g,h,i,j,k⟩,m⟩))
    rintro s9 n9 ⟨pc9,pr8j,m8j,in9,lo9,hi9,z9,g9,save8,prev8⟩
    apply (SimRun.of_steps_val _ (Steps.refl s9)).conseq le_rfl
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    refine ⟨⟨pc9,(pr5.sgWeaken (by decide)).sgComp (pr5j.sgComp (pr6j.sgComp (pr7j.sgComp pr8j))),
      fun a ha => ((m5j.trans (m6j.trans (m7j.trans m8j))) a ha).trans (m5 a),
      lo9,hi9,z9,?_,?_⟩,rfl⟩
    · intro k low high; interval_cases k
      · exact prev8 5 (by decide) (by decide) _ (prev7 5 (by decide) (by decide) _ (prev6 5 (by decide) (by decide) _ save5))
      · exact prev8 6 (by decide) (by decide) _ (prev7 6 (by decide) (by decide) _ save6)
      · exact prev8 7 (by decide) (by decide) _ save7
      · exact save8
    · intro k
      rcases k with _|k
      · exact gd
      rcases k with _|k
      · exact g6
      rcases k with _|k
      · exact g7
      rcases k with _|k
      · exact g8
      · exact g9
  apply (SimRun.steps_then st stages).conseq le_rfl
  rintro u v _ ⟨_,⟨h,rfl⟩,_,rfl⟩ _; exact ⟨h,rfl⟩

private def PaidPost (p : Word) (ly start fuel : Nat) (s u : MachineState)
    (out : PadResult (PadSpine ly)) (c : ExecCost) : Prop :=
  RegsPreserved callerClob s u ∧ MemEqOutside (scratch p) s u ∧
  match out with
  | .exhausted => u.pc = 0x3638#64 ∧ c=⟨226*fuel,754*fuel,4*fuel,4*fuel⟩
  | .found w =>
    u.pc = 0x3640#64 ∧ start ≤ w.tweak ∧ w.tweak < start+fuel ∧
    u.getReg .x10 = nodeLo0 (atHeight w 9) ∧ u.getReg .x11 = nodeLo1 (atHeight w 9) ∧
    u.getReg .x12 = 0#64 ∧ (∀ k, InMerkle (atHeight w k)) ∧
    (∀ k, 5 ≤ k → k ≤ 8 → twoAt u (frameAt p 9 k) 0 (atHeight w k)) ∧
    c=⟨226*(w.tweak-start)+223,754*(w.tweak-start)+751,4*(w.tweak-start)+4,4*(w.tweak-start)+4⟩

private theorem paid_zero (ly tree : Nat) (i : PadInputs ly) (t : Nat) :
    padNonzeroM ly tree i 0 t = pure .exhausted := by
  rw [padNonzeroM]

/-- Variable remaining fuel. The endpoint equation is what makes the hardware
shift-by-15 test equivalent to the ideal zero-fuel branch. -/
private theorem loop_spec {image} (eqs : PadEquations) (hc : LowerCode image)
    (hl : HtLeafCode image SG_PC_hout_nodem) {p : Word} {rs : RightRows} {ly tree : Nat}
    (hp : Stack p) (hly : ly < 2)
    (l r : Node) (hg : ∀ k, 5 ≤ k → k ≤ 8 → InMerkle (rs k).1 ∧ InMerkle (rs k).2) :
    ∀ fuel t, 0 < t → t+fuel = PAD_TRIALS → ∀ s : MachineState,
      s.pc = (if fuel=0 then 0x3638#64 else 0x35bc#64) →
      TrialInv p rs ly tree (l.toNat%256) t s →
      SimRun image s (padNonzeroM ly tree (inputs ly l r rs) fuel t) (226*fuel)
        (PaidPost p ly t fuel s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t pos last s pc inv
    rw [paid_zero]
    apply (SimRun.of_steps_val (PadResult.exhausted : PadResult (PadSpine ly)) (Steps.refl s)).conseq (by omega)
    rintro u out cost ⟨hu, hout, hcst⟩ _
    subst u
    subst out
    subst cost
    have pc0 : s.pc = 0x3638#64 := pc
    exact ⟨RegsPreserved.refl callerClob s, MemEqOutside.refl (scratch p) s, pc0, rfl⟩
  | succ fuel ih =>
    intro t pos last s pc inv
    have ht : t < PAD_TRIALS := by omega
    have hbound : t+fuel < PAD_TRIALS := by omega
    have hj : padJoins ly = 4 := by interval_cases ly <;> decide
    rw [eqs.succ _ _ _ _ _ _ _ hly pos hbound]
    have trial := candidate_spec hc hl hp hly ht hg s (by simpa only [Nat.succ_ne_zero,if_false] using pc) inv
    have run := trial.bind
      (ideal₂ := fun v => if v.2.2.2.2.toNat%256 = l.toNat%256 then pure (.found (spine ly t v))
        else padNonzeroM ly tree (inputs ly l r rs) fuel (t+1))
      (m₂ := 5+226*fuel)
      (P₂ := fun _ _ c₁ z w c₂ => PaidPost p ly t (fuel+1) s z w (c₁.add c₂))
      (fun u v c₁ ⟨post,hcost⟩ _ => by
        obtain ⟨z,st,pcz,zr,zm⟩ := checkYStep hc u post.pc
        have iu := inv.transport hp post.pr post.mem
        have cmp : ((u.getReg .x10 &&& 255#64) = u.getReg .x31) ↔
            v.2.2.2.2.toNat%256 = l.toNat%256 := by
          rw [post.lo,iu.target,and255,nodeLo0_mod256]; exact ofNat64_eq_iff (by omega) (by omega)
        have prm : RegsPreserved callerClob s z :=
          (post.pr.sgWeaken (by decide)).sgComp (zr.sgWeaken (by decide))
        have mem : MemEqOutside (scratch p) s z := fun a ha => (zm a).trans (post.mem a ha)
        by_cases hit : v.2.2.2.2.toNat%256 = l.toNat%256
        · rw [if_pos hit]
          apply (SimRun.of_steps_val _ st).conseq (by omega)
          rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
          have yat : atHeight (spine ly t v) 9 = v.2.2.2.2 := by
            change pathNode v (min 4 (padJoins ly)) = _
            rw [hj] <;> rfl
          refine ⟨prm,mem,pcz.trans (if_pos (beq_iff_eq.mpr (cmp.mpr hit))),
            le_rfl,show t < t + (fuel+1) by omega,
            (zr _ (by decide)).trans (post.lo.trans (congrArg nodeLo0 yat.symm)),
            (zr _ (by decide)).trans (post.hi.trans (congrArg nodeLo1 yat.symm)),
            (zr _ (by decide)).trans post.high,fun k => post.good (min (k-5) (padJoins ly)),?_,?_⟩
          · intro k lo hi
            have e : atHeight (spine ly t v) k = pathNode v (k-5) := by
              change pathNode v (min (k-5) (padJoins ly)) = _
              rw [hj, Nat.min_eq_left (by omega : k-5 ≤ 4)]
            rw [e]; exact ⟨(zm _).trans (post.saved k lo hi).1,(zm _).trans (post.saved k lo hi).2⟩
          · rw [hcost]; simp only [spine,Nat.sub_self,Nat.mul_zero,Nat.zero_add] <;> rfl
        · rw [if_neg hit]
          have missPC : z.pc = 0x362c#64 :=
            pcz.trans (if_neg (fun h => hit (cmp.mp (beq_iff_eq.mp h))))
          obtain ⟨z',st',pcz',zr',zm',ctr'⟩ := bumpStep hc z missPC
          have ctr : z.getReg .x29 = w64 t := (zr _ (by decide)).trans iu.ctr
          have inc : z.getReg .x29 + 1#64 = w64 (t+1) := by rw [ctr]; exact bv_ofNat_add t 1
          have ir : TrialInv p rs ly tree (l.toNat%256) (t+1) z' :=
            ⟨(zr' _ (by decide)).trans ((zr _ (by decide)).trans iu.sp),
             (zr' _ (by decide)).trans ((zr _ (by decide)).trans iu.layer),
             (zr' _ (by decide)).trans ((zr _ (by decide)).trans iu.treeR),
             (zr' _ (by decide)).trans ((zr _ (by decide)).trans iu.target),
             ctr'.trans inc,(zr' _ (by decide)).trans ((zr _ (by decide)).trans iu.zeroL),
             (zr' _ (by decide)).trans ((zr _ (by decide)).trans iu.zeroR),
             RightSpineAt.transport hp iu.rows (fun a _ => (zm' a).trans (zm a))⟩
          have pc' : z'.pc = (if fuel=0 then 0x3638#64 else 0x35bc#64) := by
            rw [pcz',inc]; change t+(fuel+1)=32768 at last
            by_cases h0 : fuel=0
            · have he : t+1=32768 := by omega
              simp [h0,he,w64,srl15_top']
            · simp [h0,w64,srl15_lt' (t+1) (by omega)]
          have tail := ih (t+1) (by omega) (by omega) z' pc' ir
          apply (SimRun.steps_then (st.trans st') tail).conseq (by omega)
          rintro u' out _ ⟨c,⟨pres,mem',done'⟩,_,rfl⟩ _
          refine ⟨(prm.sgComp (zr'.sgWeaken (by decide))).sgComp pres,
            fun a ha => (mem' a ha).trans ((zm' a).trans (mem a ha)),?_⟩
          rw [hcost]; cases out with
          | exhausted =>
            obtain ⟨e,rfl⟩ := done'
            refine ⟨e,?_⟩; simp only [ExecCost.add,Nat.mul_succ]; congr 1 <;> omega
          | found w =>
            obtain ⟨e,low,high,a,b,z0,g,sv,rfl⟩ := done'
            refine ⟨e,by omega,by omega,a,b,z0,g,sv,?_⟩
            simp only [ExecCost.add]; congr 1 <;> omega)
    apply run.conseq (by omega)
    rintro u w c ⟨_,_,c₁,c₂,_,_,post,_,rfl⟩ _
    exact post

private theorem height_spec {image} (hc : LowerCode image) {p : Word} (hp : Stack p)
    (lf : Nat) (hl : 512 ≤ lf) (hh : lf < 992) :
    ∀ rem k, k = patchHeight lf + rem → k ≤ 8 → ∀ s : MachineState, s.pc=0x3650#64 →
      s.getReg .x22=w64 lf → s.getReg .x5=w64 k → s.getReg .x6=w64 (1024-2^k) →
      s.getReg .x7=frameAt p 9 k →
      ∃ u, Steps image s (6*rem+1) (6*rem+1) u ∧ u.pc=0x3668#64 ∧
        u.getReg .x5=w64 (patchHeight lf) ∧ u.getReg .x7=frameAt p 9 (patchHeight lf) ∧
        RegsPreserved [.x5,.x6,.x7] s u ∧ ∀ a, u.getMem a=s.getMem a := by
  have kr : 5 ≤ patchHeight lf ∧ patchHeight lf ≤ 8 := by unfold patchHeight; split_ifs <;> omega
  have leaf : (w64 lf).toNat=lf := bv_ofNat_toNat_of_lt (by omega)
  have test (k : Nat) :
      BitVec.ult (w64 lf) (w64 (1024-2^k)) = true ↔ lf < 1024-2^k := by
    have fits : 1024-2^k < 2^64 := lt_of_le_of_lt (Nat.sub_le 1024 (2^k)) (by decide)
    rw [bv_ult_iff, leaf, bv_ofNat_toNat_of_lt fits]
  intro rem; induction rem with
  | zero =>
    intro k he h8 s pc r22 r5 r6 r7
    obtain ⟨u,st,pu,ur,um⟩ := heightTestStep hc s pc
    have eq : k=patchHeight lf := by omega
    have lt : lf < 1024-2^k := by rw [eq]; unfold patchHeight; split_ifs <;> norm_num <;> omega
    refine ⟨u,st,?_,(ur _ (by simp)).trans (r5.trans (congrArg w64 eq)),
      (ur _ (by simp)).trans (r7.trans (congrArg (frameAt p 9) eq)),ur.sgWeaken (by decide),um⟩
    rw [pu, r22, r6, if_pos ((test k).mpr lt)]
  | succ rem ih =>
    intro k he h8 s pc r22 r5 r6 r7
    have h5 : 5 < k := by omega
    have ge : 1024-2^k ≤ lf := by
      unfold patchHeight at he; interval_cases k <;> split_ifs at he <;> norm_num <;> omega
    obtain ⟨u,st,pu,ur,um⟩ := heightTestStep hc s pc
    obtain ⟨v,st',pv,vr,vm,v5,v6,v7⟩ := heightNextStep hc u (by
      rw [pu, r22, r6, if_neg (fun h => (Nat.not_lt.mpr ge) ((test k).mp h))])
    obtain ⟨z,sz,pz,z5,z7,zr,zm⟩ := ih (k-1) (by omega) (by omega) v pv
      ((vr _ (by decide)).trans ((ur _ (by decide)).trans r22))
      (by rw [v5,ur _ (by simp),r5]; interval_cases k <;> decide)
      (by rw [v6,ur _ (by simp),r6]; interval_cases k <;> decide)
      (by
        have e : frameAt p 9 (k-1) + 64#64 = frameAt p 9 k := by
          simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
            advanceFrame hp (k:=k-1) (by omega) (by omega)
        rw [v7,ur _ (by simp),r7,← e,BitVec.add_assoc] <;> exact BitVec.add_zero _)
    exact ⟨z,Steps.of_eq ((st.trans st').trans sz) (by omega) (by omega),pz,z5,z7,
      (ur.sgWeaken (by decide)).sgComp (vr.sgComp zr),fun a => (zm a).trans ((vm a).trans (um a))⟩

private def authSlot (k : Nat) : Word := ADDR_SG_AUTH + w64 (32*k)
private theorem authN (k : Nat) (hk : k < 10) (off : Nat) (ho : off ≤ 16) :
    (authSlot k + w64 off).toNat = 0x5c600+32*k+off := hts_auth_toNat k off hk ho

private theorem auth0 (k : Nat) (hk : k < 10) : (authSlot k).toNat = 0x5c600+32*k := by
  have h : (authSlot k + 0#64).toNat = 0x5c600+32*k := authN k hk 0 (by decide)
  rwa [BitVec.add_zero] at h

private theorem auth8 (k : Nat) (hk : k < 10) : (authSlot k + 8#64).toNat = 0x5c600+32*k+8 :=
  authN k hk 8 (by decide)

private theorem auth16 (k : Nat) (hk : k < 10) : (authSlot k + 16#64).toNat = 0x5c600+32*k+16 :=
  authN k hk 16 (by decide)

private theorem patch_spec {image} (hc : LowerCode image) {p : Word} (hp : Stack p)
    (k : Nat) (hk : 5 ≤ k) (hh : k ≤ 8) (x : Node) (s : MachineState) (pc : s.pc=0x3668#64)
    (r5 : s.getReg .x5=w64 k) (r7 : s.getReg .x7=frameAt p 9 k)
    (saved : twoAt s (frameAt p 9 k) 0 x) :
    ∃ u, Steps image s 8 8 u ∧ u.pc=0x3688#64 ∧ RegsPreserved [.x5,.x6] s u ∧
      (∀ a, u.getMem a = if a=authSlot k+8#64 then nodeLo1 x else
                         if a=authSlot k then nodeLo0 x else s.getMem a) := by
  have ha := hp.align; have hlo := hp.lo; have hhi := hp.hi
  have h0 := at0 hp hk (by omega)
  have h8 := at8 hp hk (by omega)
  have a0 := auth0 k (by omega)
  have a8 := auth8 k (by omega)
  have slot : (s.getReg .x5 <<< 5) + 0x5c600#64 = authSlot k := by
    rw [r5,BitVec.add_comm]; exact hts_auth_addr k (by omega)
  obtain ⟨v,st,pv,vr,vm,v6⟩ := patchLoStep hc s pc (by
    dsimp only [Result.obligs,Oblig.all,patchLoSym.res,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    simp only [BitVec.add_zero,r7]; change accessValid ((s.getReg .x5 <<< 5) + 0x5c600#64) 8 = true ∧ _
    rw [slot]
    exact ⟨validWordAt a0 (by omega) (by omega), validWordAt h0 (by omega) (by omega)⟩)
  rw [slot] at vm v6
  obtain ⟨u,st',pu,ur,um⟩ := patchHiStep hc v pv (by
    dsimp only [Result.obligs,Oblig.all,patchHiSym.res,Oblig.holds,Addr.eval,E.eval]
    rw [v6,vr .x7 (by decide),r7]
    exact ⟨validWordAt a8 (by omega) (by omega), validWordAt h8 (by omega) (by omega)⟩)
  have ne := addr_ne h8 a0 (by omega)
  refine ⟨u,st.trans st',pu,vr.sgComp (ur.sgWeaken (by decide)),?_⟩
  have rd0 : s.getMem (frameAt p 9 k) = nodeLo0 x := by
    simpa only [BitVec.add_zero] using saved.1
  have rd8 : v.getMem (v.getReg .x7 + 8#64) = nodeLo1 x := by
    rw [vr .x7 (by decide), r7, vm, if_neg ne]
    exact saved.2
  intro a
  rw [um, v6, rd8, vm a, r7, rd0]

private theorem getD_set_in (xs : List Node) (x : Node) (i j : Nat) (hi : i < xs.length) :
    (xs.set i x).getD j 0 = if j=i then x else xs.getD j 0 := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => cases j <;> rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j =>
        change (xs.set i x).getD j 0 = if j.succ=i.succ then x else xs.getD j 0
        simpa only [Nat.succ.injEq] using ih i j (by simpa using hi)

private theorem patch_array {s u : MachineState} {k : Nat} {x : Node} {xs : List Node}
    (ha : NodeArrayAt s ADDR_SG_AUTH 9 xs) (hk : k < 9) (hx : InMerkle x)
    (hold : InMerkle (xs.getD k 0))
    (hm : ∀ a, u.getMem a = if a=authSlot k+8#64 then nodeLo1 x else
                           if a=authSlot k then nodeLo0 x else s.getMem a) :
    NodeArrayAt u ADDR_SG_AUTH 9 (xs.set k x) := by
  refine ⟨by simpa using ha.1,?_⟩
  intro j hj
  have old : NodeAt s (authSlot j) (xs.getD j 0) := ha.2 j hj
  have oldLen : xs.length = 9 := ha.1
  have read := getD_set_in xs x k j (by omega)
  rw [read]; change NodeAt u (authSlot j) _
  have k0 := auth0 k (by omega)
  have k8 := auth8 k (by omega)
  by_cases eq : j=k
  · subst j; rw [if_pos rfl]
    have k16 := auth16 k (by omega)
    have lo_hi := addr_ne k0 k8 (by omega)
    have top_hi := addr_ne k16 k8 (by omega)
    have top_lo := addr_ne k16 k0 (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hm, if_neg lo_hi, if_pos rfl]
    · rw [hm, if_pos rfl]
    · rw [hm, if_neg top_hi, if_neg top_lo, old.2.2, merkle_hiBit_zero hold, merkle_hiBit_zero hx]
  · rw [if_neg eq]
    have unchanged {a : Word} (off : Nat) (ho : off ≤ 16)
        (ha : a.toNat = 0x5c600+32*j+off) : u.getMem a = s.getMem a := by
      have ne8 := addr_ne ha k8 (by rcases lt_or_gt_of_ne eq with h | h <;> omega)
      have ne0 := addr_ne ha k0 (by rcases lt_or_gt_of_ne eq with h | h <;> omega)
      rw [hm, if_neg ne8, if_neg ne0]
    exact ⟨(unchanged 0 (by decide) (auth0 j (by omega))).trans old.1,
      (unchanged 8 (by decide) (auth8 j (by omega))).trans old.2.1,
      (unchanged 16 le_rfl (auth16 j (by omega))).trans old.2.2⟩

def patchWrites (lf : Nat) : List (Nat × Nat) :=
  if lf < 512 then [] else
    let lo := 0x5c600+32*patchHeight lf
    [(lo,lo+16)]

def successWrites {ly : Nat} (p : Word) (lf : Nat) (w : PadSpine ly) : List (Nat × Nat) :=
  let pairStore := [(p.toNat+128,p.toNat+136)]
  if w.tweak=0 then pairStore else (scratch p ++ patchWrites lf) ++ pairStore

private theorem outside_append {s t u : MachineState} {r q : List (Nat × Nat)}
    (m : MemEqOutside r s t) (n : MemEqOutside q t u) : MemEqOutside (r++q) s u :=
  fun a ha => (n a (fun z hz => ha z (List.mem_append_right _ hz))).trans
    (m a (fun z hz => ha z (List.mem_append_left _ hz)))

private theorem commit_spec {image ly} (hc : LowerCode image) (p : Word) (hp : Stack p) (lf : Nat)
    (hlf : lf < 992) (w : PadSpine ly) (hw : 0 < w.tweak) (s : MachineState)
    (hpc : s.pc=0x3640#64) (hsp : s.getReg .x2=p) (h18 : s.getReg .x18=512#64)
    (h22 : s.getReg .x22=w64 lf) (xs : List Node) (ha : NodeArrayAt s ADDR_SG_AUTH 9 xs)
    (old : ∀ k, 5 ≤ k → k ≤ 8 → InMerkle (xs.getD k 0))
    (good : ∀ k, InMerkle (atHeight w k))
    (save : ∀ k, 5 ≤ k → k ≤ 8 → twoAt s (frameAt p 9 k) 0 (atHeight w k)) :
    let cost := if lf<512 then 1 else 13+6*(8-patchHeight lf)
    ∃ u, Steps image s cost cost u ∧ u.pc=0x3688#64 ∧
      RegsPreserved [.x5,.x6,.x7] s u ∧ MemEqOutside (patchWrites lf) s u ∧
      NodeArrayAt u ADDR_SG_AUTH 9 (selectedAuth lf xs w) := by
  obtain ⟨v,sv,pv,vr,vm⟩ := hitStep hc s hpc
  rw [h22,h18] at pv
  have lfNat : (w64 lf).toNat=lf := bv_ofNat_toNat_of_lt (by omega)
  have test : BitVec.ult (w64 lf) 512#64 = true ↔ lf < 512 := by
    rw [bv_ult_iff, lfNat] <;> rfl
  by_cases left : lf < 512
  · simp only [if_pos left]; refine ⟨v,sv,pv.trans (if_pos (test.mpr left)),vr.sgWeaken (by decide),
      fun a _ => vm a,?_⟩
    rw [selectedAuth,if_pos (Or.inr left)]
    exact ha.of_memEqOutside (ranges:=[]) (fun a _ => vm a) (by decide) (by simp)
  · simp only [if_neg left]
    have kr : 5 ≤ patchHeight lf ∧ patchHeight lf ≤ 8 := by unfold patchHeight; split_ifs <;> omega
    have hlo := hp.lo; have hhi := hp.hi
    obtain ⟨z,sz,pz,zr,zm,z5,z6,z7⟩ := heightInitStep hc v (pv.trans (if_neg (fun h => left (test.mp h))))
    have f8 : p+0xffffffffffffffc0#64=frameAt p 9 8 := by
      rw [bv_add_neg_const p _ 64 (by omega) (by omega) (by decide)] <;> rfl
    obtain ⟨b,sb,pb,b5,b7,br,bm⟩ := height_spec hc hp lf (by omega) hlf (8-patchHeight lf) 8
      (by omega) (by decide) z pz ((zr _ (by decide)).trans ((vr _ (by decide)).trans h22)) z5 z6
      (by rw [z7,vr _ (by decide),hsp,f8])
    have mbs : ∀ a, b.getMem a=s.getMem a := fun a => (bm a).trans ((zm a).trans (vm a))
    have saved := save (patchHeight lf) kr.1 kr.2
    obtain ⟨u,su,pu,ur,um⟩ := patch_spec hc hp (patchHeight lf) kr.1 kr.2 _ b pb b5 b7
      ⟨(mbs _).trans saved.1,(mbs _).trans saved.2⟩
    have m (a : Word) : u.getMem a =
        if a = authSlot (patchHeight lf) + 8#64 then nodeLo1 (atHeight w (patchHeight lf))
        else if a = authSlot (patchHeight lf) then nodeLo0 (atHeight w (patchHeight lf))
        else s.getMem a := by rw [um,mbs a]
    refine ⟨u,Steps.of_eq (((sv.trans sz).trans sb).trans su) (by omega) (by omega),pu,
      (vr.sgWeaken (by decide)).sgComp (zr.sgComp (br.sgComp (ur.sgWeaken (by decide)))),?_,?_⟩
    · intro a h
      have outside := h (0x5c600+32*patchHeight lf,0x5c600+32*patchHeight lf+16)
        (by simp [patchWrites,left])
      change a.toNat < 0x5c600+32*patchHeight lf ∨ 0x5c600+32*patchHeight lf+16 ≤ a.toNat at outside
      have ne8 : a ≠ authSlot (patchHeight lf) + 8#64 := by
        intro e
        rw [e, auth8 (patchHeight lf) (by omega)] at outside
        omega
      have ne0 : a ≠ authSlot (patchHeight lf) := by
        intro e
        rw [e, auth0 (patchHeight lf) (by omega)] at outside
        omega
      rw [m, if_neg ne8, if_neg ne0]
    · rw [selectedAuth,if_neg (by omega : ¬ (w.tweak=0 ∨ lf<512))]
      exact patch_array ha (by omega) (good _) (old _ kr.1 kr.2) m

def lowerCycles {ly : Nat} (lf : Nat) : PadResult (PadSpine ly) → Nat
  | .exhausted => 10 + 754*(PAD_TRIALS-1)
  | .found w => if !padEnabled ly then 4 else if w.tweak=0 then 7 else
      (if lf<512 then 8 else 20+6*(8-patchHeight lf)) + 754*w.tweak

def lowerPaid {ly : Nat} : PadResult (PadSpine ly) → Nat
  | .exhausted => PAD_TRIALS-1 | .found w => w.tweak

def lowerBudget (ly : Nat) := if padEnabled ly then 754*(PAD_TRIALS-1)+40 else 4

private theorem lowerCycles_zero {ly : Nat} (lf : Nat) (w : PadSpine ly) (hz : w.tweak = 0) :
    lowerCycles lf (.found w) = (if padEnabled ly then 7 else 4) := by
  cases h : padEnabled ly <;> simp [lowerCycles, h, hz]

/-- Combine eight entry instructions, the paid loop and the successful return.
The calculation only needs the winning index; it never inspects the search. -/
private theorem found_cost {ly : Nat} (lf : Nat) (w : PadSpine ly) (en : padEnabled ly = true)
    (pos : 1 ≤ w.tweak) (limit : w.tweak < 1 + (PAD_TRIALS-1)) :
    let j := w.tweak - 1
    let paid : ExecCost := ⟨226*j+223, 754*j+751, 4*j+4, 4*j+4⟩
    let tail := (if lf < 512 then 1 else 13+6*(8-patchHeight lf)) + 2
    let total := ((⟨8,8,0,0⟩ : ExecCost).add paid).add ⟨tail,tail,0,0⟩
    total.steps ≤ total.cycles ∧ total.cycles = lowerCycles lf (.found w) ∧
    total.cycles ≤ lowerBudget ly ∧ total.blocks = 4*lowerPaid (.found w) ∧
    total.calls = 4*lowerPaid (.found w) := by
  have nz : w.tweak ≠ 0 := by omega
  have hk : 5 ≤ patchHeight lf := by unfold patchHeight; split_ifs <;> omega
  by_cases left : lf < 512 <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ExecCost.add, lowerCycles, lowerPaid, lowerBudget, en, Bool.not_true,
      Bool.false_eq_true, if_neg nz, left, ↓reduceIte] <;> omega

def LowerPost (p : Word) (ly lf : Nat) (right : Node) (xs : List Node)
    (s u : MachineState) (res : PadResult (PadSpine ly)) (c : ExecCost) : Prop :=
  RegsPreserved callerClob s u ∧ MemEqOutside (lowerRange p) s u ∧
  (match res with
   | .exhausted => u.pc=0x30c8#64 ∧ u.getReg .x10=0xfffffffffffffffe#64 ∧
       MemEqOutside (scratch p) s u
   | .found w =>
     let y := selectedRight right w
     u.pc=0x2f54#64 ∧ u.getReg .x10=nodeLo0 y ∧ u.getReg .x11=nodeLo1 y ∧
       u.getReg .x12=w64 (nodeHiBit y) ∧ u.getMem (p+128#64)=nodeLo0 y ∧
       NodeArrayAt u ADDR_SG_AUTH (htHeight ly-1) (selectedAuth lf xs w) ∧
       MemEqOutside (successWrites p lf w) s u) ∧
  c.steps ≤ c.cycles ∧ c.cycles=lowerCycles lf res ∧ c.cycles ≤ lowerBudget ly ∧
  c.blocks=4*lowerPaid res ∧ c.calls=4*lowerPaid res

private theorem scratch_sub (p : Word) (r : Nat × Nat) (hr : r ∈ scratch p) :
    ∃ z ∈ lowerRange p, z.1 ≤ r.1 ∧ r.2 ≤ z.2 := ⟨r,List.mem_append_left _ hr,le_rfl,le_rfl⟩

private theorem return_spec {image} (hc : LowerCode image) (p : Word) (hp : Stack p) (s : MachineState)
    (pc : s.pc=0x3688#64) (sp : s.getReg .x2=p) :
    ∃ u, Steps image s 2 2 u ∧ u.pc=0x2f54#64 ∧ RegsPreserved [] s u ∧
      MemEqOutside [(p.toNat+128,p.toNat+136)] s u ∧ u.getMem (p+128#64)=s.getReg .x10 := by
  have hi := hp.hi; have al := hp.align
  have n : (p+128#64).toNat=p.toNat+128 := by simp only [BitVec.toNat_add]; change (_+128)%2^64=_; omega
  obtain ⟨u,st,pc',pr,hm⟩ := rejoinStep hc s pc (by
    dsimp only [Result.obligs,Oblig.all,rejoinSym.res,Oblig.holds,Addr.eval,E.eval]
    rw [sp]; exact bgsAccessValid8 (by change _ ≤ 0x1000000; omega) (by omega))
  refine ⟨u,st,pc',pr,?_,by rw [hm,sp,if_pos rfl]⟩
  intro a ha; have := ha _ (List.mem_cons_self ..)
  rw [hm,sp,if_neg (by intro e; subst a; omega)]

private theorem auth_fits {h : Nat} (hh : h ≤ 9) :
    ADDR_SG_AUTH.toNat + 32*h ≤ MEMORY_BYTES := by
  change 0x5c600 + 32*h ≤ 0x1000000
  omega

private theorem auth_after_store {p : Word} {s u : MachineState} (hp : Stack p) {h : Nat}
    (hh : h ≤ 9) {xs : List Node} (a : NodeArrayAt s ADDR_SG_AUTH h xs)
    (m : MemEqOutside [(p.toNat+128,p.toNat+136)] s u) :
    NodeArrayAt u ADDR_SG_AUTH h xs := by
  have := hp.lo
  exact a.of_memEqOutside m (auth_fits hh) (fun r hr => by
    obtain rfl := List.mem_singleton.mp hr
    right; change 0x5c600 + 32*h ≤ p.toNat + 128; omega)

/-- The displaced jump is charged by the caller; this starts at 359c, and
includes the replayed SD and rejoin on success or the -2 branch on exhaustion. -/
theorem lower_search_spec {image} (eqs : PadEquations) (hc : LowerCode image)
    (hl : HtLeafCode image SG_PC_hout_nodem) (ly tree lf : Nat) (l r : Node) (rs : RightRows)
    (p : Word) (hp : Stack p) (hly : ly < 3) (hlf : lf < htN ly) (s : MachineState)
    (pc : s.pc=0x359c#64) (sp : s.getReg .x2=p) (lyreg : s.getReg .x20=w64 ly)
    (tr : s.getReg .x21=w64 tree) (lfreg : s.getReg .x22=w64 lf)
    (half : s.getReg .x18=w64 (2^(htHeight ly-1)))
    (lo : s.getReg .x10=nodeLo0 r) (hi : s.getReg .x11=nodeLo1 r) (top : s.getReg .x12=w64 (nodeHiBit r))
    (left : s.getMem (p+104#64)=nodeLo0 l) (xs : List Node)
    (auth : NodeArrayAt s ADDR_SG_AUTH (htHeight ly-1) xs)
    (positive : ∀ k, 0<k → k<xs.length → InMerkle (xs.getD k 0))
    (cap : ly < 2 → RightSpineAt p s rs ∧ ∀ k, 5 ≤ k → k ≤ 8 → InMerkle (rs k).1 ∧ InMerkle (rs k).2) :
    SimRun image s (selectM ly tree l r rs) (lowerBudget ly) (LowerPost p ly lf r xs s) := by
  have hlo := hp.lo; have hhi := hp.hi; have al := hp.align
  have enabled : (padEnabled ly = true) ↔ ly < 2 := by interval_cases ly <;> decide
  have h9 : htHeight ly-1 ≤ 9 := by interval_cases ly <;> decide
  have rsub : ∀ z ∈ [(p.toNat+128,p.toNat+136)], ∃ z' ∈ lowerRange p, z'.1 ≤ z.1 ∧ z.2 ≤ z'.2 := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨(p.toNat+128,p.toNat+136), by simp [lowerRange], le_rfl, le_rfl⟩
  obtain ⟨u,su,pu,ur,um,_⟩ := dispatchStep hc s pc
  have urs : RegsPreserved callerClob s u := ur.sgWeaken (by decide)
  have u2 := (ur .x2 (by decide)).trans sp
  have u10 := (ur .x10 (by decide)).trans lo
  have u11 := (ur .x11 (by decide)).trans hi
  have u12 := (ur .x12 (by decide)).trans top
  have ordinary {v : MachineState} {n : Nat} (st : Steps image s n n v) (pcr : v.pc=0x3688#64)
      (pr : RegsPreserved callerClob s v) (m : ∀ a, v.getMem a=s.getMem a)
      (v10 : v.getReg .x10=nodeLo0 r) (v11 : v.getReg .x11=nodeLo1 r) (v12 : v.getReg .x12=w64 (nodeHiBit r))
      (cost : n+2 = if padEnabled ly then 7 else 4) :
      SimRun image s (pure (.found (⟨0,(inputs ly l r rs).basePath⟩ : PadSpine ly)))
        (lowerBudget ly) (LowerPost p ly lf r xs s) := by
    have v2 := (pr .x2 (by decide)).trans sp
    obtain ⟨z,sz,pz,zr,zm,z0⟩ := return_spec hc p hp v pcr v2
    have budget : n+2 ≤ lowerBudget ly := by
      rw [cost]; unfold lowerBudget
      cases padEnabled ly with
      | false => exact le_rfl
      | true => change 7 ≤ 754*(PAD_TRIALS-1)+40; omega
    apply (SimRun.of_steps_val _ (st.trans sz)).conseq budget
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    have authv := auth.of_memEqOutside (ranges:=[]) (fun a _ => m a) (auth_fits h9) (by simp)
    refine ⟨pr.sgComp (zr.sgWeaken (by decide)),fun a ha => ((zm.sgWeaken rsub) a ha).trans (m a),
      ⟨pz,(zr _ (by decide)).trans v10,(zr _ (by decide)).trans v11,(zr _ (by decide)).trans v12,
       z0.trans v10,?_,fun a ha => (zm a ha).trans (m a)⟩,le_rfl,?_,budget,rfl,rfl⟩
    · rw [selectedAuth, if_pos (Or.inl rfl)]
      exact auth_after_store hp h9 authv zm
    · exact cost.trans (lowerCycles_zero lf (⟨0,(inputs ly l r rs).basePath⟩ : PadSpine ly) rfl).symm
  by_cases on : ly < 2
  · have en := enabled.mpr on
    have layers : ly = 0 ∨ ly = 1 := by omega
    have hH : htHeight ly-1=9 := by rcases layers with rfl | rfl <;> decide
    have lf992 : lf < 992 := by rcases layers with rfl | rfl <;> exact hlf
    have pcu : u.pc=0x35a4#64 := by
      rw [pu, lyreg]
      apply if_neg
      rw [bv_not_ult_iff, bv_ofNat_toNat_of_lt (by omega : ly < 2^64)]
      change ¬ 2 ≤ ly
      omega
    have n104 : (p+104#64).toNat = p.toNat+104 := by
      simp only [BitVec.toNat_add]; change (_+104)%2^64=_; omega
    obtain ⟨v,sv,pv,vr,vm,want⟩ := zeroTestStep hc u pcu (by
      dsimp only [Result.obligs,Oblig.all,zeroTestSym.res,Oblig.holds,Addr.eval,E.eval]
      rw [u2]
      exact ⟨al, accessValid_of_nat (p+104#64) 1 (by rw [n104]; change _ ≤ 0x1000000; omega)
        (Nat.mod_one _)⟩)
    rw [u2,um,left,byte0_zext,nodeLo0_mod256] at want
    have test : (u.getReg .x10 &&& 255#64 =
        (extractByte (u.getMem (u.getReg .x2+104#64)) 0).zeroExtend 64) ↔ r.toNat%256=l.toNat%256 := by
      rw [u10,and255,nodeLo0_mod256,u2,um,left,byte0_zext,nodeLo0_mod256]
      exact ofNat64_eq_iff (by omega) (by omega)
    have pres := urs.sgComp (vr.sgWeaken (by decide) : RegsPreserved callerClob u v)
    rw [selectM,if_pos en,eqs.entry _ _ _ _ _ on]
    by_cases zero : r.toNat%256=l.toNat%256
    · rw [if_pos zero]
      exact ordinary (su.trans sv) (pv.trans (if_pos (beq_iff_eq.mpr (test.mpr zero)))) pres
        (fun a => (vm a).trans (um a)) ((vr _ (by decide)).trans u10) ((vr _ (by decide)).trans u11)
        ((vr _ (by decide)).trans u12) (by simp [en])
    · rw [if_neg zero]
      have missPC : v.pc = 0x35b0#64 :=
        pv.trans (if_neg (fun h => zero (test.mp (beq_iff_eq.mp h))))
      obtain ⟨b,sb,pb,br,bm,b29,b14,b17⟩ := initStep hc v missPC
      have mb : ∀ a, b.getMem a=s.getMem a := fun a => (bm a).trans ((vm a).trans (um a))
      have pre := pres.sgComp (br.sgWeaken (by decide) : RegsPreserved callerClob v b)
      have inv : TrialInv p rs ly tree (l.toNat%256) 1 b :=
        ⟨(pre _ (by decide)).trans sp,(pre _ (by decide)).trans lyreg,(pre _ (by decide)).trans tr,
         (br _ (by decide)).trans want,b29,b14,b17,
         RightSpineAt.transport hp (cap on).1 (fun a _ => mb a)⟩
      have trials : 1 < PAD_TRIALS := by change 1 < 32768; omega
      have start : 1 + (PAD_TRIALS-1) = PAD_TRIALS := by omega
      have entryPC : b.pc = (if PAD_TRIALS-1 = 0 then 0x3638#64 else 0x35bc#64) := by
        rw [if_neg (by omega : PAD_TRIALS-1 ≠ 0)]
        exact pb
      have run := loop_spec eqs hc hl hp on l r (cap on).2 (PAD_TRIALS-1) 1
        (by decide) start b entryPC inv
      have withPre := SimRun.steps_then ((su.trans sv).trans sb) run
      let tailMax := 33
      have finish := SimRun.then_exists_steps (k:=tailMax) (Q:=LowerPost p ly lf r xs s) withPre (by
        rintro z out _ ⟨c,⟨pr,m,post⟩,_,rfl⟩ _
        have pz := pre.sgComp pr
        have mz : MemEqOutside (scratch p) s z := fun a ha => (m a ha).trans (mb a)
        cases out with
        | exhausted =>
          obtain ⟨pcz,rfl⟩ := post
          obtain ⟨q,sq,pq,qr,qm,flag⟩ := abortStep hc z pcz
          have mqs : MemEqOutside (scratch p) s q := fun a ha => (qm a).trans (mz a ha)
          refine ⟨q,2,2,by decide,sq,pz.sgComp (qr.sgWeaken (by decide)),mqs.sgWeaken (scratch_sub p),
            ⟨pq,flag,mqs⟩,?_,?_,?_,?_,?_⟩
          · change 8+226*(PAD_TRIALS-1)+2 ≤ 8+754*(PAD_TRIALS-1)+2
            omega
          · change 8+754*(PAD_TRIALS-1)+2 = 10+754*(PAD_TRIALS-1)
            omega
          · change 8+754*(PAD_TRIALS-1)+2 ≤ lowerBudget ly
            rw [lowerBudget, if_pos en]; omega
          · simp only [ExecCost.add, lowerPaid, Nat.zero_add, Nat.add_zero]
          · simp only [ExecCost.add, lowerPaid, Nat.zero_add, Nat.add_zero]
        | found w =>
          obtain ⟨pcz,one,limit,z0,z1,z2,good,save,rfl⟩ := post
          have authz : NodeArrayAt z ADDR_SG_AUTH 9 xs := by
            rw [← hH]; apply auth.of_memEqOutside mz (auth_fits h9)
            intro R hR; simp only [scratch,List.mem_cons,List.not_mem_nil,or_false] at hR
            rcases hR with rfl|rfl|rfl|rfl|rfl <;> simp only [ADDR_SG_AUTH,BitVec.toNat_ofNat] <;> omega
          obtain ⟨v',sh,pv',pr',mh,va⟩ := commit_spec hc p hp lf lf992 w one z pcz
            ((pz _ (by decide)).trans sp) (by rw [pz _ (by decide),half,hH] <;> rfl)
            ((pz _ (by decide)).trans lfreg) xs authz
            (fun k lo hi => positive k (by omega) (by rw [authz.1]; omega)) good save
          have pvpr := pz.sgComp (pr'.sgWeaken (by decide) : RegsPreserved callerClob z v')
          obtain ⟨q,sq,pq,qr,qm,q0⟩ := return_spec hc p hp v' pv' ((pvpr _ (by decide)).trans sp)
          have kr : 5 ≤ patchHeight lf ∧ patchHeight lf ≤ 8 := by unfold patchHeight; split_ifs <;> omega
          have widen : ∀ R ∈ patchWrites lf, ∃ z ∈ lowerRange p, z.1 ≤ R.1 ∧ R.2 ≤ z.2 := by
            intro R hr; unfold patchWrites at hr
            split at hr
            · cases hr
            · simp only [List.mem_singleton] at hr; subst R
              exact ⟨(0x5c6a0,0x5c710),by simp [lowerRange],by dsimp only; omega,by dsimp only; omega⟩
          have km : MemEqOutside (lowerRange p) s q :=
            (mz.sgWeaken (scratch_sub p)).trans ((mh.sgWeaken widen).trans (qm.sgWeaken rsub))
          have poss : w.tweak ≠ 0 := by omega
          have outEq : selectedRight r w = atHeight w 9 := if_neg poss
          have hiBit := merkle_hiBit_zero (good 9)
          have tailBound : (if lf < 512 then 1 else 13+6*(8-patchHeight lf)) + 2 ≤ tailMax := by
            dsimp only [tailMax]; split <;> omega
          refine ⟨q,_,_,tailBound,sh.trans sq,pvpr.sgComp (qr.sgWeaken (by decide)),km,
            ?_,found_cost lf w en one limit⟩
          simp only [outEq, hH]
          exact ⟨pq,(qr _ (by decide)).trans ((pr' _ (by decide)).trans z0),
            (qr _ (by decide)).trans ((pr' _ (by decide)).trans z1),
            by rw [qr _ (by decide),pr' _ (by decide),z2,hiBit] <;> rfl,
            q0.trans ((pr' _ (by decide)).trans z0),auth_after_store hp (by decide) va qm,
            by rw [successWrites,if_neg poss]; exact outside_append (outside_append mz mh) qm⟩)
      refine finish.conseq ?_ (fun _ _ _ h _ => h)
      change 8 + 226*(PAD_TRIALS-1) + 33 ≤ lowerBudget ly
      rw [lowerBudget, if_pos en]; change 8 + 226*(32768-1) + 33 ≤ 754*(32768-1) + 40
      omega
  · have hl2 : ly=2 := by omega
    subst ly
    rw [selectM,if_neg (by decide : ¬ padEnabled 2 = true)]
    exact ordinary su (by rw [pu,lyreg]; decide) urs um u10 u11 u12 (by decide)

end ShrincsGolfCandidate.M167_2832.Machine.SVLowerSearch
