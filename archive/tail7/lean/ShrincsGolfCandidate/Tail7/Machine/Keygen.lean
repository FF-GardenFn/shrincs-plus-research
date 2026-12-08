import ShrincsGolfCandidate.Tail7.Machine.KeygenLayout
import ShrincsGolfCandidate.Tail7.Machine.SearchStmt
import ShrincsGolfCandidate.Tail7.Machine.Submission

/-!
# Tail7 key generation K1 refines `keygenIdeal7` (package M-keygen)

The image `keygenImage7` (`Images.lean`) runs from the challenge's initial state (registers zero, `sp = 2^24`,
`sk` at `0..31`):

1. the glue's prelude (words `0..8`: `s1 = 3`, `s3 = 9`, `s4 = -1`, `s10 = 22`, `s11 = 42`, `416` at `0x2dd0`),
   `jal ra, ht_build_tree` (word `9`): `htBuildL3CacheGen_spec` at `htBuildTreeLayout_keygen7` simulates
   `buildL3CacheM (skSeedOf sk)` and leaves `L3CacheAt t tr`;
2. `jal ra, match_search` (word `10`): `MatchSearchSpec` (package M-search, a hypothesis here) simulates
   `matchSearch tr`;
3. `kgTail7`: on `none` (`a0 = 1`) the exit test branches to `kg_halt` and halts with exit `1`; on `some tr'`
   (`a0 = 0`) the root frame `wireH 3 0 0 8 tr'.leftChild tr'.rightChild` is built in HBUF from the cache slots
   `(8,0)`, `(8,1)` (hiMask `0`: a Merkle-type node is below `2^128`), hashed with the answer at `32`, and the
   image halts with exit `0`; the public key is bytes `32..47` = `pkRootOf root`.

Exports (each with the hypothesis `hms : MatchSearchSpec`): `keygen7_execSim`, `keygen7_output : OutputAt .keygen`,
`keygen7_compressions : CompAt .keygen`, `keygen7_calls : CallsAt .keygen`, `keygen7_termination : TermAt .keygen`.
Model: the parent's `BuildTree.lean`, section 6.
-/

namespace ShrincsGolfCandidate.Tail7.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache
open ShrincsGolfCandidate.Bgs4.Machine.AutoLayout
open ShrincsGolfCandidate.Tail7
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (calls)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### 1. The ideal program, split after the search -/

/-- What `keygenIdeal7` does after the search. -/
def kgTail7 : Option MerkleTree → OracleComp HashSpec (Option PublicKey)
  | none => pure none
  | some t => hQuery (wireH 3 0 0 8 t.leftChild t.rightChild) >>= fun root => pure (some (pkRootOf root))

theorem keygenIdeal7_eq (sk : SecretKey) :
    keygenIdeal7 sk = buildL3CacheM (skSeedOf sk) >>= fun t0 => matchSearch t0 >>= kgTail7 := by
  unfold keygenIdeal7
  congr 1

/-! ### 2. Node and buffer facts -/

theorem nodeHiBit_merkleNodeOf7 (a : BitVec 256) : nodeHiBit (merkleNodeOf a) = 0 := by
  have hlt : (merkleNodeOf a).toNat < 2 ^ 128 := by
    rw [merkleNodeOf_def, BitVec.toNat_ofNat]
    have h1 := (a.extractLsb' 0 120).isLt
    have h2 : (a.extractLsb' 128 64).toNat % 132 < 132 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hb : (merkleNodeOf a).getLsbD 128 = false := by
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow hlt
  simp only [nodeHiBit, nodeHi, hb, Bool.false_eq_true, ↓reduceIte]

theorem nodeHiBit_leftChild7 (t : MerkleTree) : nodeHiBit t.leftChild = 0 := by
  cases t with
  | leaf _ => exact (by decide : nodeHiBit (0 : Node) = 0)
  | node _ l _ => exact nodeHiBit_merkleNodeOf7 l.root

theorem nodeHiBit_rightChild7 (t : MerkleTree) : nodeHiBit t.rightChild = 0 := by
  cases t with
  | leaf _ => exact (by decide : nodeHiBit (0 : Node) = 0)
  | node _ _ r => exact nodeHiBit_merkleNodeOf7 r.root

theorem hiMaskOf_children7 (t : MerkleTree) : hiMaskOf [t.leftChild, t.rightChild] = 0 := by
  apply hiMaskOf_eq_zero
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact nodeHiBit_leftChild7 t
  · exact nodeHiBit_rightChild7 t

/-- The public key read back from bytes `32..47` (the parent's `readBuffer_pk_eq_pkRoot`). -/
theorem readBuffer_pk_eq_pkRoot7 (s : MachineState) (root : BitVec 256)
    (h0 : s.getMem 32#64 = root.extractLsb' 0 64) (h1 : s.getMem 40#64 = root.extractLsb' 64 64) :
    readBuffer s LAYOUT_PK 16 = pkRootOf root := by
  have hrb := readBuffer_eq_packWords s 32#64 2 (by decide) (by decide)
  rw [show (32#64 : Word).toNat = LAYOUT_PK from rfl] at hrb
  rw [hrb]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_cast]
  by_cases h64 : i < 64
  · have hu := Wire.unpackWord_packWords 2 (fun j => s.getMem (32#64 + BitVec.ofNat 64 (8 * j))) (j := 0) (by decide)
    have hb := congrArg (fun w : Word => w.getLsbD i) hu
    simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', Nat.mul_zero, Nat.zero_add,
      h64, decide_true, Bool.true_and, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h0] at hb
    rw [hb]; simp [pkRootOf, h64, hi]
  · have hu := Wire.unpackWord_packWords 2 (fun j => s.getMem (32#64 + BitVec.ofNat 64 (8 * j))) (j := 1) (by decide)
    have hb := congrArg (fun w : Word => w.getLsbD (i - 64)) hu
    simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb',
      show i - 64 < 64 by omega, decide_true, Bool.true_and,
      show 64 * 1 + (i - 64) = i by omega, show (32#64 + BitVec.ofNat 64 (8 * 1) : Word) = 40#64 by decide, h1] at hb
    rw [hb]; simp [pkRootOf, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega, hi]

/-! ### 3. The initial state -/

theorem pc_writeBytesAsWords7 (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      exact (ih _ (show ((b :: bs').drop 8).length < (b :: bs').length by simp) _ _).trans rfl

theorem getReg_writeBytesAsWords7 (s : MachineState) (base : Word) (bs : List (BitVec 8)) (r : Reg) :
    (s.writeBytesAsWords base bs).getReg r = s.getReg r := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      exact (ih _ (show ((b :: bs').drop 8).length < (b :: bs').length by simp) _ _).trans rfl

theorem initialState_keygen7_eq (sk : SecretKey) :
    initialState submission7 .keygen sk =
      ((Riscv.initialMachine.writeBytesAsWords 0x1000000#64 []).writeBytesAsWords 0#64 (bytes sk)).setReg
        .x2 0x1000000#64 := by
  unfold initialState inputBuffers
  simp only [submission7, bgs4Layout, LAYOUT_SK, List.foldl_cons, List.foldl_nil, dataBase_keygen7]
  rfl

theorem initialState_keygen7_props (sk : SecretKey) :
    (initialState submission7 .keygen sk).pc = 0x1000#64 ∧
    (initialState submission7 .keygen sk).getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES ∧
    (initialState submission7 .keygen sk).getReg .x18 = 0#64 ∧
    (initialState submission7 .keygen sk).getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 ∧
    (initialState submission7 .keygen sk).getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
  have hA : Riscv.initialMachine.writeBytesAsWords 0x1000000#64 [] = Riscv.initialMachine := by
    unfold MachineState.writeBytesAsWords; rfl
  rw [initialState_keygen7_eq, hA]
  have hbytes : ∀ i < 32,
      ((Riscv.initialMachine.writeBytesAsWords 0#64 (bytes sk)).setReg .x2 0x1000000#64).getByte
        (0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 := by
    intro i hi
    unfold MachineState.getByte
    rw [MachineState.getMem_setReg]
    exact getByte_writeBytesAsWords_bytes Riscv.initialMachine 0#64 sk (by decide) (by decide) i hi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [MachineState.pc_setReg, pc_writeBytesAsWords7]; rfl
  · rw [MachineState.getReg_setReg_eq (by decide)]; rfl
  · rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), getReg_writeBytesAsWords7]; rfl
  · have h1 := getMem_of_getByte _ 0#64 sk (by decide) (by decide) hbytes 2 (by omega)
    rw [show (0#64 + BitVec.ofNat 64 (8 * 2) : Word) = 16#64 by decide] at h1
    rw [h1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [skSeedOf, hi, show i < 128 by omega]
  · have h1 := getMem_of_getByte _ 0#64 sk (by decide) (by decide) hbytes 3 (by omega)
    rw [show (0#64 + BitVec.ofNat 64 (8 * 3) : Word) = 24#64 by decide] at h1
    rw [h1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [skSeedOf, hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]

/-! ### 4. The halt condition and the glue's tail after the search -/

/-- A state at the final `ecall` (word `36`) with `t0 = 1`; the exit code `a0` decides the output. -/
def KgHalt (t : MachineState) (a : Option PublicKey) : Prop :=
  fetch keygenImage7 t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
    (if t.getReg .x10 = 0 then some (readOutput sizes7 bgs4Layout .keygen t) else none) = a

/-- The search reached its cap (`a0 = 1`): the exit test branches to `kg_halt`, `t0 = 1`, halt with exit `1`. -/
theorem kgTailNone_spec (u : MachineState) (hpc : u.pc = 0x102c#64) (h10 : u.getReg .x10 = 1#64) :
    SimRun keygenImage7 u (kgTail7 none) 25 (fun v a c => KgHalt v a ∧ c.steps ≤ 25 ∧ c.cycles ≤ 154) := by
  have hstBr : Steps keygenImage7 u 1 1 (kg7SymBr.res.toState u) :=
    Steps.of_eq (symRun_sound kg7SymBr codeAt_kg7BlkBr u hpc trivial) rfl rfl
  have hpc1 : (kg7SymBr.res.toState u).pc = 0x108c#64 := by
    simp [kg7SymBr.res, E.eval, CmpOp.eval, h10]
  have h1_10 : (kg7SymBr.res.toState u).getReg .x10 = 1#64 := by
    simp [kg7SymBr.res, RegFile.get, E.eval, h10]
  have hstF : Steps keygenImage7 (kg7SymBr.res.toState u) 1 1
      (kg7SymFail.res.toState (kg7SymBr.res.toState u)) :=
    Steps.of_eq (symRun_sound kg7SymFail codeAt_kg7BlkFail _ hpc1 trivial) rfl rfl
  have hf := symRun_ecall kg7SymFail codeAt_kg7BlkFail (kg7SymBr.res.toState u) trivial kg7StopFail
  have h2_5 : (kg7SymFail.res.toState (kg7SymBr.res.toState u)).getReg .x5 = 1#64 := by
    simp [kg7SymFail.res, RegFile.get, E.eval]
  have h2_10 : (kg7SymFail.res.toState (kg7SymBr.res.toState u)).getReg .x10 = 1#64 := by
    simp [kg7SymFail.res, kg7SymBr.res, RegFile.get, E.eval, h10]
  show SimRun keygenImage7 u (pure none) 25 _
  refine (SimRun.of_steps_val none (hstBr.trans hstF)).conseq (by decide) ?_
  rintro t a c ⟨rfl, rfl, rfl⟩ _
  refine ⟨⟨hf, h2_5, ?_⟩, by decide, by decide⟩
  exact if_neg (by rw [h2_10]; decide)

/-- A match (`a0 = 0`, the cache holding `tr`): the root frame from slots `(8,0)`, `(8,1)`, HASH to `32`,
    `a0 = 0`, `t0 = 1`, halt with exit `0`. -/
theorem kgTailSome_spec (u : MachineState) (tr : MerkleTree) (hpc : u.pc = 0x102c#64)
    (h10 : u.getReg .x10 = 0#64) (hc : L3CacheAt u tr) :
    SimRun keygenImage7 u (kgTail7 (some tr)) 25
      (fun v a c => KgHalt v a ∧ c.steps ≤ 25 ∧ c.cycles ≤ 154) := by
  -- the exit test falls through
  set v1 := kg7SymBr.res.toState u with hv1
  have hstBr : Steps keygenImage7 u 1 1 v1 :=
    Steps.of_eq (symRun_sound kg7SymBr codeAt_kg7BlkBr u hpc trivial) rfl rfl
  have hpc1 : v1.pc = 0x1030#64 := by
    simp [v1, kg7SymBr.res, E.eval, CmpOp.eval, h10]
  have hmem1 : ∀ a, v1.getMem a = u.getMem a := SymState.memEq_of_nil kg7MemNilBr u _
  -- the root frame
  set v2 := kg7SymRoot.res.toState v1 with hv2
  have hstRoot : Steps keygenImage7 v1 21 21 v2 :=
    Steps.of_eq (symRun_sound kg7SymRoot codeAt_kg7BlkRoot v1 hpc1 trivial) rfl rfl
  have hfEc : fetch keygenImage7 v2 = some (.base .ECALL) :=
    symRun_ecall kg7SymRoot codeAt_kg7BlkRoot v1 trivial kg7StopRoot
  have h2_pc : v2.pc = 0x1084#64 := by simp [v2, kg7SymRoot.res, E.eval]
  have h2_5 : v2.getReg .x5 = 0#64 := by simp [v2, kg7SymRoot.res, RegFile.get, E.eval]
  have h2_10 : v2.getReg .x10 = 0x1000#64 := by simp [v2, kg7SymRoot.res, RegFile.get, E.eval]
  have h2_11 : v2.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    simp [v2, kg7SymRoot.res, RegFile.get, E.eval]
  have h2_12 : v2.getReg .x12 = 32#64 := by simp [v2, kg7SymRoot.res, RegFile.get, E.eval]
  have hval : hashArgumentsValid v2 = true :=
    hashArgumentsValid_of v2 0x1000#64 32#64 1 h2_10 h2_11 h2_12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  -- the cache slots `(8,0)` and `(8,1)`
  have hl0 : u.getMem 0x80040#64 = nodeLo0 tr.leftChild := by
    have h := (L3CacheAt.leftChild hc).1
    rwa [show (ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - 8) + 0)) : Word) = 0x80040#64 by decide] at h
  have hl1 : u.getMem 0x80048#64 = nodeLo1 tr.leftChild := by
    have h := (L3CacheAt.leftChild hc).2.1
    rwa [show (ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - 8) + 0)) + 8#64 : Word) = 0x80048#64 by decide] at h
  have hr0 : u.getMem 0x80060#64 = nodeLo0 tr.rightChild := by
    have h := (L3CacheAt.rightChild hc).1
    rwa [show (ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - 8) + 1)) : Word) = 0x80060#64 by decide] at h
  have hr1 : u.getMem 0x80068#64 = nodeLo1 tr.rightChild := by
    have h := (L3CacheAt.rightChild hc).2.1
    rwa [show (ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - 8) + 1)) + 8#64 : Word) = 0x80068#64 by decide] at h
  -- the frame equals `wireH 3 0 0 8 xL xR`
  have hq : hashInput v2 = wireH 3 0 0 8 tr.leftChild tr.rightChild := by
    rw [hashInput_eq_mkQuery v2 0x1000#64 1 le_rfl h2_10 h2_11 (by decide) (by decide)]
    unfold wireH wireCircuit
    apply mkQuery_congr
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e : v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 0)) = 0x80003200#64 := by
        simp [v2, kg7SymRoot.res, memEval, Addr.eval, E.eval, BinOp.eval]
      show v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 0)) = _
      rw [e, if_pos rfl, hiMaskOf_children7, hdr_root]
    · have e : v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 1)) = 0#64 := by
        simp [v2, kg7SymRoot.res, memEval, Addr.eval, E.eval, BinOp.eval]
      show v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 1)) = _
      rw [e]; rfl
    · have e : v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 2)) = v1.getMem 0x80040#64 := by
        simp [v2, kg7SymRoot.res, memEval, Addr.eval, E.eval, BinOp.eval]
      show v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 2)) = _
      rw [e, hmem1, hl0]; simp [nodesPayloadWord]
    · have e : v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 3)) = v1.getMem 0x80048#64 := by
        simp [v2, kg7SymRoot.res, memEval, Addr.eval, E.eval, BinOp.eval]
      show v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 3)) = _
      rw [e, hmem1, hl1]; simp [nodesPayloadWord]
    · have e : v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 4)) = v1.getMem 0x80060#64 := by
        simp [v2, kg7SymRoot.res, memEval, Addr.eval, E.eval, BinOp.eval]
      show v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 4)) = _
      rw [e, hmem1, hr0]; simp [nodesPayloadWord]
    · have e : v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 5)) = v1.getMem 0x80068#64 := by
        simp [v2, kg7SymRoot.res, memEval, Addr.eval, E.eval, BinOp.eval]
      show v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 5)) = _
      rw [e, hmem1, hr1]; simp [nodesPayloadWord]
    · have e : v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 6)) = 0#64 := by
        simp [v2, kg7SymRoot.res, memEval, Addr.eval, E.eval, BinOp.eval]
      show v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 6)) = _
      rw [e]; simp [nodesPayloadWord]
    · have e : v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 7)) = 0#64 := by
        simp [v2, kg7SymRoot.res, memEval, Addr.eval, E.eval, BinOp.eval]
      show v2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * 7)) = _
      rw [e]; simp [nodesPayloadWord]
  -- HASH, then `a0 = 0; t0 = 1` and the final `ecall`
  have hH := SimRun.of_hash hfEc h2_5 hval hq
  show SimRun keygenImage7 u
    (hQuery (wireH 3 0 0 8 tr.leftChild tr.rightChild) >>= fun root => pure (some (pkRootOf root))) 25 _
  refine (SimRun.steps_then (hstBr.trans hstRoot)
    (hH.bind (ideal₂ := fun root => pure (some (pkRootOf root))) (m₂ := 2)
      (P₂ := fun _ _ _ t a c => KgHalt t a ∧ c = ⟨2, 2, 0, 0⟩)
      (fun w root c₁ hP _ => ?_))).conseq (by decide) ?_
  · obtain ⟨hw_eq, _⟩ := hP
    subst hw_eq
    have hpcw : (writeHash v2 root).pc = 0x1088#64 := by rw [writeHash_pc, h2_pc]; decide
    have hstFin : Steps keygenImage7 (writeHash v2 root) 2 2 (kg7SymFin.res.toState (writeHash v2 root)) :=
      Steps.of_eq (symRun_sound kg7SymFin codeAt_kg7BlkFin _ hpcw trivial) rfl rfl
    have hfFin := symRun_ecall kg7SymFin codeAt_kg7BlkFin (writeHash v2 root) trivial kg7StopFin
    have h3_5 : (kg7SymFin.res.toState (writeHash v2 root)).getReg .x5 = 1#64 := by
      simp [kg7SymFin.res, RegFile.get, E.eval]
    have h3_10 : (kg7SymFin.res.toState (writeHash v2 root)).getReg .x10 = 0 := by
      simp [kg7SymFin.res, RegFile.get, E.eval]
    have hmem3 : ∀ a, (kg7SymFin.res.toState (writeHash v2 root)).getMem a = (writeHash v2 root).getMem a :=
      SymState.memEq_of_nil kg7MemNilFin _ _
    have hw := writeHash_getMem_words v2 root
    rw [h2_12, show (32#64 : Word) + 8#64 = 40#64 by decide] at hw
    refine (SimRun.of_steps_val (some (pkRootOf root)) hstFin).conseq le_rfl ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨hfFin, h3_5, ?_⟩, rfl⟩
    rw [if_pos h3_10]
    exact congrArg some (readBuffer_pk_eq_pkRoot7 _ root (by rw [hmem3]; exact hw.1)
      (by rw [hmem3]; exact hw.2.1))
  · rintro t a c ⟨c', ⟨w, root, c₁, c₂, ⟨_, rfl⟩, _, ⟨hh, rfl⟩, _, rfl⟩, _, rfl⟩ _
    refine ⟨hh, ?_, ?_⟩ <;> simp [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]

/-- `jal ra, match_search` (word `10`), the search, and the tail. -/
theorem kgSearchTail_spec (hms : MatchSearchSpec) (tr : MerkleTree) (t : MachineState)
    (hpc : t.pc = 0x1028#64) (hc : L3CacheAt t tr) :
    SimRun keygenImage7 t (matchSearch tr >>= kgTail7) (1 + MS_MAX_STEPS + 25)
      (fun v a c => KgHalt v a ∧ c.steps ≤ 1 + MS_MAX_STEPS + 25 ∧ c.cycles ≤ 1 + MS_MAX_CYCLES + 154) := by
  have hjal : Steps keygenImage7 t 1 1 ((t.setReg .x1 0x102c#64).setPC KG7_PC_match_search) :=
    jal_step_of_word (w := 0x5fc000ef#32) (off := 0x5fc#21) (fetch_glue 10 _ rfl t hpc) rfl hpc
      (by decide) (by decide)
  have hc' : L3CacheAt ((t.setReg .x1 0x102c#64).setPC KG7_PC_match_search) tr :=
    L3CacheAt.of_memEqOutside hc (ranges := [])
      (fun a _ => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]) (fun _ h => nomatch h)
  have hS := hms codeAt_matchSearch_keygen7 tr _ rfl hc'
  refine ((SimRun.steps_then hjal hS).bind (m₂ := 25)
      (P₂ := fun _ _ _ v a c => KgHalt v a ∧ c.steps ≤ 25 ∧ c.cycles ≤ 154) ?_).conseq le_rfl ?_
  · rintro u found c ⟨c', ⟨hupc, _, _, _, hmatch, _, _⟩, _, _⟩ _
    have hpcu : u.pc = 0x102c#64 := by
      rw [hupc, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
    cases found with
    | none => exact kgTailNone_spec u hpcu hmatch.1
    | some tr' => exact kgTailSome_spec u tr' hpcu hmatch.1 hmatch.2
  · rintro v a c ⟨u, found, c₁, c₂, ⟨c', ⟨_, _, _, _, _, hst, hcy⟩, _, rfl⟩, _, ⟨hh, hst2, hcy2⟩, _, rfl⟩ _
    refine ⟨hh, ?_, ?_⟩ <;> simp only [ExecCost.add] <;> omega

/-! ### 5. The whole run -/

/-- Step bound of the K1 run up to its final `ecall`. -/
def KG7_STEPS : Nat := 10 + htBuildTreeMaxSteps 9 + (1 + MS_MAX_STEPS + 25)

/-- Cycle bound of the K1 run up to its final `ecall`. -/
def KG7_CYCLES : Nat := 10 + htBuildTreeMaxCycles 9 + (1 + MS_MAX_CYCLES + 154)

theorem kg7_steps_lt : KG7_STEPS + 1 ≤ CYCLE_LIMIT := by
  simp only [KG7_STEPS, htBuildTreeMaxSteps, subtreeMaxSteps, MS_MAX_STEPS, CYCLE_LIMIT]; omega

theorem kg7_cycles_lt : KG7_CYCLES + 1 < CYCLE_LIMIT := by
  simp only [KG7_CYCLES, htBuildTreeMaxCycles, subtreeMaxCycles, MS_MAX_CYCLES, CYCLE_LIMIT]; omega

/-- K1 from the initial state lockstep-simulates `keygenIdeal7 sk` up to its final `ecall`. -/
theorem keygen7_simRun (hms : MatchSearchSpec) (sk : SecretKey) :
    SimRun keygenImage7 (initialState submission7 .keygen sk) (keygenIdeal7 sk) KG7_STEPS
      (fun v a c => KgHalt v a ∧ c.cycles ≤ KG7_CYCLES) := by
  obtain ⟨hpc0, hsp0, hx18, hsk0, hsk1⟩ := initialState_keygen7_props sk
  set s0 := initialState submission7 .keygen sk with hs0
  -- the prelude (words `0..8`)
  set s1 := kg7SymPre.res.st.toState s0 (kg7SymPre.res.pc.eval s0) with hs1
  have hstPre : Steps keygenImage7 s0 9 9 s1 :=
    Steps.of_eq (symRun_sound kg7SymPre codeAt_kg7BlkPre s0 hpc0 trivial) rfl rfl
  have hpc1 : s1.pc = 0x1024#64 := by simp [s1, kg7SymPre.res, E.eval]
  have hregsPre : RegsPreserved [.x5, .x6, .x9, .x19, .x20, .x26, .x27] s0 s1 :=
    SymState.regsPreserved kg7PresPre s0 _
  have hmemPre : MemEqOutside [(0x2dd0, 0x2dd8)] s0 s1 := by
    apply SymState.memEqOutside s0 _
    intro kv hkv a ha; have h1 := ha (0x2dd0, 0x2dd8) (by simp)
    simp only [kg7SymPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h1; simp at h1
  have hN1 : s1.getMem (htNAddr 3) = BitVec.ofNat 64 (htN 3) := by
    rw [show htNAddr 3 = 11728#64 from rfl, show htN 3 = 416 from rfl]
    simp [s1, kg7SymPre.res, memEval, Addr.eval, E.eval]
  -- `jal ra, ht_build_tree` (word `9`)
  have hstCall : Steps keygenImage7 s1 1 1 ((s1.setReg .x1 0x1028#64).setPC KG7_PC_ht_build_tree) :=
    jal_step_of_word (w := 0x168000ef#32) (off := 0x168#21) (fetch_glue 9 _ rfl s1 hpc1) rfl hpc1
      (by decide) (by decide)
  set s2 := (s1.setReg .x1 0x1028#64).setPC KG7_PC_ht_build_tree with hs2
  have hregs12 : RegsPreserved [.x1] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hmem12 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    rw [hs2, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have h2_1 : s2.getReg .x1 = 0x1028#64 := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have h2_2 : s2.getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES := by
    rw [hregs12 .x2 (by decide), hregsPre .x2 (by decide), hsp0]
  have hMB : (BitVec.ofNat 64 MEMORY_BYTES).toNat = MEMORY_BYTES :=
    bv_ofNat_toNat_small (by unfold MEMORY_BYTES; omega)
  -- the cache build
  have hb := htBuildL3CacheGen_spec htBuildTreeLayout_keygen7 (skSeedOf sk) (s2.getReg .x8).toNat s2 rfl
    (by rw [h2_2, hMB]; unfold MEMORY_BYTES; omega)
    (by rw [h2_2, hMB]; unfold MEMORY_BYTES; omega)
    (by rw [h2_2, hMB])
    (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (s2.getReg .x8).isLt]))
    (by rw [hregs12 .x9 (by decide)]; simp [s1, kg7SymPre.res, RegFile.get, E.eval])
    (by rw [hregs12 .x18 (by decide), hregsPre .x18 (by decide), hx18])
    (by rw [hregs12 .x19 (by decide)]; simp [s1, kg7SymPre.res, RegFile.get, E.eval])
    (by rw [hregs12 .x20 (by decide)]; simp [s1, kg7SymPre.res, RegFile.get, E.eval, targetLeafWord])
    (by rw [hregs12 .x26 (by decide)]; simp [s1, kg7SymPre.res, RegFile.get, E.eval, htL])
    (by rw [hregs12 .x27 (by decide)]; simp [s1, kg7SymPre.res, RegFile.get, E.eval, htW])
    (by rw [hmem12, hmemPre 16#64 (fun r hr => by simp at hr; rw [hr]; left; decide), hsk0])
    (by rw [hmem12, hmemPre 24#64 (fun r hr => by simp at hr; rw [hr]; left; decide), hsk1])
    (by rw [hmem12, hN1])
  have hst02 : Steps keygenImage7 s0 10 10 s2 := Steps.of_eq (hstPre.trans hstCall) rfl rfl
  rw [keygenIdeal7_eq]
  refine ((SimRun.steps_then hst02 hb).bind (m₂ := 1 + MS_MAX_STEPS + 25)
    (P₂ := fun _ _ _ v a c => KgHalt v a ∧ c.steps ≤ 1 + MS_MAX_STEPS + 25 ∧ c.cycles ≤ 1 + MS_MAX_CYCLES + 154)
    ?_).conseq le_rfl ?_
  · rintro t tr c ⟨c', ⟨ht_pc, _, _, _, _, _, ht_cache, _, _, _, _⟩, _, _⟩ _
    have hpct : t.pc = 0x1028#64 := by rw [ht_pc, h2_1]; decide
    exact kgSearchTail_spec hms tr t hpct ht_cache
  · rintro v a c ⟨t, tr, c₁, c₂, ⟨c', ⟨_, _, _, _, _, _, _, _, _, hst, hcy⟩, _, rfl⟩, _, ⟨hh, hst2, hcy2⟩, _, rfl⟩ _
    refine ⟨hh, ?_⟩
    simp only [ExecCost.add, KG7_CYCLES]
    omega

/-- K1 refines `keygenIdeal7`: exit `0` with the public key at `32..47` exactly when the ideal returns `some`,
    the same compression blocks and hash calls, inside the cycle limit. -/
theorem keygen7_execSim (hms : MatchSearchSpec) (sk : SecretKey) :
    ExecSim
      (fun exec out blks _ =>
        exec.cycles < CYCLE_LIMIT ∧
        exec.compressions = blks ∧
        (if exec.exit = .success then some (readOutput sizes7 bgs4Layout .keygen exec.state) else none) = out)
      (Riscv.execute keygenImage7 CYCLE_LIMIT (initialState submission7 .keygen sk))
      (keygenIdeal7 sk) := by
  refine (keygen7_simRun hms sk).halt (fuel := CYCLE_LIMIT) kg7_steps_lt ?_
  rintro t a c ⟨⟨hf, h5, hout⟩, hcy⟩ _
  refine ⟨hf, h5, ?_, rfl, ?_⟩
  · have := kg7_cycles_lt
    show c.cycles + 1 < CYCLE_LIMIT
    omega
  · show (if (if t.getReg .x10 = 0 then Exit.success else Exit.failure) = Exit.success then
        some (readOutput sizes7 bgs4Layout .keygen t) else none) = a
    by_cases h0 : t.getReg .x10 = 0
    · rw [if_pos h0, if_pos rfl]; rw [if_pos h0] at hout; exact hout
    · rw [if_neg h0, if_neg (by decide)]; rw [if_neg h0] at hout; exact hout

/-! ### 6. The four statements of `Submission.lean` -/

/-! Field lemmas for `Submission.run`, stated for an abstract `sub` so that no defeq check unfolds the concrete
RISC-V execution (the parent's practice). -/

private theorem evalWithAnswerFn_run_keygen_compressions7 (h : Hash) (sub : Submission) (sk : SecretKey) :
    (evalWithAnswerFn h (sub.run .keygen sk)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk))).compressions := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem evalWithAnswerFn_run_keygen_cycles7 (h : Hash) (sub : Submission) (sk : SecretKey) :
    (evalWithAnswerFn h (sub.run .keygen sk)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk))).cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem calls_run_keygen7 (h : Hash) (sub : Submission) (sk : SecretKey) :
    calls h (sub.run .keygen sk) =
      hashCalls h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk)) := by
  unfold Submission.run
  rw [Security.FiniteTable.calls_bind]
  simp only [Security.FiniteTable.calls_pure, Nat.add_zero]
  rfl

theorem keygen7_output (hms : MatchSearchSpec) : OutputAt .keygen := by
  intro h sk
  obtain ⟨_, _, hout⟩ := (keygen7_execSim hms sk).eval h
  unfold Submission.run
  rw [image_keygen7, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  dsimp only
  exact hout

theorem keygen7_compressions (hms : MatchSearchSpec) : CompAt .keygen := by
  intro h sk
  obtain ⟨_, hcomp, _⟩ := (keygen7_execSim hms sk).eval h
  rw [evalWithAnswerFn_run_keygen_compressions7 h submission7 sk, image_keygen7, hcomp]
  rfl

theorem keygen7_calls (hms : MatchSearchSpec) : CallsAt .keygen := by
  intro h sk
  have heq := (keygen7_execSim hms sk).hashCalls_eq h
  rw [calls_run_keygen7 h submission7 sk, image_keygen7, heq]
  exact Nat.le_of_eq rfl

theorem keygen7_termination (hms : MatchSearchSpec) : TermAt .keygen := by
  intro h sk
  obtain ⟨hcyc, _, _⟩ := (keygen7_execSim hms sk).eval h
  rw [evalWithAnswerFn_run_keygen_cycles7 h submission7 sk, image_keygen7]
  exact hcyc

end ShrincsGolfCandidate.Tail7.Machine
