import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers
import ShrincsGolfCandidate.F5d.DenseAt
import ShrincsGolfCandidate.F5d.DenseRankSteps

/-!
# F5d · the routine `dense_eval`: blocks and loops

Derived from submission ecd2db1d's file of the same name (Apache 2.0), which is FF-GardenFn's file (submissions
8e750bc8 and c25fe452) ported to the tree of submission ecf9306b. The routine is
`CODE_dense_eval` (157 words, module `Machine.AutoLayout`): the decoder of the dense labels (flattened digest `X`,
valid iff `1 ≤ X ≤ T·C`, label `(X - 1) mod T`, digits by unranking `(X - 1) / T`).
This file proves its pieces at a given base `D` (`CodeAt image D CODE_dense_eval`):

* one lemma per basic block (`dn_*`), each over `BitVec.ofNat` register values, with step and cycle
  counts or bounds and a frame (`RegsPreserved`, memory);
* the loops: the binary search over the split prefixes (`dn_bs_loop`), the 64-round restoring division
  (`dn_div_loop`, arithmetic in `divInv_step`), the digit probe (`dn_probe_loop`), the digit positions of a
  half (`dn_pos_loop`) and a whole half (`dn_half`), each with its invariant from the ranking package
  (modules `F5d.DenseRank`, `F5d.DenseRankSteps`).

* the routine: `dn_mid` (word 68 to the return: the split, `n(b, s - u)`, the division, both halves called by
  `jal t3` and returning by `jalr zero, 0(t3)`), `dn_back` (word 34 on: the rank, the search, the subtraction of
  `H[k - 1]`; the bracket gives `unrankList_of_bracket`), and `dn_main` (the whole routine from its first word,
  conclusion `DnPost`: return, frame, and on an accepted word `a0 = 1`, `a1 = payloadC`, the digits
  `extractDigitC` at `0x1500 + 8 c`, at most `682 + 12 k + 20 (L - 2) + 14 s` steps and `700 + …` cycles for a
  search depth `k` with `splitM l ≤ 2 ^ k`; on a rejected word `a0 = a1 = 0`, at most 37 steps and 46 cycles).

Module `Machine.WotsEvalProof` states `denseEval_spec` and `wotsEvalDigest_spec` from `dn_main`. Table entries are
read only through `DenseAt`; nothing here evaluates `cnt` or `splitPrefix`.

Changed from submission ecd2db1d: prove the folded divisor and digit probes at their emitted PCs and charge their direct, reflected and zero paths.
-/

namespace ShrincsGolfCandidate.F5d.DenseEval

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ### Generic facts -/

theorem bv_ofNat_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  exact (Nat.mul_mod a b _).symm

theorem bv_ofNat_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem bv_ofNat_uge {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (!(BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b)) = decide (b ≤ a) := by
  rw [bv_uge_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem bv_ofNat_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he => h (by
      have := congrArg BitVec.toNat he
      rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this)
    simp [this, h]

theorem bv_ofNat_bne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = !decide (a = b) := by
  rw [bne, bv_ofNat_beq ha hb]

/-- An address given by its value: `getMem` at any word of that value. -/
theorem getMem_of_toNat {s : MachineState} {n : Nat} {v : Word} (hn : n < 2 ^ 64)
    (h : s.getMem (BitVec.ofNat 64 n) = v) : ∀ a : Word, a.toNat = n → s.getMem a = v := by
  intro a ha
  have : a = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (by rw [ha, bv_ofNat_toNat_of_lt hn])
  rw [this]; exact h

theorem toState_init_eq (s : MachineState) (p : Word) : SymState.init.toState s p = s.setPC p := by
  rw [← SymState.toState_setPC SymState.init s s.pc p, SymState.init_toState]

theorem Steps.of_jal_x {image : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL rd off))) :
    Steps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_jalr0 {image : Image} {s : MachineState} {rs : Reg}
    (hf : fetch image s = some (.base (.JALR .x0 rs 0#12))) :
    Steps image s 1 1 (s.setPC (s.getReg rs &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs 0#12)) =
      some (s.setPC (s.getReg rs &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

/-- A block whose symbolic state is the initial one only moves the program counter. -/
theorem steps_pc_only {cfg : Config} {image : Image} {sub : List (BitVec 32)} {p : Word} {fuel : Nat}
    {r : Result} (hrun : symRun cfg sub 0x1000#64 fuel = some r) (hind : allPcIndep sub = true)
    (hc : CodeAt image p sub) (u : MachineState) (hpc : u.pc = p) (hst : r.st = SymState.init)
    (q : Word) (hq : r.pc.eval u + (p - 0x1000#64) = q) :
    Steps image u r.steps r.cycles (u.setPC q) := by
  have hobl : r.obligs u := by rw [Result.obligs, hst]; exact trivial
  have h := symRun_reloc hrun hind hc u hpc hobl
  rwa [hst, hq, toState_init_eq] at h

/-! ### The blocks of `CODE_dense_eval` (word index, length) -/

def dnBlk (i n : Nat) : List (BitVec 32) := (CODE_dense_eval.drop i).take n

theorem dnCode {image : Image} {D : Word} (hcode : CodeAt image D CODE_dense_eval) (i n : Nat)
    (h : i + n ≤ 157) : CodeAt image (D + BitVec.ofNat 64 (4 * i)) (dnBlk i n) :=
  CodeAt.sub hcode i n (by simpa [show CODE_dense_eval.length = 157 from rfl] using h)

-- head (words 0 to 44)
shrincs_block dnSymB0 := symRun {} (dnBlk 0 24) 0x1000#64 26
shrincs_block dnSymB1 := symRun {} (dnBlk 24 1) 0x1000#64 3
shrincs_block dnSymB2 := symRun {} (dnBlk 25 2) 0x1000#64 4
shrincs_block dnSymB3 := symRun {} (dnBlk 27 6) 0x1000#64 8
shrincs_block dnSymB4 := symRun {} (dnBlk 33 1) 0x1000#64 3
shrincs_block dnSymB5 := symRun {} (dnBlk 34 11) 0x1000#64 13
-- binary search (45 to 58)
shrincs_block dnSymS1 := symRun {} (dnBlk 45 1) 0x1000#64 3
shrincs_block dnSymS2 := symRun {} (dnBlk 46 6) 0x1000#64 8
shrincs_block dnSymS3 := symRun {} (dnBlk 52 1) 0x1000#64 3
shrincs_block dnSymS4 := symRun {} (dnBlk 53 2) 0x1000#64 4
shrincs_block dnSymS5 := symRun {} (dnBlk 55 2) 0x1000#64 4
shrincs_block dnSymS6 := symRun {} (dnBlk 57 2) 0x1000#64 4
-- subtraction, split (59 to 82)
shrincs_block dnSymB6 := symRun {} (dnBlk 59 1) 0x1000#64 3
shrincs_block dnSymB7 := symRun {} (dnBlk 60 8) 0x1000#64 10
shrincs_block dnSymB8 := symRun {} (dnBlk 68 15) 0x1000#64 17
-- division (83 to 91)
shrincs_block dnSymD1 := symRun {} (dnBlk 83 5) 0x1000#64 7
shrincs_block dnSymD2 := symRun {} (dnBlk 88 2) 0x1000#64 4
shrincs_block dnSymD3 := symRun {} (dnBlk 90 2) 0x1000#64 4
-- the two halves and the end (92 to 108)
shrincs_block dnSymB9 := symRun {} (dnBlk 92 6) 0x1000#64 8
shrincs_block dnSymB10 := symRun {} (dnBlk 99 4) 0x1000#64 6
shrincs_block dnSymB11 := symRun {} (dnBlk 104 1) 0x1000#64 3
shrincs_block dnSymF := symRun {} (dnBlk 106 2) 0x1000#64 4
-- one half (109 to 130)
shrincs_block dnSymH0 := symRun {} (dnBlk 109 3) 0x1000#64 5
shrincs_block dnSymP1 := symRun {} (dnBlk 112 1) 0x1000#64 3
shrincs_block dnSymP2 := symRun {} (dnBlk 113 3) 0x1000#64 5
shrincs_block dnSymQ1 := symRun {} (dnBlk 116 1) 0x1000#64 4
shrincs_block dnSymQ2 := symRun {} (dnBlk 118 4) 0x1000#64 6
shrincs_block dnSymT := symRun {} (dnBlk 122 6) 0x1000#64 8
shrincs_block dnSymL := symRun {} (dnBlk 128 2) 0x1000#64 4

theorem dnIndepB0 : allPcIndep (dnBlk 0 24) = true := by decide
theorem dnIndepB1 : allPcIndep (dnBlk 24 1) = true := by decide
theorem dnIndepB2 : allPcIndep (dnBlk 25 2) = true := by decide
theorem dnIndepB3 : allPcIndep (dnBlk 27 6) = true := by decide
theorem dnIndepB4 : allPcIndep (dnBlk 33 1) = true := by decide
theorem dnIndepB5 : allPcIndep (dnBlk 34 11) = true := by decide
theorem dnIndepS1 : allPcIndep (dnBlk 45 1) = true := by decide
theorem dnIndepS2 : allPcIndep (dnBlk 46 6) = true := by decide
theorem dnIndepS3 : allPcIndep (dnBlk 52 1) = true := by decide
theorem dnIndepS4 : allPcIndep (dnBlk 53 2) = true := by decide
theorem dnIndepS5 : allPcIndep (dnBlk 55 2) = true := by decide
theorem dnIndepS6 : allPcIndep (dnBlk 57 2) = true := by decide
theorem dnIndepB6 : allPcIndep (dnBlk 59 1) = true := by decide
theorem dnIndepB7 : allPcIndep (dnBlk 60 8) = true := by decide
theorem dnIndepB8 : allPcIndep (dnBlk 68 15) = true := by decide
theorem dnIndepD1 : allPcIndep (dnBlk 83 5) = true := by decide
theorem dnIndepD2 : allPcIndep (dnBlk 88 2) = true := by decide
theorem dnIndepD3 : allPcIndep (dnBlk 90 2) = true := by decide
theorem dnIndepB9 : allPcIndep (dnBlk 92 6) = true := by decide
theorem dnIndepB10 : allPcIndep (dnBlk 99 4) = true := by decide
theorem dnIndepB11 : allPcIndep (dnBlk 104 1) = true := by decide
theorem dnIndepF : allPcIndep (dnBlk 106 2) = true := by decide
theorem dnIndepH0 : allPcIndep (dnBlk 109 3) = true := by decide
theorem dnIndepP1 : allPcIndep (dnBlk 112 1) = true := by decide
theorem dnIndepP2 : allPcIndep (dnBlk 113 3) = true := by decide
theorem dnIndepQ1 : allPcIndep (dnBlk 116 1) = true := by decide
theorem dnIndepQ2 : allPcIndep (dnBlk 118 4) = true := by decide
theorem dnIndepT : allPcIndep (dnBlk 122 6) = true := by decide
theorem dnIndepL : allPcIndep (dnBlk 128 2) = true := by decide

shrincs_block dnSymB8b := symRun {} (dnBlk 81 1) 0x1000#64 4
theorem dnIndepB8b : allPcIndep (dnBlk 81 1) = true := by decide
shrincs_block dnSymBInit := symRun {} (dnBlk 82 1) 0x1000#64 3
shrincs_block dnSymBRow := symRun {} (dnBlk 131 2) 0x1000#64 4
shrincs_block dnSymBMid := symRun {} (dnBlk 133 2) 0x1000#64 4
shrincs_block dnSymBDirect := symRun {} (dnBlk 135 4) 0x1000#64 6
shrincs_block dnSymBMirror := symRun {} (dnBlk 139 4) 0x1000#64 6
shrincs_block dnSymPTop := symRun {} (dnBlk 143 2) 0x1000#64 4
shrincs_block dnSymPMid := symRun {} (dnBlk 145 2) 0x1000#64 4
shrincs_block dnSymPDirect := symRun {} (dnBlk 147 4) 0x1000#64 6
shrincs_block dnSymPMirror := symRun {} (dnBlk 151 4) 0x1000#64 6
shrincs_block dnSymPZero := symRun {} (dnBlk 155 2) 0x1000#64 4
shrincs_block dnSymTest := symRun {} (dnBlk 117 1) 0x1000#64 3

/-! ### Bit-level facts on `BitVec.ofNat` values -/

theorem bv_ofNat_shl (n k : Nat) (hk : k < 64) (h : n * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_ofNat_toNat n k hk h, bv_ofNat_toNat_of_lt h]

theorem bv_or_bit (a b : Nat) (hb : b < 2) (ha : 2 * a + b < 2 ^ 64) :
    BitVec.ofNat 64 (2 * a) ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (2 * a + b) := by
  have hsh : BitVec.ofNat 64 (2 * a) = BitVec.ofNat 64 a <<< 1 := by
    rw [bv_ofNat_shl a 1 (by decide) (by simp only [pow_one]; omega), pow_one, Nat.mul_comm]
  rw [hsh, BitVec.or_comm, bv_or_shift_eq_add (by simp only [pow_one]; omega) (by decide)
    (by simp only [pow_one]; omega), pow_one, Nat.mul_comm a 2, Nat.add_comm]

/-- Shift amounts of the routine's immediate shifts. -/
theorem sh_1 : (1#64 : Word).toNat % 64 = 1 := rfl
theorem sh_3 : (3#64 : Word).toNat % 64 = 3 := rfl
theorem sh_4 : (4#64 : Word).toNat % 64 = 4 := rfl
theorem sh_7 : (7#64 : Word).toNat % 64 = 7 := rfl
theorem sh_32 : (32#64 : Word).toNat % 64 = 32 := rfl
theorem sh_61 : (61#64 : Word).toNat % 64 = 61 := rfl
theorem sh_6 : (6#64 : Word).toNat % 64 = 6 := rfl
theorem sh_58 : (58#64 : Word).toNat % 64 = 58 := rfl
theorem sh_63 : (63#64 : Word).toNat % 64 = 63 := rfl

theorem E_eval_ite (s : MachineState) (op : CmpOp) (x y a b : E) :
    E.eval s (.ite op x y a b) =
      if op.eval (x.eval s) (y.eval s) = true then a.eval s else b.eval s := rfl

/-- The program counter after a block that ends in a branch, relocated to `D`, with the branch condition
`c` read as a proposition `P`. -/
theorem pc_branch (D : Word) (s : MachineState) (c : Bool) (P : Prop) [Decidable P] (hP : c = true ↔ P)
    (i j k : Nat) (x y : Word)
    (hx : BitVec.ofNat 64 (4 * i) + (x - 0x1000#64) = BitVec.ofNat 64 (4 * j))
    (hy : BitVec.ofNat 64 (4 * i) + (y - 0x1000#64) = BitVec.ofNat 64 (4 * k)) :
    (if c = true then E.eval s (.c x) else E.eval s (.c y)) + ((D + BitVec.ofNat 64 (4 * i)) - 0x1000#64) =
      if P then D + BitVec.ofNat 64 (4 * j) else D + BitVec.ofNat 64 (4 * k) := by
  have ex : E.eval s (.c x) = x := rfl
  have ey : E.eval s (.c y) = y := rfl
  rw [ex, ey]
  by_cases h : P
  · rw [if_pos (hP.mpr h), if_pos h]; exact bv_reloc_off D _ _ _ hx
  · rw [if_neg (fun hc => h (hP.mp hc)), if_neg h]; exact bv_reloc_off D _ _ _ hy

theorem bv_ofNat_shl_mod (n k : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt hn, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_mod]

theorem bv_ofNat_shr (n k : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shr_ofNat_toNat n k hn, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem bv_ofNat_add_neg8 {n : Nat} (hn : n + 8 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 8) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 n := by
  have hneg : (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 := rfl
  rw [hneg, ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) hn, Nat.add_sub_cancel]

theorem bv_ofNat_add_neg16 {n : Nat} (hn : n + 16 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 16) + 0xfffffffffffffff0#64 = BitVec.ofNat 64 n := by
  have hneg : (0xfffffffffffffff0#64 : Word) = -BitVec.ofNat 64 16 := rfl
  rw [hneg, ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) hn, Nat.add_sub_cancel]

/-! ### The restoring division, on numbers

Round with counter `e + 1` (`e = 63, …, 0`): the dividend `Q = A * 2^(e+1) + L` (`L < 2^(e+1)` its unread
low bits), the remainder register `A % Dv`, the other register `L * 2^(63-e) + A / Dv` (unread bits high,
quotient bits low). One round reads the top bit `L / 2^e` and moves to `A' = 2 A + L / 2^e`,
`L' = L % 2^e`. -/

theorem divInv_step {Dv A L e : Nat} (he : e ≤ 63) (hD0 : 0 < Dv)
    (hL : L < 2 ^ (e + 1)) (hA : A < Dv * 2 ^ (63 - e)) :
    L * 2 ^ (63 - e) + A / Dv < 2 ^ 64 ∧
    (L * 2 ^ (63 - e) + A / Dv) / 2 ^ 63 = L / 2 ^ e ∧
    L / 2 ^ e < 2 ∧
    (L * 2 ^ (63 - e) + A / Dv) * 2 % 2 ^ 64 = 2 * (L % 2 ^ e * 2 ^ (63 - e) + A / Dv) ∧
    L % 2 ^ e * 2 ^ (63 - e) + A / Dv < 2 ^ 63 ∧
    2 * (A % Dv) + L / 2 ^ e < 2 * Dv ∧
    2 * A + L / 2 ^ e < Dv * 2 ^ (64 - e) ∧
    (2 * (A % Dv) + L / 2 ^ e < Dv →
      (2 * A + L / 2 ^ e) / Dv = 2 * (A / Dv) ∧
      (2 * A + L / 2 ^ e) % Dv = 2 * (A % Dv) + L / 2 ^ e) ∧
    (Dv ≤ 2 * (A % Dv) + L / 2 ^ e →
      (2 * A + L / 2 ^ e) / Dv = 2 * (A / Dv) + 1 ∧
      (2 * A + L / 2 ^ e) % Dv = 2 * (A % Dv) + L / 2 ^ e - Dv) := by
  have hEF : 2 ^ e * 2 ^ (63 - e) = 2 ^ 63 := by rw [← pow_add]; congr 1; omega
  have hE2 : 2 ^ (e + 1) = 2 ^ e * 2 := pow_succ 2 e
  have hF2 : 2 ^ (64 - e) = 2 ^ (63 - e) * 2 := by rw [← pow_succ]; congr 1; omega
  have hEpos : 0 < 2 ^ e := by positivity
  have hFpos : 0 < 2 ^ (63 - e) := by positivity
  generalize hEg : 2 ^ e = E at *
  generalize hFg : 2 ^ (63 - e) = F at *
  have hAq : Dv * (A / Dv) + A % Dv = A := Nat.div_add_mod A Dv
  have hρ : A % Dv < Dv := Nat.mod_lt _ hD0
  have hq : A / Dv < F := by
    rw [Nat.div_lt_iff_lt_mul hD0]; rw [Nat.mul_comm] at hA; exact hA
  have hLβ : E * (L / E) + L % E = L := Nat.div_add_mod L E
  have hL' : L % E < E := Nat.mod_lt _ hEpos
  have hβ : L / E < 2 := by rw [Nat.div_lt_iff_lt_mul hEpos]; rw [hE2] at hL; rw [Nat.mul_comm]; exact hL
  generalize hqg : A / Dv = q at *
  generalize hρg : A % Dv = ρ at *
  generalize hβg : L / E = β at *
  generalize hL'g : L % E = L' at *
  have hR : L' * F + q < 2 ^ 63 := by
    have h1 : (L' + 1) * F ≤ E * F := Nat.mul_le_mul_right _ hL'
    rw [hEF] at h1
    nlinarith
  have hx : L * F + q = β * 2 ^ 63 + (L' * F + q) := by
    rw [← hLβ, ← hEF]; ring
  have hβ2 : β = 0 ∨ β = 1 := by omega
  have hDF : 2 * A + β < Dv * F * 2 := by
    have : A < Dv * F := hA
    omega
  refine ⟨?_, ?_, hβ, ?_, hR, by omega, ?_, ?_, ?_⟩
  · rw [hx]
    generalize hPg : L' * F + q = P at hR ⊢
    have h63 : (2 : Nat) ^ 63 + 2 ^ 63 = 2 ^ 64 := by norm_num
    rcases hβ2 with h | h <;> subst h
    · rw [Nat.zero_mul, Nat.zero_add]; exact lt_trans hR (by norm_num)
    · rw [Nat.one_mul, ← h63]; exact Nat.add_lt_add_left hR _
  · rw [hx]
    generalize hPg : L' * F + q = P at hR ⊢
    rcases hβ2 with h | h <;> subst h
    · rw [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt hR]
    · rw [Nat.one_mul, Nat.add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hR]
  · rw [hx]
    generalize hPg : L' * F + q = P at hR ⊢
    rcases hβ2 with h | h <;> subst h
    · rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    · rw [show (1 * 2 ^ 63 + P) * 2 = P * 2 + 2 ^ 64 by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        Nat.mul_comm]
  · rw [hF2, ← Nat.mul_assoc]; exact hDF
  · intro hlt
    have hA' : 2 * A + β = (2 * ρ + β) + Dv * (2 * q) := by rw [← hAq]; ring
    rw [hA', Nat.add_mul_div_left _ _ hD0, Nat.div_eq_of_lt hlt, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt]
    exact ⟨by ring, rfl⟩
  · intro hge
    have hlt : 2 * ρ + β - Dv < Dv := by omega
    have hA' : 2 * A + β = (2 * ρ + β - Dv) + Dv * (2 * q + 1) := by
      rw [← hAq]; zify [hge]; ring
    rw [hA', Nat.add_mul_div_left _ _ hD0, Nat.div_eq_of_lt hlt, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt]
    exact ⟨by ring, rfl⟩

/-- The division's start: `A = Q / 2^64 = qh`, `L = ql`. -/
theorem divInv_init {Dv qh ql : Nat} (hql : ql < 2 ^ 64) (hqh : qh < Dv) :
    ql < 2 ^ (63 + 1) ∧ qh < Dv * 2 ^ (63 - 63) ∧ qh * 2 ^ (63 + 1) + ql = qh * 2 ^ 64 + ql ∧
      ql * 2 ^ (63 - 63) + qh / Dv = ql ∧ qh % Dv = qh := by
  refine ⟨by simpa using hql, by simpa using hqh, by norm_num, ?_, Nat.mod_eq_of_lt hqh⟩
  rw [Nat.div_eq_of_lt hqh]; simp

/-! ### Blocks of the loops -/

section blocks
variable {image : Image} {D : Word} (hcode : CodeAt image D CODE_dense_eval)
include hcode

/-- `bgeu a4, a5, dn_bs_done` (word 45). -/
theorem dn_S1 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 45)) (lo hi : Nat)
    (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64)
    (h14 : u.getReg .x14 = BitVec.ofNat 64 lo) (h15 : u.getReg .x15 = BitVec.ofNat 64 hi) :
    Steps image u 1 1
      (u.setPC (if hi ≤ lo then D + BitVec.ofNat 64 (4 * 59) else D + BitVec.ofNat 64 (4 * 46))) := by
  refine steps_pc_only dnSymS1 dnIndepS1 (dnCode hcode 45 1 (by decide)) u hpc rfl _ ?_
  simp only [dnSymS1.res]
  rw [E_eval_ite]
  exact pc_branch D _ _ _ (by simp [CmpOp.eval, E.eval, h14, h15, bv_ofNat_uge hlo hhi]) 45 59 46 _ _ rfl rfl

/-- `mid = (lo + hi) / 2`, the high word of `H[mid]`, `bltu t4, t5, dn_bs_lt` (words 46 to 51). -/
theorem dn_S2 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 46))
    (SB lo hi rh Hh : Nat) (hmem : SB + 16 * ((lo + hi) / 2) + 16 ≤ 2 ^ 24) (hal : SB % 8 = 0)
    (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) (hrh : rh < 2 ^ 64) (hHh : Hh < 2 ^ 64)
    (h13 : u.getReg .x13 = BitVec.ofNat 64 SB) (h14 : u.getReg .x14 = BitVec.ofNat 64 lo)
    (h15 : u.getReg .x15 = BitVec.ofNat 64 hi) (h29 : u.getReg .x29 = BitVec.ofNat 64 rh)
    (hm : ∀ a : Word, a.toNat = SB + 16 * ((lo + hi) / 2) + 8 → u.getMem a = BitVec.ofNat 64 Hh) :
    ∃ v, Steps image u 6 6 v ∧
      v.pc = (if rh < Hh then D + BitVec.ofNat 64 (4 * 57) else D + BitVec.ofNat 64 (4 * 52)) ∧
      v.getReg .x6 = BitVec.ofNat 64 ((lo + hi) / 2) ∧
      v.getReg .x7 = BitVec.ofNat 64 (SB + 16 * ((lo + hi) / 2)) ∧
      v.getReg .x30 = BitVec.ofNat 64 Hh ∧
      RegsPreserved [.x6, .x7, .x30] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hobl : dnSymS2.res.obligs u := by
    simp only [Result.obligs, dnSymS2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      h13, h14, h15, sh_1, sh_3, sh_4, sh_7, sh_32, sh_61, sh_63]
    apply accessValid_of_nat <;>
      simp only [MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
        BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] <;> omega
  have hst := symRun_reloc dnSymS2 dnIndepS2 (dnCode hcode 46 6 (by decide)) u hpc hobl
  set v := dnSymS2.res.st.toState u (dnSymS2.res.pc.eval u + ((D + BitVec.ofNat 64 (4 * 46)) - 0x1000#64))
    with hv
  have h30 : v.getReg .x30 = BitVec.ofNat 64 Hh := by
    rw [hv]
    simp only [SymState.toState_getReg, dnSymS2.res, RegFile.get, E.eval, BinOp.eval, h13, h14, h15, sh_1, sh_3, sh_4, sh_7, sh_32, sh_61, sh_63]
    exact hm _ (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
        Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      omega)
  have h30raw := h30
  rw [hv] at h30raw
  simp only [SymState.toState_getReg, dnSymS2.res, RegFile.get, E.eval] at h30raw
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, h30, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · rw [hv]
    simp only [SymState.toState_pc, dnSymS2.res]
    rw [E_eval_ite]
    refine pc_branch D _ _ _ ?_ 46 57 52 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval]
    rw [h30raw, h29, bv_ofNat_ult hrh hHh, decide_eq_true_eq]
  · rw [hv]
    simp only [SymState.toState_getReg, dnSymS2.res, RegFile.get, E.eval, BinOp.eval, h14, h15, sh_1, sh_3, sh_4, sh_7, sh_32, sh_61, sh_63]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  · rw [hv]
    simp only [SymState.toState_getReg, dnSymS2.res, RegFile.get, E.eval, BinOp.eval, h13, h14, h15, sh_1, sh_3, sh_4, sh_7, sh_32, sh_61, sh_63]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega

/-- `bne t4, t5, dn_bs_ge` (word 52). -/
theorem dn_S3 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 52)) (rh Hh : Nat)
    (hrh : rh < 2 ^ 64) (hHh : Hh < 2 ^ 64)
    (h29 : u.getReg .x29 = BitVec.ofNat 64 rh) (h30 : u.getReg .x30 = BitVec.ofNat 64 Hh) :
    Steps image u 1 1
      (u.setPC (if rh = Hh then D + BitVec.ofNat 64 (4 * 53) else D + BitVec.ofNat 64 (4 * 55))) := by
  refine steps_pc_only dnSymS3 dnIndepS3 (dnCode hcode 52 1 (by decide)) u hpc rfl _ ?_
  simp only [dnSymS3.res]
  rw [E_eval_ite, pc_branch D _ _ (¬ rh = Hh) (by simp [CmpOp.eval, E.eval, h29, h30, bv_ofNat_bne hrh hHh])
    52 55 53 _ _ rfl rfl, ite_not]

/-- The low word of `H[mid]`, `bltu t3, t5, dn_bs_lt` (words 53, 54). -/
theorem dn_S4 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 53)) (A7 rl Hl : Nat)
    (hA7 : A7 + 8 ≤ 2 ^ 24) (hal : A7 % 8 = 0) (hrl : rl < 2 ^ 64) (hHl : Hl < 2 ^ 64)
    (h7 : u.getReg .x7 = BitVec.ofNat 64 A7) (h28 : u.getReg .x28 = BitVec.ofNat 64 rl)
    (hm : u.getMem (BitVec.ofNat 64 A7) = BitVec.ofNat 64 Hl) :
    ∃ v, Steps image u 2 2 v ∧
      v.pc = (if rl < Hl then D + BitVec.ofNat 64 (4 * 57) else D + BitVec.ofNat 64 (4 * 55)) ∧
      v.getReg .x30 = BitVec.ofNat 64 Hl ∧
      RegsPreserved [.x30] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hobl : dnSymS4.res.obligs u := by
    simp only [Result.obligs, dnSymS4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h7, BitVec.add_zero]
    apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega
  have hst := symRun_reloc dnSymS4 dnIndepS4 (dnCode hcode 53 2 (by decide)) u hpc hobl
  set v := dnSymS4.res.st.toState u (dnSymS4.res.pc.eval u + ((D + BitVec.ofNat 64 (4 * 53)) - 0x1000#64))
    with hv
  have h30 : v.getReg .x30 = BitVec.ofNat 64 Hl := by
    rw [hv]
    simp only [SymState.toState_getReg, dnSymS4.res, RegFile.get, E.eval, h7, BitVec.add_zero, hm]
  have h30raw := h30
  rw [hv] at h30raw
  simp only [SymState.toState_getReg, dnSymS4.res, RegFile.get, E.eval] at h30raw
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, h30, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  rw [hv]
  simp only [SymState.toState_pc, dnSymS4.res]
  rw [E_eval_ite]
  refine pc_branch D _ _ _ ?_ 53 57 55 _ _ rfl rfl
  simp only [CmpOp.eval, E.eval]
  rw [h30raw, h28, bv_ofNat_ult hrl hHl, decide_eq_true_eq]

/-- `lo = mid + 1` and back to `dn_bs` (words 55, 56). -/
theorem dn_S5 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 55)) (mid : Nat)
    (hmid : mid + 1 < 2 ^ 64) (h6 : u.getReg .x6 = BitVec.ofNat 64 mid) :
    ∃ v, Steps image u 2 2 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 45) ∧
      v.getReg .x14 = BitVec.ofNat 64 (mid + 1) ∧
      RegsPreserved [.x14] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dnSymS5 dnIndepS5 (dnCode hcode 55 2 (by decide)) u hpc
    (by simp [Result.obligs, dnSymS5.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dnSymS5.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymS5.res, RegFile.get, E.eval, BinOp.eval, h6]
    rw [bv_ofNat_add]

/-- `hi = mid` and back to `dn_bs` (words 57, 58). -/
theorem dn_S6 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 57)) (mid : Nat)
    (h6 : u.getReg .x6 = BitVec.ofNat 64 mid) :
    ∃ v, Steps image u 2 2 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 45) ∧
      v.getReg .x15 = BitVec.ofNat 64 mid ∧
      RegsPreserved [.x15] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dnSymS6 dnIndepS6 (dnCode hcode 57 2 (by decide)) u hpc
    (by simp [Result.obligs, dnSymS6.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dnSymS6.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymS6.res, RegFile.get, E.eval, h6]

/-- One division round's first part: shift the pair left, compare (words 83 to 87). -/
theorem dn_D1 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 83)) (x y Dv : Nat)
    (hx : x < 2 ^ 64) (hy : 2 * y + 1 < 2 ^ 64) (hDv : Dv < 2 ^ 64)
    (h28 : u.getReg .x28 = BitVec.ofNat 64 x) (h29 : u.getReg .x29 = BitVec.ofNat 64 y)
    (h30 : u.getReg .x30 = BitVec.ofNat 64 Dv) :
    ∃ v, Steps image u 5 5 v ∧
      v.pc = (if 2 * y + x / 2 ^ 63 < Dv then D + BitVec.ofNat 64 (4 * 90)
        else D + BitVec.ofNat 64 (4 * 88)) ∧
      v.getReg .x28 = BitVec.ofNat 64 (x * 2 % 2 ^ 64) ∧
      v.getReg .x29 = BitVec.ofNat 64 (2 * y + x / 2 ^ 63) ∧
      v.getReg .x30 = BitVec.ofNat 64 Dv ∧
      RegsPreserved [.x28, .x29, .x31] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hbit : x / 2 ^ 63 < 2 := by omega
  have hst := symRun_reloc dnSymD1 dnIndepD1 (dnCode hcode 83 5 (by decide)) u hpc
    (by simp [Result.obligs, dnSymD1.res, Oblig.all])
  set v := dnSymD1.res.st.toState u (dnSymD1.res.pc.eval u + ((D + BitVec.ofNat 64 (4 * 83)) - 0x1000#64))
    with hv
  have hreg : RegsPreserved [.x28, .x29, .x31] u v := SymState.regsPreserved (by decide) u _
  have v29 : v.getReg .x29 = BitVec.ofNat 64 (2 * y + x / 2 ^ 63) := by
    rw [hv]
    simp only [SymState.toState_getReg, dnSymD1.res, RegFile.get, E.eval, BinOp.eval, h28, h29, sh_1, sh_3, sh_4, sh_7, sh_32, sh_61, sh_63]
    rw [bv_ofNat_shl y 1 (by decide) (by simp only [pow_one]; omega), bv_ofNat_shr x 63 hx, pow_one,
      Nat.mul_comm y 2]
    exact bv_or_bit y (x / 2 ^ 63) hbit (by omega)
  have v30 : v.getReg .x30 = BitVec.ofNat 64 Dv := by rw [hreg .x30 (by decide), h30]
  have v29raw := v29
  rw [hv] at v29raw
  simp only [SymState.toState_getReg, dnSymD1.res, RegFile.get, E.eval] at v29raw
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, v29, v30, hreg, SymState.memEq_of_nil rfl u _⟩
  · rw [hv]
    simp only [SymState.toState_pc, dnSymD1.res]
    rw [E_eval_ite]
    refine pc_branch D _ _ _ ?_ 83 90 88 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval]
    rw [v29raw, h30, bv_ofNat_ult (by omega) hDv, decide_eq_true_eq]
  · rw [hv]
    simp only [SymState.toState_getReg, dnSymD1.res, RegFile.get, E.eval, BinOp.eval, h28, sh_1, sh_3, sh_4, sh_7, sh_32, sh_61, sh_63]
    rw [bv_ofNat_shl_mod x 1 hx, pow_one]

/-- The round's subtraction (words 88, 89). -/
theorem dn_D2 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 88)) (z y Dv : Nat)
    (hz : 2 * z + 1 < 2 ^ 64) (hy : y < 2 ^ 64) (hDy : Dv ≤ y)
    (h28 : u.getReg .x28 = BitVec.ofNat 64 (2 * z)) (h29 : u.getReg .x29 = BitVec.ofNat 64 y)
    (h30 : u.getReg .x30 = BitVec.ofNat 64 Dv) :
    ∃ v, Steps image u 2 2 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 90) ∧
      v.getReg .x28 = BitVec.ofNat 64 (2 * z + 1) ∧ v.getReg .x29 = BitVec.ofNat 64 (y - Dv) ∧
      RegsPreserved [.x28, .x29] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dnSymD2 dnIndepD2 (dnCode hcode 88 2 (by decide)) u hpc
    (by simp [Result.obligs, dnSymD2.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dnSymD2.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymD2.res, RegFile.get, E.eval, BinOp.eval, h28]
    exact bv_or_bit z 1 (by decide) hz
  · simp only [SymState.toState_getReg, dnSymD2.res, RegFile.get, E.eval, BinOp.eval, h29, h30]
    exact bv_ofNat_sub hDy hy

/-- The round counter (words 90, 91). -/
theorem dn_D3 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 90)) (e : Nat)
    (he : e + 1 < 2 ^ 64) (h6 : u.getReg .x6 = BitVec.ofNat 64 (e + 1)) :
    ∃ v, Steps image u 2 2 v ∧
      v.pc = (if e = 0 then D + BitVec.ofNat 64 (4 * 92) else D + BitVec.ofNat 64 (4 * 83)) ∧
      v.getReg .x6 = BitVec.ofNat 64 e ∧
      RegsPreserved [.x6] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dnSymD3 dnIndepD3 (dnCode hcode 90 2 (by decide)) u hpc
    (by simp [Result.obligs, dnSymD3.res, Oblig.all])
  set v := dnSymD3.res.st.toState u (dnSymD3.res.pc.eval u + ((D + BitVec.ofNat 64 (4 * 90)) - 0x1000#64))
    with hv
  have v6 : v.getReg .x6 = BitVec.ofNat 64 e := by
    rw [hv]
    simp only [SymState.toState_getReg, dnSymD3.res, RegFile.get, E.eval, BinOp.eval, h6]
    exact bv_add_neg_one he
  have v6raw := v6
  rw [hv] at v6raw
  simp only [SymState.toState_getReg, dnSymD3.res, RegFile.get, E.eval] at v6raw
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, v6, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  rw [hv]
  simp only [SymState.toState_pc, dnSymD3.res]
  rw [E_eval_ite, pc_branch D _ _ (¬ e = 0) ?_ 90 83 92 _ _ rfl rfl, ite_not]
  simp only [CmpOp.eval, E.eval]
  rw [v6raw, bv_ofNat_bne (a := e) (b := 0) (by omega) (by decide)]
  simp

/-- Entry of a half: row `n - 1` of the counts (words 109 to 111; one `mul`). -/
theorem dn_H0 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 109)) (n CB ST : Nat)
    (hn : 1 ≤ n) (hn64 : n < 2 ^ 64) (hrow : CB + (n - 1) * ST < 2 ^ 64)
    (h15 : u.getReg .x15 = BitVec.ofNat 64 n) (h5 : u.getReg .x5 = BitVec.ofNat 64 CB)
    (h7 : u.getReg .x7 = BitVec.ofNat 64 ST) :
    ∃ v, Steps image u 3 6 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 112) ∧
      v.getReg .x15 = BitVec.ofNat 64 (n - 1) ∧ v.getReg .x6 = BitVec.ofNat 64 (CB + (n - 1) * ST) ∧
      RegsPreserved [.x6, .x15] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dnSymH0 dnIndepH0 (dnCode hcode 109 3 (by decide)) u hpc
    (by simp [Result.obligs, dnSymH0.res, Oblig.all])
  have hm1 : BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
    have := bv_add_neg_one (n := n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at this
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dnSymH0.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymH0.res, RegFile.get, E.eval, BinOp.eval, h15, hm1]
  · simp only [SymState.toState_getReg, dnSymH0.res, RegFile.get, E.eval, BinOp.eval, h15, h5, h7, hm1,
      bv_ofNat_mul, bv_ofNat_add]

/-- `beq a5, zero, dn_last` (word 112). -/
theorem dn_P1 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 112)) (m : Nat)
    (hm : m < 2 ^ 64) (h15 : u.getReg .x15 = BitVec.ofNat 64 m) :
    Steps image u 1 1
      (u.setPC (if m = 0 then D + BitVec.ofNat 64 (4 * 128) else D + BitVec.ofNat 64 (4 * 113))) := by
  refine steps_pc_only dnSymP1 dnIndepP1 (dnCode hcode 112 1 (by decide)) u hpc rfl _ ?_
  simp only [dnSymP1.res]
  rw [E_eval_ite]
  refine pc_branch D _ _ _ ?_ 112 128 113 _ _ rfl rfl
  simp only [CmpOp.eval, E.eval]
  rw [h15, bv_ofNat_beq (a := m) (b := 0) hm (by decide), decide_eq_true_eq]

/-- The virtual probe pointer and the digit `0` (words 113 to 115). -/
theorem dn_P2 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 113)) (R t : Nat)
    (hR : R + 8 * t < 2 ^ 64) (ht : t < 2 ^ 61)
    (h6 : u.getReg .x6 = BitVec.ofNat 64 R) (h14 : u.getReg .x14 = BitVec.ofNat 64 t) :
    ∃ v, Steps image u 3 3 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 116) ∧
      v.getReg .x29 = BitVec.ofNat 64 (R + 8 * t) ∧ v.getReg .x30 = BitVec.ofNat 64 0 ∧
      RegsPreserved [.x29, .x30] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dnSymP2 dnIndepP2 (dnCode hcode 113 3 (by decide)) u hpc
    (by simp [Result.obligs, dnSymP2.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dnSymP2.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymP2.res, RegFile.get, E.eval, BinOp.eval, h6, h14, sh_1, sh_3, sh_4, sh_7, sh_32, sh_61, sh_63]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  · (simp only [SymState.toState_getReg, dnSymP2.res, RegFile.get, E.eval]) <;> rfl

end blocks

/-! ### Folded count reads -/

private abbrev fw (n : Nat) : Word := BitVec.ofNat 64 n
private abbrev fpc (D : Word) (k : Nat) : Word := D + BitVec.ofNat 64 (4 * k)

private structure ReadCell (s : MachineState) (p v : Word) : Prop where
  valid : accessValid p 8 = true
  read : s.getMem p = v

private theorem ReadCell.after {s t : MachineState} {p v : Word} (h : ReadCell s p v)
    (hm : ∀ a, t.getMem a = s.getMem a) : ReadCell t p v :=
  ⟨h.valid, (hm p).trans h.read⟩

private theorem readCell_nat {s : MachineState} {p n : Nat} (hp : p + 8 ≤ 2 ^ 24)
    (ha : p % 8 = 0) (hm : s.getMem (fw p) = fw n) : ReadCell s (fw p) (fw n) := by
  have hv : (fw p).toNat = p := bv_ofNat_toNat_of_lt (by omega)
  exact ⟨accessValid_of_nat _ _ (by rw [hv]; exact hp) (by rw [hv]; exact ha), hm⟩

private theorem fw_subOff {v k : Nat} (hk : k ≤ v) (hv : v < 2 ^ 64) :
    fw v + -(fw k) = fw (v - k) := by
  rw [← BitVec.sub_eq_add_neg]
  exact bv_ofNat_sub hk hv

/-- The words and comparisons seen by the two readers for this virtual column. -/
private structure FoldRead (s : MachineState) (v z j n : Nat) : Prop where
  last : ReadCell s (fw v + 0xffffffffffffffe0#64) (fw (v + 8 * z))
  mid : ReadCell s (fw v + 0xffffffffffffffe8#64) (fw (v + 8 * (z / 2)))
  past : (fw (v + 8 * z)).ult (fw (v + 8 * j)) = decide (z < j)
  right : (fw (v + 8 * (z / 2))).ult (fw (v + 8 * j)) = decide (z / 2 < j)
  zero : z < j → n = 0
  direct : j ≤ z / 2 → ∃ bias : Word,
    ReadCell s (fw v + 0xfffffffffffffff0#64) bias ∧ ReadCell s (bias + fw (v + 8 * j)) (fw n)
  mirror : z / 2 < j → j ≤ z → ∃ bias : Word,
    ReadCell s (fw v + 0xfffffffffffffff8#64) bias ∧ ReadCell s (bias - fw (v + 8 * j)) (fw n)

private theorem foldRead_of_dense {s : MachineState} (hd : DenseAt s) (l : Fin 4) (i j : Nat)
    (h1 : 1 ≤ i) (hi : i ≤ denseB l) (hj : j ≤ denseU l) :
    FoldRead s (foldV l i) (foldSupport l i) j (cnt (htW l) i j) := by
  let v := foldV l i
  let z := foldSupport l i
  let r := foldRowAddr l i
  have ev : v = denseCountBase l + i * 32 := by simp only [v, foldV, foldBase_eq]
  have er : r = denseCountBase l + (32 * denseB l + 8 * foldWords l (i - 1)) := by
    simp only [r, foldRowAddr, foldRowOff, foldBase_eq]
  have hhi : DENSE_HI ≤ 2 ^ 24 := by decide
  have hal : denseCountBase l % 8 = 0 := by fin_cases l <;> decide
  have hz : z ≤ 1024 := (Nat.mul_le_mul_right (htW l - 1) hi).trans
    (show denseB l * (htW l - 1) ≤ 1024 by fin_cases l <;> decide)
  have hu : denseU l < 1024 := by fin_cases l <;> decide
  have hrb := (countAddr_bounds l (j := 0) h1 hi (by unfold foldCols; omega)).2
  change r + 8 * 0 + 8 ≤ DENSE_HI at hrb
  have hvr : v ≤ r := by omega
  have v64 : v < 2 ^ 64 := by omega
  have desc (f : Nat) (hf : f < 4) :
      ReadCell s (fw (denseCountBase l + (32 * (i - 1) + 8 * f))) (fw (foldField l i f)) :=
    readCell_nat (by have := (descAddr_bounds l h1 hi hf).2; omega) (by omega) (((hd l).1 i h1 hi).1 f hf)
  have field (f delta : Nat) (hf : f < 4) (hdiff : delta + 8 * f = 32) :
      ReadCell s (fw v + -(fw delta)) (fw (foldField l i f)) := by
    rw [fw_subOff (k := delta) (by omega) v64,
      show v - delta = denseCountBase l + (32 * (i - 1) + 8 * f) by omega]
    exact desc f hf
  have payload (k : Nat) (hk : k ≤ z / 2) : ReadCell s (fw (r + 8 * k)) (fw (cnt (htW l) i k)) := by
    have hc : k < foldCols l i := Nat.lt_succ_of_le hk
    exact readCell_nat (by have := (countAddr_bounds l h1 hi hc).2; change r + 8 * k + 8 ≤ DENSE_HI at this; omega)
      (by omega) (((hd l).1 i h1 hi).2 k hc)
  refine ⟨field 0 32 (by decide) (by decide), field 1 24 (by decide) (by decide), ?_, ?_,
    fun h => cnt_eq_zero_of_lt h, ?_, ?_⟩
  · change (fw (v + 8 * z)).ult (fw (v + 8 * j)) = decide (z < j)
    rw [bv_ofNat_ult (a := v + 8 * z) (b := v + 8 * j) (by omega) (by omega)]
    simp only [show v + 8 * z < v + 8 * j ↔ z < j by omega]
  · change (fw (v + 8 * (z / 2))).ult (fw (v + 8 * j)) = decide (z / 2 < j)
    rw [bv_ofNat_ult (a := v + 8 * (z / 2)) (b := v + 8 * j) (by omega) (by omega)]
    simp only [show v + 8 * (z / 2) < v + 8 * j ↔ z / 2 < j by omega]
  · intro h
    refine ⟨fw (r - v), field 2 16 (by decide) (by decide), ?_⟩
    change ReadCell s (fw (r - v) + fw (v + 8 * j)) _
    rw [bv_ofNat_add, show r - v + (v + 8 * j) = r + 8 * j by omega]
    exact payload j h
  · intro h hs
    refine ⟨fw (r + v + 8 * z), field 3 8 (by decide) (by decide), ?_⟩
    change ReadCell s (fw (r + v + 8 * z) - fw (v + 8 * j)) _
    rw [bv_ofNat_sub (a := r + v + 8 * z) (b := v + 8 * j) (by omega) (by omega),
      show r + v + 8 * z - (v + 8 * j) = r + 8 * (z - j) by omega]
    have he : cnt (htW l) i j = cnt (htW l) i (z - j) := cnt_reflect _ _ _ hs
    rw [he]
    exact payload (z - j) (by omega)

private structure ReadPath (image : Image) (clob : List Reg) (s t : MachineState) (n : Nat) : Prop where
  steps : Steps image s n n t
  regs : RegsPreserved clob s t
  mem : ∀ a, t.getMem a = s.getMem a

private theorem ReadPath.join {image : Image} {c : List Reg} {s t u : MachineState} {n m : Nat}
    (a : ReadPath image c s t n) (b : ReadPath image c t u m) : ReadPath image c s u (n + m) :=
  ⟨a.steps.trans b.steps, a.regs.trans b.regs (fun _ h => h) (fun _ h => h),
    fun p => (b.mem p).trans (a.mem p)⟩

section blocks
variable {image : Image} {D : Word} (hcode : CodeAt image D CODE_dense_eval)
include hcode

private theorem readBJump (u : MachineState) (hpc : u.pc = fpc D 81) :
    ∃ t, ReadPath image [] u t 1 ∧
      t.pc = fpc D 131 := by
  have ho : dnSymB8b.res.obligs u := by
    exact trivial
  have run := symRun_reloc dnSymB8b dnIndepB8b (dnCode hcode 81 1 (by decide)) u hpc ho
  refine ⟨_, ⟨Steps.of_eq run rfl rfl, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩, ?_⟩
  · simp only [SymState.toState_pc, dnSymB8b.res, E.eval]
    exact bv_reloc_off D _ _ _ rfl

private theorem readQ1 (u : MachineState) (hpc : u.pc = fpc D 116) :
    ∃ t, ReadPath image [] u t 1 ∧
      t.pc = fpc D 143 := by
  have ho : dnSymQ1.res.obligs u := by
    exact trivial
  have run := symRun_reloc dnSymQ1 dnIndepQ1 (dnCode hcode 116 1 (by decide)) u hpc ho
  refine ⟨_, ⟨Steps.of_eq run rfl rfl, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩, ?_⟩
  · simp only [SymState.toState_pc, dnSymQ1.res, E.eval]
    exact bv_reloc_off D _ _ _ rfl

private theorem readBRow (u : MachineState) (hpc : u.pc = fpc D 131)
    (v j : Nat) (hj : j < 2 ^ 61) (hq : v + 8 * j < 2 ^ 64)
    (h6 : u.getReg .x6 = fw (v + 8 * j)) (h16 : u.getReg .x16 = fw j) :
    ∃ t, ReadPath image [.x31] u t 2 ∧
      t.pc = fpc D 133 ∧
      t.getReg .x31 = fw v := by
  have ho : dnSymBRow.res.obligs u := by
    exact trivial
  have run := symRun_reloc dnSymBRow (by decide) (dnCode hcode 131 2 (by decide)) u hpc ho
  refine ⟨_, ⟨Steps.of_eq run rfl rfl, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩, ?_, ?_⟩
  · simp only [SymState.toState_pc, dnSymBRow.res, E.eval]
    exact bv_reloc_off D _ _ _ rfl
  · have shift : fw j <<< (3 : Nat) = fw (8 * j) := by
      rw [bv_ofNat_shl j 3 (by decide) (by omega), show j * 2 ^ 3 = 8 * j by omega]
    simp only [SymState.toState_getReg, dnSymBRow.res, RegFile.get, E.eval, BinOp.eval,
      h6, h16, sh_3, shift, bv_ofNat_sub (by omega : 8 * j ≤ v + 8 * j) hq, Nat.add_sub_cancel]

private theorem readPTop (u : MachineState) (hpc : u.pc = fpc D 143)
    (v q limit : Word) (P : Prop) [Decidable P]
    (hv : u.getReg .x6 = v) (hq : u.getReg .x29 = q)
    (hc : ReadCell u (v + 0xffffffffffffffe0#64) limit) (hb : limit.ult q = decide P) :
    ∃ t, ReadPath image [.x31] u t 2 ∧
      t.pc = (if P then fpc D 155 else fpc D 145) := by
  have ho : dnSymPTop.res.obligs u := by
    simp only [Result.obligs, dnSymPTop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hv, hc.valid]
  have run := symRun_reloc dnSymPTop (by decide) (dnCode hcode 143 2 (by decide)) u hpc ho
  refine ⟨_, ⟨Steps.of_eq run rfl rfl, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩, ?_⟩
  · simp only [SymState.toState_pc, dnSymPTop.res]
    rw [E_eval_ite]
    refine pc_branch D _ _ _ ?_ 143 155 145 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, hv, hq, hc.read, hb, decide_eq_true_eq]

private theorem readPMid (u : MachineState) (hpc : u.pc = fpc D 145)
    (v q limit : Word) (P : Prop) [Decidable P]
    (hv : u.getReg .x6 = v) (hq : u.getReg .x29 = q)
    (hc : ReadCell u (v + 0xffffffffffffffe8#64) limit) (hb : limit.ult q = decide P) :
    ∃ t, ReadPath image [.x31] u t 2 ∧
      t.pc = (if P then fpc D 151 else fpc D 147) := by
  have ho : dnSymPMid.res.obligs u := by
    simp only [Result.obligs, dnSymPMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hv, hc.valid]
  have run := symRun_reloc dnSymPMid (by decide) (dnCode hcode 145 2 (by decide)) u hpc ho
  refine ⟨_, ⟨Steps.of_eq run rfl rfl, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩, ?_⟩
  · simp only [SymState.toState_pc, dnSymPMid.res]
    rw [E_eval_ite]
    refine pc_branch D _ _ _ ?_ 145 151 147 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, hv, hq, hc.read, hb, decide_eq_true_eq]

private theorem readBMid (u : MachineState) (hpc : u.pc = fpc D 133)
    (v q limit : Word) (P : Prop) [Decidable P]
    (hv : u.getReg .x31 = v) (hq : u.getReg .x6 = q)
    (hc : ReadCell u (v + 0xffffffffffffffe8#64) limit) (hb : limit.ult q = decide P) :
    ∃ t, ReadPath image [.x30] u t 2 ∧
      t.pc = (if P then fpc D 139 else fpc D 135) := by
  have ho : dnSymBMid.res.obligs u := by
    simp only [Result.obligs, dnSymBMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hv, hc.valid]
  have run := symRun_reloc dnSymBMid (by decide) (dnCode hcode 133 2 (by decide)) u hpc ho
  refine ⟨_, ⟨Steps.of_eq run rfl rfl, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩, ?_⟩
  · simp only [SymState.toState_pc, dnSymBMid.res]
    rw [E_eval_ite]
    refine pc_branch D _ _ _ ?_ 133 139 135 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, hv, hq, hc.read, hb, decide_eq_true_eq]

private theorem readPDirect (u : MachineState) (hpc : u.pc = fpc D 147)
    (v q bias n : Word)
    (hv : u.getReg .x6 = v) (hq : u.getReg .x29 = q)
    (hc : ReadCell u (v + 0xfffffffffffffff0#64) bias) (hp : ReadCell u (bias + q) n) :
    ∃ t, ReadPath image [.x31] u t 4 ∧
      t.pc = fpc D 117 ∧
      t.getReg .x31 = n := by
  have ho : dnSymPDirect.res.obligs u := by
    simp only [Result.obligs, dnSymPDirect.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, BitVec.add_zero, hv, hq, hc.read, hc.valid, hp.valid, and_self]
  have run := symRun_reloc dnSymPDirect (by decide) (dnCode hcode 147 4 (by decide)) u hpc ho
  refine ⟨_, ⟨Steps.of_eq run rfl rfl, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩, ?_, ?_⟩
  · simp only [SymState.toState_pc, dnSymPDirect.res, E.eval]
    exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymPDirect.res, RegFile.get, E.eval,
      BinOp.eval, BitVec.add_zero, hv, hq, hc.read, hp.read]

private theorem readPMirror (u : MachineState) (hpc : u.pc = fpc D 151)
    (v q bias n : Word)
    (hv : u.getReg .x6 = v) (hq : u.getReg .x29 = q)
    (hc : ReadCell u (v + 0xfffffffffffffff8#64) bias) (hp : ReadCell u (bias - q) n) :
    ∃ t, ReadPath image [.x31] u t 4 ∧
      t.pc = fpc D 117 ∧
      t.getReg .x31 = n := by
  have ho : dnSymPMirror.res.obligs u := by
    simp only [Result.obligs, dnSymPMirror.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, BitVec.add_zero, hv, hq, hc.read, hc.valid, hp.valid, and_self]
  have run := symRun_reloc dnSymPMirror (by decide) (dnCode hcode 151 4 (by decide)) u hpc ho
  refine ⟨_, ⟨Steps.of_eq run rfl rfl, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩, ?_, ?_⟩
  · simp only [SymState.toState_pc, dnSymPMirror.res, E.eval]
    exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymPMirror.res, RegFile.get, E.eval,
      BinOp.eval, BitVec.add_zero, hv, hq, hc.read, hp.read]

private theorem readBDirect (u : MachineState) (hpc : u.pc = fpc D 135)
    (v q bias n : Word)
    (hv : u.getReg .x31 = v) (hq : u.getReg .x6 = q)
    (hc : ReadCell u (v + 0xfffffffffffffff0#64) bias) (hp : ReadCell u (bias + q) n) :
    ∃ t, ReadPath image [.x30] u t 4 ∧
      t.pc = fpc D 82 ∧
      t.getReg .x30 = n := by
  have ho : dnSymBDirect.res.obligs u := by
    simp only [Result.obligs, dnSymBDirect.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, BitVec.add_zero, hv, hq, hc.read, hc.valid, hp.valid, and_self]
  have run := symRun_reloc dnSymBDirect (by decide) (dnCode hcode 135 4 (by decide)) u hpc ho
  refine ⟨_, ⟨Steps.of_eq run rfl rfl, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩, ?_, ?_⟩
  · simp only [SymState.toState_pc, dnSymBDirect.res, E.eval]
    exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymBDirect.res, RegFile.get, E.eval,
      BinOp.eval, BitVec.add_zero, hv, hq, hc.read, hp.read]

private theorem readBMirror (u : MachineState) (hpc : u.pc = fpc D 139)
    (v q bias n : Word)
    (hv : u.getReg .x31 = v) (hq : u.getReg .x6 = q)
    (hc : ReadCell u (v + 0xfffffffffffffff8#64) bias) (hp : ReadCell u (bias - q) n) :
    ∃ t, ReadPath image [.x30] u t 4 ∧
      t.pc = fpc D 82 ∧
      t.getReg .x30 = n := by
  have ho : dnSymBMirror.res.obligs u := by
    simp only [Result.obligs, dnSymBMirror.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, BitVec.add_zero, hv, hq, hc.read, hc.valid, hp.valid, and_self]
  have run := symRun_reloc dnSymBMirror (by decide) (dnCode hcode 139 4 (by decide)) u hpc ho
  refine ⟨_, ⟨Steps.of_eq run rfl rfl, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩, ?_, ?_⟩
  · simp only [SymState.toState_pc, dnSymBMirror.res, E.eval]
    exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymBMirror.res, RegFile.get, E.eval,
      BinOp.eval, BitVec.add_zero, hv, hq, hc.read, hp.read]

private theorem readPZero (u : MachineState) (hpc : u.pc = fpc D 155) :
    ∃ t, ReadPath image [.x31] u t 2 ∧
      t.pc = fpc D 117 ∧
      t.getReg .x31 = 0#64 := by
  have ho : dnSymPZero.res.obligs u := by
    exact trivial
  have run := symRun_reloc dnSymPZero (by decide) (dnCode hcode 155 2 (by decide)) u hpc ho
  refine ⟨_, ⟨Steps.of_eq run rfl rfl, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩, ?_, ?_⟩
  · simp only [SymState.toState_pc, dnSymPZero.res, E.eval]
    exact bv_reloc_off D _ _ _ rfl
  · (simp only [SymState.toState_getReg, dnSymPZero.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]) <;> rfl

private theorem readBInit (u : MachineState) (hpc : u.pc = fpc D 82) :
    ∃ t, ReadPath image [.x6] u t 1 ∧
      t.pc = fpc D 83 ∧
      t.getReg .x6 = 64#64 := by
  have ho : dnSymBInit.res.obligs u := by
    exact trivial
  have run := symRun_reloc dnSymBInit (by decide) (dnCode hcode 82 1 (by decide)) u hpc ho
  refine ⟨_, ⟨Steps.of_eq run rfl rfl, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩, ?_, ?_⟩
  · simp only [SymState.toState_pc, dnSymBInit.res, E.eval]
    exact bv_reloc_off D _ _ _ rfl
  · (simp only [SymState.toState_getReg, dnSymBInit.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]) <;> rfl

private theorem readTest (u : MachineState) (hpc : u.pc = fpc D 117)
    (r n : Nat) (hr : r < 2 ^ 64) (hn : n < 2 ^ 64)
    (h13 : u.getReg .x13 = fw r) (h31 : u.getReg .x31 = fw n) :
    ∃ t, ReadPath image [.x31] u t 1 ∧
      t.pc = (if r < n then fpc D 122 else fpc D 118) ∧
      t.getReg .x31 = fw n := by
  have ho : dnSymTest.res.obligs u := by
    exact trivial
  have run := symRun_reloc dnSymTest (by decide) (dnCode hcode 117 1 (by decide)) u hpc ho
  refine ⟨_, ⟨Steps.of_eq run rfl rfl, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩, ?_, ?_⟩
  · simp only [SymState.toState_pc, dnSymTest.res]
    rw [E_eval_ite]
    refine pc_branch D _ _ _ ?_ 117 122 118 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, h13, h31, bv_ofNat_ult hr hn, decide_eq_true_eq]
  · simp only [SymState.toState_getReg, dnSymTest.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, h13, h31, bv_ofNat_ult hr hn]

/-- One virtual probe and its rank comparison. The zero path costs six instructions,
and both supported paths cost ten. -/
theorem dn_Q1 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 116)) (l : Fin 4) (i j r : Nat)
    (h1 : 1 ≤ i) (hi : i ≤ denseB l) (hj : j ≤ denseU l) (hr : r < 2 ^ 64)
    (hd : DenseAt u) (h6 : u.getReg .x6 = BitVec.ofNat 64 (foldV l i))
    (h29 : u.getReg .x29 = BitVec.ofNat 64 (foldV l i + 8 * j)) (h13 : u.getReg .x13 = BitVec.ofNat 64 r) :
    ∃ v st, Steps image u st st v ∧ st ≤ 10 ∧
      v.pc = (if r < cnt (htW l) i j then D + BitVec.ofNat 64 (4 * 122) else D + BitVec.ofNat 64 (4 * 118)) ∧
      v.getReg .x31 = BitVec.ofNat 64 (cnt (htW l) i j) ∧
      RegsPreserved [.x31] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  let z := foldSupport l i
  let n := cnt (htW l) i j
  have h := foldRead_of_dense hd l i j h1 hi hj
  obtain ⟨s1, p1, pc1⟩ := readQ1 hcode u hpc
  obtain ⟨s2, p2, pc2⟩ := readPTop hcode s1 pc1 _ _ _ (z < j)
    ((p1.regs .x6 (by decide)).trans h6) ((p1.regs .x29 (by decide)).trans h29)
    (h.last.after p1.mem) h.past
  have p02 : ReadPath image [.x31] u s2 3 :=
    ⟨p1.steps.trans p2.steps, p1.regs.trans p2.regs (by decide) (by decide),
      fun a => (p2.mem a).trans (p1.mem a)⟩
  have toTest : ∃ s k, ReadPath image [.x31] u s k ∧ k ≤ 9 ∧ s.pc = fpc D 117 ∧ s.getReg .x31 = fw n := by
    by_cases hz : z < j
    · rw [if_pos hz] at pc2
      obtain ⟨t, p, pc, hn⟩ := readPZero hcode s2 pc2
      exact ⟨t, 5, p02.join p, by decide, pc, by rw [show n = 0 from h.zero hz]; exact hn⟩
    · rw [if_neg hz] at pc2
      obtain ⟨s3, p3, pc3⟩ := readPMid hcode s2 pc2 _ _ _ (z / 2 < j)
        ((p02.regs .x6 (by decide)).trans h6) ((p02.regs .x29 (by decide)).trans h29)
        (h.mid.after p02.mem) h.right
      have p03 := p02.join p3
      have hv := (p03.regs .x6 (by decide)).trans h6
      have hq := (p03.regs .x29 (by decide)).trans h29
      by_cases hm : z / 2 < j
      · rw [if_pos hm] at pc3
        obtain ⟨b, hb, hc⟩ := h.mirror hm (Nat.le_of_not_gt hz)
        obtain ⟨t, p, pc, hn⟩ := readPMirror hcode s3 pc3 _ _ b _ hv hq (hb.after p03.mem) (hc.after p03.mem)
        exact ⟨t, 9, p03.join p, by decide, pc, hn⟩
      · rw [if_neg hm] at pc3
        obtain ⟨b, hb, hc⟩ := h.direct (Nat.le_of_not_gt hm)
        obtain ⟨t, p, pc, hn⟩ := readPDirect hcode s3 pc3 _ _ b _ hv hq (hb.after p03.mem) (hc.after p03.mem)
        exact ⟨t, 9, p03.join p, by decide, pc, hn⟩
  obtain ⟨s, k, p, hk, pc, hn⟩ := toTest
  obtain ⟨t, pt, pct, hnt⟩ := readTest hcode s pc r n hr (cnt_lt_pow64 l hi j)
    ((p.regs .x13 (by decide)).trans h13) hn
  have pall := p.join pt
  exact ⟨t, k + 1, pall.steps, by omega, pct, hnt, pall.regs, pall.mem⟩

/-- A failed probe: subtract, next digit, previous column (words 118 to 121). -/
theorem dn_Q2 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 118)) (A r N d : Nat)
    (hA : A + 8 < 2 ^ 64) (hr : r < 2 ^ 64) (hNr : N ≤ r) (hd : d + 1 < 2 ^ 64)
    (h29 : u.getReg .x29 = BitVec.ofNat 64 (A + 8)) (h13 : u.getReg .x13 = BitVec.ofNat 64 r)
    (h31 : u.getReg .x31 = BitVec.ofNat 64 N) (h30 : u.getReg .x30 = BitVec.ofNat 64 d) :
    ∃ v, Steps image u 4 4 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 116) ∧
      v.getReg .x13 = BitVec.ofNat 64 (r - N) ∧ v.getReg .x30 = BitVec.ofNat 64 (d + 1) ∧
      v.getReg .x29 = BitVec.ofNat 64 A ∧
      RegsPreserved [.x13, .x29, .x30] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dnSymQ2 dnIndepQ2 (dnCode hcode 118 4 (by decide)) u hpc
    (by simp [Result.obligs, dnSymQ2.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dnSymQ2.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymQ2.res, RegFile.get, E.eval, BinOp.eval, h13, h31]
    exact bv_ofNat_sub hNr hr
  · simp only [SymState.toState_getReg, dnSymQ2.res, RegFile.get, E.eval, BinOp.eval, h30]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, dnSymQ2.res, RegFile.get, E.eval, BinOp.eval, h29]
    exact bv_ofNat_add_neg8 hA

/-- Store the digit, next position (words 122 to 127). -/
theorem dn_T (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 122)) (p d t R ST m : Nat)
    (hp : p + 8 ≤ 2 ^ 24) (hal : p % 8 = 0) (hdt : d ≤ t) (ht : t < 2 ^ 64) (hR : R + ST < 2 ^ 64)
    (hm : m + 1 < 2 ^ 64)
    (h17 : u.getReg .x17 = BitVec.ofNat 64 p) (h30 : u.getReg .x30 = BitVec.ofNat 64 d)
    (h14 : u.getReg .x14 = BitVec.ofNat 64 t) (h6 : u.getReg .x6 = BitVec.ofNat 64 (R + ST))
    (h7 : u.getReg .x7 = BitVec.ofNat 64 ST) (h15 : u.getReg .x15 = BitVec.ofNat 64 (m + 1)) :
    ∃ v, Steps image u 6 6 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 112) ∧
      v.getMem (BitVec.ofNat 64 p) = BitVec.ofNat 64 d ∧
      v.getReg .x17 = BitVec.ofNat 64 (p + 8) ∧ v.getReg .x14 = BitVec.ofNat 64 (t - d) ∧
      v.getReg .x6 = BitVec.ofNat 64 R ∧ v.getReg .x15 = BitVec.ofNat 64 m ∧
      RegsPreserved [.x6, .x14, .x15, .x17] u v ∧ MemEqOutside [(p, p + 8)] u v := by
  have hobl : dnSymT.res.obligs u := by
    simp only [Result.obligs, dnSymT.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h17, BitVec.add_zero]
    apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega
  have hst := symRun_reloc dnSymT dnIndepT (dnCode hcode 122 6 (by decide)) u hpc hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _, ?_⟩
  · simp only [SymState.toState_pc, dnSymT.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getMem, dnSymT.res, memEval, Addr.eval, E.eval, h17, BitVec.add_zero,
      ↓reduceIte, h30]
  · simp only [SymState.toState_getReg, dnSymT.res, RegFile.get, E.eval, BinOp.eval, h17]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, dnSymT.res, RegFile.get, E.eval, BinOp.eval, h14, h30]
    exact bv_ofNat_sub hdt ht
  · simp only [SymState.toState_getReg, dnSymT.res, RegFile.get, E.eval, BinOp.eval, h6, h7]
    rw [bv_ofNat_sub (by omega) hR, Nat.add_sub_cancel]
  · simp only [SymState.toState_getReg, dnSymT.res, RegFile.get, E.eval, BinOp.eval, h15]
    exact bv_add_neg_one hm
  · apply SymState.memEqOutside u _
    intro kv hkv a ha
    have h0 := ha (p, p + 8) (by simp)
    simp only [dnSymT.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq
    simp only [Addr.eval, E.eval, h17, BitVec.add_zero] at heq
    have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by omega)] at this
    omega

/-- The last digit of a half is its remaining sum; return through `t3` (words 128 to 130). -/
theorem dn_L (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 128)) (p t : Nat)
    (hp : p + 8 ≤ 2 ^ 24) (hal : p % 8 = 0)
    (h17 : u.getReg .x17 = BitVec.ofNat 64 p) (h14 : u.getReg .x14 = BitVec.ofNat 64 t) :
    ∃ v, Steps image u 3 3 v ∧ v.pc = u.getReg .x28 &&& ~~~1#64 ∧
      v.getMem (BitVec.ofNat 64 p) = BitVec.ofNat 64 t ∧
      v.getReg .x17 = BitVec.ofNat 64 (p + 8) ∧
      RegsPreserved [.x17] u v ∧ MemEqOutside [(p, p + 8)] u v := by
  have hobl : dnSymL.res.obligs u := by
    simp only [Result.obligs, dnSymL.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h17, BitVec.add_zero]
    apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega
  have hst := symRun_reloc dnSymL dnIndepL (dnCode hcode 128 2 (by decide)) u hpc hobl
  set v := dnSymL.res.st.toState u (dnSymL.res.pc.eval u + ((D + BitVec.ofNat 64 (4 * 128)) - 0x1000#64))
    with hv
  have hvpc : v.pc = D + BitVec.ofNat 64 (4 * 130) := by
    rw [hv]; simp only [SymState.toState_pc, dnSymL.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  have hreg : RegsPreserved [.x17] u v := SymState.regsPreserved (by decide) u _
  have hf : fetch image v = some (.base (.JALR .x0 .x28 0#12)) := by
    rw [CodeAt.fetch_at hcode 130 0x000e0067#32 rfl v hvpc]; rfl
  refine ⟨v.setPC (v.getReg .x28 &&& ~~~1#64), Steps.of_eq (hst.trans (Steps.of_jalr0 hf)) rfl rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · change v.getReg .x28 &&& ~~~1#64 = u.getReg .x28 &&& ~~~1#64
    rw [hreg .x28 (by decide)]
  · rw [MachineState.getMem_setPC, hv]
    simp only [SymState.toState_getMem, dnSymL.res, memEval, Addr.eval, E.eval, h17, BitVec.add_zero,
      ↓reduceIte, h14]
  · rw [MachineState.getReg_setPC, hv]
    simp only [SymState.toState_getReg, dnSymL.res, RegFile.get, E.eval, BinOp.eval, h17]
    rw [bv_ofNat_add]
  · exact fun r hr => by rw [MachineState.getReg_setPC, hreg r hr]
  · intro a ha
    rw [MachineState.getMem_setPC]
    refine (SymState.memEqOutside (ranges := [(p, p + 8)]) u _ ?_) a ha
    intro kv hkv a' ha'
    have h0 := ha' (p, p + 8) (by simp)
    simp only [dnSymL.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq
    simp only [Addr.eval, E.eval, h17, BitVec.add_zero] at heq
    have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by omega)] at this
    omega

end blocks

/-! ### Layer facts used by the loops (kernel decisions on layer constants only) -/

/-- The logical search length, including the implicit terminal prefix (362, 408, 462, 510). -/
def splitM (l : Fin 4) : Nat := splitHi l + 1 - splitLo l

theorem splitM_le (l : Fin 4) : splitM l ≤ 553 := by fin_cases l <;> decide

/-- The tables lie in `[0x10000, 2 ^ 24)`: above the work area, below the legacy bytes. -/
theorem dense_window : 0x10000 ≤ DENSE_LO ∧ DENSE_HI ≤ 2 ^ 24 := by
  obtain ⟨-, -, -, h4, -, -, -, h8⟩ := dense_layout_facts
  exact ⟨by decide, by omega⟩

theorem denseSplitBase_props (l : Fin 4) :
    denseSplitBase l % 8 = 0 ∧ denseSplitBase l + 16 * (splitM l - 1) ≤ 2 ^ 24 := by
  refine ⟨by fin_cases l <;> decide, ?_⟩
  have := denseSplit_end l
  have := dense_window.2
  unfold splitM
  omega

theorem denseCountBase_mod8 (l : Fin 4) : denseCountBase l % 8 = 0 := by fin_cases l <;> decide

theorem denseU_lt (l : Fin 4) : denseU l < 1024 := by fin_cases l <;> decide

theorem denseB_le (l : Fin 4) : denseB l ≤ 12 := by fin_cases l <;> decide

theorem htW_lt (l : Fin 4) : htW l < 2 ^ 63 := by fin_cases l <;> decide

theorem bv_ofNat_mod64 (n : Nat) : BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.mod_mod]

/-! ### The loops -/

section loops
variable {image : Image} {D : Word} (hcode : CodeAt image D CODE_dense_eval)
include hcode

/-- The search's exit when `lo = hi`. -/
theorem dn_bs_exit (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 45)) (lo : Nat)
    (hlo : lo < 2 ^ 64) (h14 : u.getReg .x14 = BitVec.ofNat 64 lo)
    (h15 : u.getReg .x15 = BitVec.ofNat 64 lo) :
    Steps image u 1 1 (u.setPC (D + BitVec.ofNat 64 (4 * 59))) := by
  have := dn_S1 hcode u hpc lo lo hlo hlo h14 h15
  rwa [if_pos le_rfl] at this

/-- **The binary search** over the split prefixes `H[k] = splitPrefix l (u₀ + k)`: from `lo ≤ hi` with every
prefix below `lo` at most `r` and `r < H[hi]`, it stops at the first `k` with `r < H[k]`, in at most
`12 j + 1` steps when `hi - lo < 2 ^ j`. -/
theorem dn_bs_loop (l : Fin 4) (r : Nat) (hr : r < 2 ^ 128) :
    ∀ (j lo hi : Nat) (u : MachineState), lo ≤ hi → hi < splitM l → hi - lo < 2 ^ j →
      (∀ k, k < lo → splitPrefix l (splitLo l + k) ≤ r) → r < splitPrefix l (splitLo l + hi) →
      DenseAt u → u.pc = D + BitVec.ofNat 64 (4 * 45) →
      u.getReg .x13 = BitVec.ofNat 64 (denseSplitBase l) →
      u.getReg .x14 = BitVec.ofNat 64 lo → u.getReg .x15 = BitVec.ofNat 64 hi →
      u.getReg .x28 = BitVec.ofNat 64 (r % 2 ^ 64) → u.getReg .x29 = BitVec.ofNat 64 (r / 2 ^ 64) →
      ∃ t k st, Steps image u st st t ∧ st ≤ 12 * j + 1 ∧
        t.pc = D + BitVec.ofNat 64 (4 * 59) ∧ t.getReg .x14 = BitVec.ofNat 64 k ∧ k ≤ hi ∧
        (∀ k', k' < k → splitPrefix l (splitLo l + k') ≤ r) ∧ r < splitPrefix l (splitLo l + k) ∧
        RegsPreserved [.x6, .x7, .x14, .x15, .x30] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hM := splitM_le l
  have hSB := denseSplitBase_props l
  have hrh : r / 2 ^ 64 < 2 ^ 64 := by omega
  have hrl : r % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  intro j
  induction j with
  | zero =>
    intro lo hi u hlh hhi hj hlo hrhi hd hpc h13 h14 h15 h28 h29
    have heq : lo = hi := by simp at hj; omega
    subst heq
    exact ⟨_, lo, 1, dn_bs_exit hcode u hpc lo (by omega) h14 h15, by omega, rfl,
      by rw [MachineState.getReg_setPC, h14], le_rfl, hlo, hrhi, setPC_regsPreserved _ _ _,
      fun a => MachineState.getMem_setPC⟩
  | succ j ih =>
    intro lo hi u hlh hhi hj hlo hrhi hd hpc h13 h14 h15 h28 h29
    by_cases hlh' : hi ≤ lo
    · have heq : lo = hi := by omega
      subst heq
      exact ⟨_, lo, 1, dn_bs_exit hcode u hpc lo (by omega) h14 h15, by omega, rfl,
        by rw [MachineState.getReg_setPC, h14], le_rfl, hlo, hrhi, setPC_regsPreserved _ _ _,
        fun a => MachineState.getMem_setPC⟩
    · have hS1 := dn_S1 hcode u hpc lo hi (by omega) (by omega) h14 h15
      rw [if_neg hlh'] at hS1
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      have hmid_lt : (lo + hi) / 2 < hi := by omega
      have hmid_ge : lo ≤ (lo + hi) / 2 := by omega
      have hdm := (hd l).2 (splitLo l + (lo + hi) / 2) (by omega) (by unfold splitM at hhi; omega)
      rw [show splitLo l + (lo + hi) / 2 - splitLo l = (lo + hi) / 2 by omega] at hdm
      obtain ⟨hHl_mem, hHh_mem⟩ := hdm
      have hH128 := splitPrefix_lt_pow128 l (splitLo l + (lo + hi) / 2)
      generalize hHg : splitPrefix l (splitLo l + (lo + hi) / 2) = H at hHl_mem hHh_mem hH128
      have hHh : H / 2 ^ 64 < 2 ^ 64 := by omega
      have hHl : H % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
      have hu1_13 : (u.setPC (D + BitVec.ofNat 64 (4 * 46))).getReg .x13 = BitVec.ofNat 64 (denseSplitBase l) := by
        rw [MachineState.getReg_setPC, h13]
      obtain ⟨u2, hst2, hpc2, h2_6, h2_7, h2_30, hreg2, hmem2⟩ :=
        dn_S2 hcode (u.setPC (D + BitVec.ofNat 64 (4 * 46))) rfl (denseSplitBase l) lo hi (r / 2 ^ 64)
          (H / 2 ^ 64) (by omega) hSB.1 (by omega) (by omega) hrh hHh hu1_13
          (by rw [MachineState.getReg_setPC, h14]) (by rw [MachineState.getReg_setPC, h15])
          (by rw [MachineState.getReg_setPC, h29])
          (getMem_of_toNat (by omega) (by rw [MachineState.getMem_setPC]; exact hHh_mem))
      have hmem02 : ∀ a, u2.getMem a = u.getMem a := fun a => by
        rw [hmem2 a, MachineState.getMem_setPC]
      have hreg02 : RegsPreserved [.x6, .x7, .x30] u u2 :=
        (setPC_regsPreserved [] u _).trans hreg2 (by decide) (by decide)
      have hd2 : DenseAt u2 := hd.of_getMem_eq fun a _ _ => hmem02 a
      -- the two continuations: `hi := mid` (r < H) and `lo := mid + 1` (H ≤ r)
      have hLt : ∀ (w : MachineState) (c : Nat), Steps image u c c w →
          w.pc = D + BitVec.ofNat 64 (4 * 57) → c ≤ 10 → r < H →
          w.getReg .x6 = BitVec.ofNat 64 ((lo + hi) / 2) →
          RegsPreserved [.x6, .x7, .x30] u w →
          (∀ a, w.getMem a = u.getMem a) →
          ∃ t k st, Steps image u st st t ∧ st ≤ 12 * (j + 1) + 1 ∧
            t.pc = D + BitVec.ofNat 64 (4 * 59) ∧ t.getReg .x14 = BitVec.ofNat 64 k ∧ k ≤ hi ∧
            (∀ k', k' < k → splitPrefix l (splitLo l + k') ≤ r) ∧ r < splitPrefix l (splitLo l + k) ∧
            RegsPreserved [.x6, .x7, .x14, .x15, .x30] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
        intro w c hw hwpc hc hrH hw6 hwreg hwmem
        obtain ⟨w1, hst6, hpc6, h6_15, hreg6, hmem6⟩ := dn_S6 hcode w hwpc ((lo + hi) / 2) hw6
        have hreg1 : RegsPreserved [.x6, .x7, .x15, .x30] u w1 := hwreg.trans hreg6 (by decide) (by decide)
        have hmem1 : ∀ a, w1.getMem a = u.getMem a := fun a => by rw [hmem6 a, hwmem a]
        obtain ⟨t, k, st, hstT, hstle, htpc, ht14, hkle, hkpre, hkr, hregT, hmemT⟩ :=
          ih lo ((lo + hi) / 2) w1 hmid_ge (by omega) (by omega) hlo (by rw [hHg]; exact hrH)
            (hd.of_getMem_eq fun a _ _ => hmem1 a) hpc6
            (by rw [hreg1 .x13 (by decide), h13]) (by rw [hreg1 .x14 (by decide), h14]) h6_15
            (by rw [hreg1 .x28 (by decide), h28]) (by rw [hreg1 .x29 (by decide), h29])
        exact ⟨t, k, c + 2 + st, (hw.trans hst6).trans hstT, by omega, htpc, ht14, by omega, hkpre, hkr,
          hreg1.trans hregT (by decide) (by decide), fun a => by rw [hmemT a, hmem1 a]⟩
      have hGe : ∀ (w : MachineState) (c : Nat), Steps image u c c w →
          w.pc = D + BitVec.ofNat 64 (4 * 55) → c ≤ 10 → H ≤ r →
          w.getReg .x6 = BitVec.ofNat 64 ((lo + hi) / 2) →
          RegsPreserved [.x6, .x7, .x30] u w →
          (∀ a, w.getMem a = u.getMem a) →
          ∃ t k st, Steps image u st st t ∧ st ≤ 12 * (j + 1) + 1 ∧
            t.pc = D + BitVec.ofNat 64 (4 * 59) ∧ t.getReg .x14 = BitVec.ofNat 64 k ∧ k ≤ hi ∧
            (∀ k', k' < k → splitPrefix l (splitLo l + k') ≤ r) ∧ r < splitPrefix l (splitLo l + k) ∧
            RegsPreserved [.x6, .x7, .x14, .x15, .x30] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
        intro w c hw hwpc hc hHr hw6 hwreg hwmem
        obtain ⟨w1, hst5, hpc5, h5_14, hreg5, hmem5⟩ := dn_S5 hcode w hwpc ((lo + hi) / 2) (by omega) hw6
        have hreg1 : RegsPreserved [.x6, .x7, .x14, .x30] u w1 := hwreg.trans hreg5 (by decide) (by decide)
        have hmem1 : ∀ a, w1.getMem a = u.getMem a := fun a => by rw [hmem5 a, hwmem a]
        have hpre : ∀ k, k < (lo + hi) / 2 + 1 → splitPrefix l (splitLo l + k) ≤ r := by
          intro k hk
          rw [← hHg] at hHr
          exact le_trans (splitPrefix_mono l (by omega)) hHr
        obtain ⟨t, k, st, hstT, hstle, htpc, ht14, hkle, hkpre, hkr, hregT, hmemT⟩ :=
          ih ((lo + hi) / 2 + 1) hi w1 (by omega) hhi (by omega) hpre hrhi
            (hd.of_getMem_eq fun a _ _ => hmem1 a) hpc5
            (by rw [hreg1 .x13 (by decide), h13]) h5_14 (by rw [hreg1 .x15 (by decide), h15])
            (by rw [hreg1 .x28 (by decide), h28]) (by rw [hreg1 .x29 (by decide), h29])
        exact ⟨t, k, c + 2 + st, (hw.trans hst5).trans hstT, by omega, htpc, ht14, hkle, hkpre, hkr,
          hreg1.trans hregT (by decide) (by decide), fun a => by rw [hmemT a, hmem1 a]⟩
      have hsplit : r < H ↔ r / 2 ^ 64 < H / 2 ^ 64 ∨ (r / 2 ^ 64 = H / 2 ^ 64 ∧ r % 2 ^ 64 < H % 2 ^ 64) := by
        omega
      have hst02 : Steps image u 7 7 u2 := hS1.trans hst2
      by_cases hhigh : r / 2 ^ 64 < H / 2 ^ 64
      · rw [if_pos hhigh] at hpc2
        exact hLt u2 7 hst02 hpc2 (by omega) (hsplit.mpr (Or.inl hhigh)) h2_6 hreg02 hmem02
      · rw [if_neg hhigh] at hpc2
        have h2_29 : u2.getReg .x29 = BitVec.ofNat 64 (r / 2 ^ 64) := by rw [hreg02 .x29 (by decide), h29]
        have hS3 := dn_S3 hcode u2 hpc2 (r / 2 ^ 64) (H / 2 ^ 64) hrh hHh h2_29 h2_30
        have hst03 : Steps image u 8 8 _ := hst02.trans hS3
        by_cases heqh : r / 2 ^ 64 = H / 2 ^ 64
        · rw [if_pos heqh] at hst03
          obtain ⟨u4, hst4, hpc4, h4_30, hreg4, hmem4⟩ :=
            dn_S4 hcode (u2.setPC (D + BitVec.ofNat 64 (4 * 53))) rfl
              (denseSplitBase l + 16 * ((lo + hi) / 2)) (r % 2 ^ 64) (H % 2 ^ 64) (by omega) (by omega)
              hrl hHl (by rw [MachineState.getReg_setPC, h2_7])
              (by rw [MachineState.getReg_setPC, hreg02 .x28 (by decide), h28])
              (by rw [MachineState.getMem_setPC, hmem02, hHl_mem, bv_ofNat_mod64])
          have hreg04 : RegsPreserved [.x6, .x7, .x30] u u4 :=
            (RegsPreserved.trans (c := [.x6, .x7, .x30]) hreg02 (setPC_regsPreserved [] u2 _) (by decide)
              (by decide)).trans hreg4 (by decide) (by decide)
          have hmem04 : ∀ a, u4.getMem a = u.getMem a := fun a => by
            rw [hmem4 a, MachineState.getMem_setPC, hmem02 a]
          have h4_6 : u4.getReg .x6 = BitVec.ofNat 64 ((lo + hi) / 2) := by
            rw [hreg4 .x6 (by decide), MachineState.getReg_setPC, h2_6]
          by_cases hlow : r % 2 ^ 64 < H % 2 ^ 64
          · rw [if_pos hlow] at hpc4
            exact hLt u4 10 (hst03.trans hst4) hpc4 le_rfl (hsplit.mpr (Or.inr ⟨heqh, hlow⟩)) h4_6 hreg04
              hmem04
          · rw [if_neg hlow] at hpc4
            exact hGe u4 10 (hst03.trans hst4) hpc4 le_rfl (by omega) h4_6 hreg04 hmem04
        · rw [if_neg heqh] at hst03
          exact hGe _ 8 hst03 rfl (by omega) (by omega) (by rw [MachineState.getReg_setPC, h2_6])
            (RegsPreserved.trans (c := [.x6, .x7, .x30]) hreg02 (setPC_regsPreserved [] u2 _) (by decide)
              (by decide))
            (fun a => by rw [MachineState.getMem_setPC, hmem02 a])

/-- One round of the division, from the counter `e + 1`. -/
theorem dn_div_round (Dv : Nat) (hD0 : 0 < Dv) (hD : Dv < 2 ^ 63) (e A L : Nat) (u : MachineState)
    (he : e ≤ 63) (hL : L < 2 ^ (e + 1)) (hA : A < Dv * 2 ^ (63 - e))
    (hpc : u.pc = D + BitVec.ofNat 64 (4 * 83))
    (h6 : u.getReg .x6 = BitVec.ofNat 64 (e + 1))
    (h28 : u.getReg .x28 = BitVec.ofNat 64 (L * 2 ^ (63 - e) + A / Dv))
    (h29 : u.getReg .x29 = BitVec.ofNat 64 (A % Dv))
    (h30 : u.getReg .x30 = BitVec.ofNat 64 Dv) :
    ∃ v st, Steps image u st st v ∧ st ≤ 9 ∧
      v.pc = (if e = 0 then D + BitVec.ofNat 64 (4 * 92) else D + BitVec.ofNat 64 (4 * 83)) ∧
      v.getReg .x6 = BitVec.ofNat 64 e ∧
      v.getReg .x28 = BitVec.ofNat 64 (L % 2 ^ e * 2 ^ (64 - e) + (2 * A + L / 2 ^ e) / Dv) ∧
      v.getReg .x29 = BitVec.ofNat 64 ((2 * A + L / 2 ^ e) % Dv) ∧
      v.getReg .x30 = BitVec.ofNat 64 Dv ∧
      RegsPreserved [.x6, .x28, .x29, .x31] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  obtain ⟨hx, hβeq, hβ, hx2, hZ, hy2, _, hLt, hGe⟩ := divInv_step (Dv := Dv) (A := A) (L := L) he hD0 hL hA
  have hρ : A % Dv < Dv := Nat.mod_lt _ hD0
  have hF2 : 2 ^ (64 - e) = 2 ^ (63 - e) * 2 := by rw [← pow_succ]; congr 1; omega
  have hZ2 : 2 * (L % 2 ^ e * 2 ^ (63 - e) + A / Dv) = L % 2 ^ e * 2 ^ (64 - e) + 2 * (A / Dv) := by
    rw [hF2]; ring
  obtain ⟨v1, hst1, hpc1, h1_28, h1_29, h1_30, hreg1, hmem1⟩ :=
    dn_D1 hcode u hpc (L * 2 ^ (63 - e) + A / Dv) (A % Dv) Dv hx (by omega) (by omega) h28 h29 h30
  rw [hβeq] at hpc1 h1_29
  rw [hx2] at h1_28
  have h1_6 : v1.getReg .x6 = BitVec.ofNat 64 (e + 1) := by rw [hreg1 .x6 (by decide), h6]
  by_cases hlt : 2 * (A % Dv) + L / 2 ^ e < Dv
  · rw [if_pos hlt] at hpc1
    obtain ⟨hq', hr'⟩ := hLt hlt
    obtain ⟨v3, hst3, hpc3, h3_6, hreg3, hmem3⟩ := dn_D3 hcode v1 hpc1 e (by omega) h1_6
    refine ⟨v3, 7, hst1.trans hst3, by omega, hpc3, h3_6, ?_, ?_, ?_, ?_, fun a => by rw [hmem3 a, hmem1 a]⟩
    · rw [hreg3 .x28 (by decide), h1_28, hZ2, hq']
    · rw [hreg3 .x29 (by decide), h1_29, hr']
    · rw [hreg3 .x30 (by decide), h1_30]
    · exact hreg1.trans hreg3 (by decide) (by decide)
  · rw [if_neg hlt] at hpc1
    obtain ⟨hq', hr'⟩ := hGe (by omega)
    obtain ⟨v2, hst2, hpc2, h2_28, h2_29, hreg2, hmem2⟩ :=
      dn_D2 hcode v1 hpc1 (L % 2 ^ e * 2 ^ (63 - e) + A / Dv) (2 * (A % Dv) + L / 2 ^ e) Dv (by omega)
        (by omega) (by omega) h1_28 h1_29 h1_30
    have h2_6 : v2.getReg .x6 = BitVec.ofNat 64 (e + 1) := by rw [hreg2 .x6 (by decide), h1_6]
    obtain ⟨v3, hst3, hpc3, h3_6, hreg3, hmem3⟩ := dn_D3 hcode v2 hpc2 e (by omega) h2_6
    refine ⟨v3, 9, (hst1.trans hst2).trans hst3, le_rfl, hpc3, h3_6, ?_, ?_, ?_, ?_,
      fun a => by rw [hmem3 a, hmem2 a, hmem1 a]⟩
    · rw [hreg3 .x28 (by decide), h2_28, hZ2, hq']; congr 1
    · rw [hreg3 .x29 (by decide), h2_29, hr']
    · rw [hreg3 .x30 (by decide), hreg2 .x30 (by decide), h1_30]
    · exact (RegsPreserved.trans (c := [.x28, .x29, .x31]) hreg1 hreg2 (by decide) (by decide)).trans hreg3
        (by decide) (by decide)

/-- **The restoring division**: from the counter `e + 1` with the invariant of `divInv_step`, the routine
reaches word 92 with the quotient `Q / Dv` and the remainder `Q % Dv`, in at most `9 (e + 1)` steps. -/
theorem dn_div_loop (Dv Q : Nat) (hD0 : 0 < Dv) (hD : Dv < 2 ^ 63) :
    ∀ (e A L : Nat) (u : MachineState), e ≤ 63 → L < 2 ^ (e + 1) → A < Dv * 2 ^ (63 - e) →
      A * 2 ^ (e + 1) + L = Q →
      u.pc = D + BitVec.ofNat 64 (4 * 83) →
      u.getReg .x6 = BitVec.ofNat 64 (e + 1) →
      u.getReg .x28 = BitVec.ofNat 64 (L * 2 ^ (63 - e) + A / Dv) →
      u.getReg .x29 = BitVec.ofNat 64 (A % Dv) →
      u.getReg .x30 = BitVec.ofNat 64 Dv →
      ∃ t st, Steps image u st st t ∧ st ≤ 9 * (e + 1) ∧
        t.pc = D + BitVec.ofNat 64 (4 * 92) ∧
        t.getReg .x28 = BitVec.ofNat 64 (Q / Dv) ∧ t.getReg .x29 = BitVec.ofNat 64 (Q % Dv) ∧
        RegsPreserved [.x6, .x28, .x29, .x31] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  intro e
  induction e with
  | zero =>
    intro A L u he hL hA hQ hpc h6 h28 h29 h30
    obtain ⟨v, st, hst, hstle, hpcv, _, h28v, h29v, _, hreg, hmem⟩ :=
      dn_div_round hcode Dv hD0 hD 0 A L u he hL hA hpc h6 h28 h29 h30
    have hQ' : 2 * A + L / 2 ^ 0 = Q := by
      rw [← hQ]; simp only [pow_zero, Nat.div_one, zero_add, pow_one]; ring
    refine ⟨v, st, hst, by omega, by rw [hpcv, if_pos rfl], ?_, ?_, hreg, hmem⟩
    · rw [h28v, hQ']; simp only [pow_zero, Nat.mod_one, Nat.zero_mul, Nat.zero_add]
    · rw [h29v, hQ']
  | succ e ih =>
    intro A L u he hL hA hQ hpc h6 h28 h29 h30
    obtain ⟨v, st, hst, hstle, hpcv, h6v, h28v, h29v, h30v, hreg, hmem⟩ :=
      dn_div_round hcode Dv hD0 hD (e + 1) A L u he hL hA hpc h6 h28 h29 h30
    rw [if_neg (by omega)] at hpcv
    have hdiv := divInv_step (Dv := Dv) (A := A) (L := L) he hD0 hL hA
    obtain ⟨t, st', hst', hstle', htpc, ht28, ht29, hreg', hmem'⟩ :=
      ih (2 * A + L / 2 ^ (e + 1)) (L % 2 ^ (e + 1)) v (by omega) (Nat.mod_lt _ (by positivity))
        (by rw [show 63 - e = 64 - (e + 1) by omega]; exact hdiv.2.2.2.2.2.2.1)
        (by
          rw [← hQ, pow_succ 2 (e + 1)]
          have h := Nat.div_add_mod L (2 ^ (e + 1))
          nlinarith)
        hpcv h6v (by rw [h28v, show 63 - e = 64 - (e + 1) by omega]) h29v h30v
    exact ⟨t, st + st', hst.trans hst', by omega, htpc, ht28, ht29,
      hreg.trans hreg' (by decide) (by decide), fun a => by rw [hmem' a, hmem a]⟩

/-- **The digit probe** of one position (row `m` of the counts, remaining sum `t`): from the digit `d` with
`psum d ≤ r0`, it stops at the digit `dd` with `psum dd ≤ r0 < psum (dd + 1)`, in at most `14 (dd - d) + 10` steps. -/
theorem dn_probe_loop (l : Fin 4) (m t r0 : Nat) (hm1 : 1 ≤ m) (hm : m + 1 ≤ denseB l) (ht : t ≤ denseU l)
    (hr0 : r0 < cnt (htW l) (m + 1) t) :
    ∀ (k d : Nat) (u : MachineState), d + k = t →
      psum (digitTerm (cnt (htW l)) m t) d ≤ r0 → DenseAt u →
      u.pc = D + BitVec.ofNat 64 (4 * 116) →
      u.getReg .x13 = BitVec.ofNat 64 (r0 - psum (digitTerm (cnt (htW l)) m t) d) →
      u.getReg .x30 = BitVec.ofNat 64 d →
      u.getReg .x6 = BitVec.ofNat 64 (foldV l m) →
      u.getReg .x29 = BitVec.ofNat 64 (foldV l m + 8 * (t - d)) →
      ∃ v dd st, Steps image u st st v ∧ st ≤ 14 * (dd - d) + 10 ∧ d ≤ dd ∧ dd ≤ t ∧ dd < htW l ∧
        psum (digitTerm (cnt (htW l)) m t) dd ≤ r0 ∧
        r0 < psum (digitTerm (cnt (htW l)) m t) (dd + 1) ∧
        v.pc = D + BitVec.ofNat 64 (4 * 122) ∧
        v.getReg .x13 = BitVec.ofNat 64 (r0 - psum (digitTerm (cnt (htW l)) m t) dd) ∧
        v.getReg .x30 = BitVec.ofNat 64 dd ∧
        RegsPreserved [.x13, .x29, .x30, .x31] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hv : foldV l m < 2 ^ 25 := by
    have hbase : foldTableBase l < 2 ^ 24 := by fin_cases l <;> decide
    have hb := denseB_le l
    unfold foldV
    omega
  have hcnt : r0 < 2 ^ 63 := lt_trans hr0 (cnt_lt_pow63 l hm t)
  have hU := denseU_lt l
  intro k
  induction k with
  | zero =>
    intro d u hdk hpre hd hpc h13 h30 h6 h29
    have hdt : d = t := by omega
    subst hdt
    obtain ⟨_, hdt'⟩ := digit_probe (htW l) m d d (r0 - psum (digitTerm (cnt (htW l)) m d) d) (by omega)
    have hdw := (digit_probe (htW l) m d d (r0 - psum (digitTerm (cnt (htW l)) m d) d) (by omega)).1
    obtain ⟨v, cost, hstv, hcost, hpcv, h31v, hregv, hmemv⟩ :=
      dn_Q1 hcode u hpc l m (d - d) (r0 - psum (digitTerm (cnt (htW l)) m d) d)
        hm1 (by omega) (by omega) (by omega) hd h6 h29 h13
    have hterm : digitTerm (cnt (htW l)) m d d = cnt (htW l) m (d - d) := digitTerm_of_le _ le_rfl
    by_cases hlt : r0 - psum (digitTerm (cnt (htW l)) m d) d < cnt (htW l) m (d - d)
    · rw [if_pos hlt] at hpcv
      refine ⟨v, d, cost, hstv, by omega, le_rfl, le_rfl, hdw, hpre, ?_, hpcv,
        by rw [hregv .x13 (by decide), h13], by rw [hregv .x30 (by decide), h30],
        hregv.mono (by decide), hmemv⟩
      rw [psum_succ, hterm]; omega
    · exfalso
      have h1 : psum (digitTerm (cnt (htW l)) m d) (d + 1) ≤ r0 := by rw [psum_succ, hterm]; omega
      have := (digit_probe (htW l) m d (d + 1) (r0 - psum (digitTerm (cnt (htW l)) m d) (d + 1))
        (by omega)).2
      omega
  | succ k ih =>
    intro d u hdk hpre hd hpc h13 h30 h6 h29
    have hdw := (digit_probe (htW l) m t d (r0 - psum (digitTerm (cnt (htW l)) m t) d) (by omega)).1
    obtain ⟨v, cost, hstv, hcost, hpcv, h31v, hregv, hmemv⟩ :=
      dn_Q1 hcode u hpc l m (t - d) (r0 - psum (digitTerm (cnt (htW l)) m t) d)
        hm1 (by omega) (by omega) (by omega) hd h6 h29 h13
    have hterm : digitTerm (cnt (htW l)) m t d = cnt (htW l) m (t - d) := digitTerm_of_le _ (by omega)
    by_cases hlt : r0 - psum (digitTerm (cnt (htW l)) m t) d < cnt (htW l) m (t - d)
    · rw [if_pos hlt] at hpcv
      refine ⟨v, d, cost, hstv, by omega, le_rfl, by omega, hdw, hpre, ?_, hpcv,
        by rw [hregv .x13 (by decide), h13], by rw [hregv .x30 (by decide), h30],
        hregv.mono (by decide), hmemv⟩
      rw [psum_succ, hterm]; omega
    · rw [if_neg hlt] at hpcv
      have h1 : psum (digitTerm (cnt (htW l)) m t) (d + 1) ≤ r0 := by rw [psum_succ, hterm]; omega
      have hd1t := (digit_probe (htW l) m t (d + 1) (r0 - psum (digitTerm (cnt (htW l)) m t) (d + 1))
        (by omega)).2
      obtain ⟨v2, hst2, hpc2, h2_13, h2_30, h2_29, hreg2, hmem2⟩ :=
        dn_Q2 hcode v hpcv (foldV l m + 8 * (t - (d + 1)))
          (r0 - psum (digitTerm (cnt (htW l)) m t) d) (cnt (htW l) m (t - d)) d (by omega) (by omega)
          (by omega) (by omega)
          (by rw [hregv .x29 (by decide), h29]; congr 1; omega)
          (by rw [hregv .x13 (by decide), h13]) h31v (by rw [hregv .x30 (by decide), h30])
      have h2_13' : v2.getReg .x13 = BitVec.ofNat 64 (r0 - psum (digitTerm (cnt (htW l)) m t) (d + 1)) := by
        rw [h2_13, psum_succ, hterm]; congr 1; omega
      obtain ⟨w, dd, st, hstw, hst_eq, hddle, hddt, hddw, hddpre, hddpost, hwpc, hw13, hw30, hwreg, hwmem⟩ :=
        ih (d + 1) v2 (by omega) h1 (hd.of_getMem_eq fun a _ _ => by rw [hmem2 a, hmemv a]) hpc2 h2_13' h2_30
          (by rw [hreg2 .x6 (by decide), hregv .x6 (by decide), h6]) h2_29
      refine ⟨w, dd, cost + 4 + st, (hstv.trans hst2).trans hstw, by omega, by omega, hddt, hddw, hddpre,
        hddpost, hwpc, hw13, hw30, ?_, fun a => by rw [hwmem a, hmem2 a, hmemv a]⟩
      exact (RegsPreserved.trans (c := [.x13, .x29, .x30, .x31]) hregv hreg2 (by decide) (by decide)).trans
        hwreg (by decide) (by decide)

/-- **The digit positions of a half** from row `m` (`m + 1` digits to place, sum `t`, rank `r0`): the digits
`halfUnrank (cnt w) w (m + 1) t r0` at `p, p + 8, …`, return through `t3`, at most `4 + 20 m + 14 t` steps. -/
theorem dn_pos_loop (l : Fin 4) :
    ∀ (m t r0 p : Nat) (u : MachineState),
      m + 1 ≤ denseB l → t ≤ denseU l → r0 < cnt (htW l) (m + 1) t → DenseAt u →
      p + 8 * (m + 1) ≤ 0x10000 → p % 8 = 0 →
      u.pc = D + BitVec.ofNat 64 (4 * 112) →
      u.getReg .x15 = BitVec.ofNat 64 m → u.getReg .x14 = BitVec.ofNat 64 t →
      u.getReg .x13 = BitVec.ofNat 64 r0 →
      u.getReg .x6 = BitVec.ofNat 64 (denseCountBase l + m * 32) →
      u.getReg .x17 = BitVec.ofNat 64 p → u.getReg .x7 = BitVec.ofNat 64 32 →
      ∃ v st, Steps image u st st v ∧ st ≤ 4 + 20 * m + 14 * t ∧
        v.pc = u.getReg .x28 &&& ~~~1#64 ∧ v.getReg .x17 = BitVec.ofNat 64 (p + 8 * (m + 1)) ∧
        (∀ j, j < m + 1 → v.getMem (BitVec.ofNat 64 (p + 8 * j)) =
          BitVec.ofNat 64 ((halfUnrank (cnt (htW l)) (htW l) (m + 1) t r0).getD j 0)) ∧
        RegsPreserved [.x6, .x13, .x14, .x15, .x17, .x29, .x30, .x31] u v ∧
        MemEqOutside [(p, p + 8 * (m + 1))] u v := by
  have hU := denseU_lt l
  have hB := denseB_le l
  have hCB := denseCountBase_mod8 l
  have hCBb := denseCountBase_ge l
  have hCBe := denseCount_end l
  have hSe := denseSplit_end l
  obtain ⟨hW1, hW2⟩ := dense_window
  intro m
  induction m with
  | zero =>
    intro t r0 p u hm ht hr0 hd hp hal hpc h15 h14 h13 h6 h17 h7
    have hP1 := dn_P1 hcode u hpc 0 (by decide) h15
    rw [if_pos rfl] at hP1
    obtain ⟨v, hstv, hpcv, hmemp, h17v, hregv, hmemv⟩ :=
      dn_L hcode (u.setPC (D + BitVec.ofNat 64 (4 * 128))) rfl p t (by omega) hal
        (by rw [MachineState.getReg_setPC, h17]) (by rw [MachineState.getReg_setPC, h14])
    refine ⟨v, 4, hP1.trans hstv, by omega, by rw [hpcv, MachineState.getReg_setPC], by simpa using h17v,
      ?_, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [halfUnrank_one] using hmemp
    · exact (setPC_regsPreserved [] u _).trans hregv (by decide) (by decide)
    · intro a ha
      rw [hmemv a (by simpa using ha), MachineState.getMem_setPC]
  | succ m ih =>
    intro t r0 p u hm ht hr0 hd hp hal hpc h15 h14 h13 h6 h17 h7
    have hP1 := dn_P1 hcode u hpc (m + 1) (by omega) h15
    rw [if_neg (by omega)] at hP1
    have hrow : denseCountBase l + (m + 1) * 32 + 8 * t < 2 ^ 64 := by omega
    obtain ⟨v2, hst2, hpc2, h2_29, h2_30, hreg2, hmem2⟩ :=
      dn_P2 hcode (u.setPC (D + BitVec.ofNat 64 (4 * 113))) rfl
        (denseCountBase l + (m + 1) * 32) t hrow (by omega)
        (by rw [MachineState.getReg_setPC, h6]) (by rw [MachineState.getReg_setPC, h14])
    have hreg02 : RegsPreserved [.x29, .x30] u v2 :=
      (setPC_regsPreserved [] u _).trans hreg2 (by decide) (by decide)
    have hmem02 : ∀ a, v2.getMem a = u.getMem a := fun a => by rw [hmem2 a, MachineState.getMem_setPC]
    obtain ⟨v3, dd, st3, hst3, hst3eq, _, hddt, hddw, hddpre, hddpost, hpc3, h3_13, h3_30, hreg3, hmem3⟩ :=
      dn_probe_loop hcode l (m + 1) t r0 (by omega) hm ht hr0 t 0 v2 (by omega) (by simp [psum_zero])
        (hd.of_getMem_eq fun a _ _ => hmem02 a) hpc2
        (by rw [hreg02 .x13 (by decide), h13, psum_zero, Nat.sub_zero]) h2_30
        (by rw [hreg02 .x6 (by decide), h6, foldV, foldBase_eq])
        (by simpa only [foldV, foldBase_eq, Nat.sub_zero] using h2_29)
    have hreg03 : RegsPreserved [.x13, .x29, .x30, .x31] u v3 := hreg02.trans hreg3 (by decide) (by decide)
    have hmem03 : ∀ a, v3.getMem a = u.getMem a := fun a => by rw [hmem3 a, hmem02 a]
    obtain ⟨v4, hst4, hpc4, hmem4p, h4_17, h4_14, h4_6, h4_15, hreg4, hmem4⟩ :=
      dn_T hcode v3 hpc3 p dd t (denseCountBase l + m * 32) 32 m
        (by omega) hal hddt (by omega) (by omega)
        (by omega)
        (by rw [hreg03 .x17 (by decide), h17]) h3_30 (by rw [hreg03 .x14 (by decide), h14])
        (by rw [hreg03 .x6 (by decide), h6]; congr 1; ring)
        (by rw [hreg03 .x7 (by decide), h7]) (by rw [hreg03 .x15 (by decide), h15])
    have hterm : digitTerm (cnt (htW l)) (m + 1) t dd = cnt (htW l) (m + 1) (t - dd) :=
      digitTerm_of_le _ hddt
    have hr0' : r0 - psum (digitTerm (cnt (htW l)) (m + 1) t) dd < cnt (htW l) (m + 1) (t - dd) := by
      rw [psum_succ, hterm] at hddpost; omega
    obtain ⟨v5, st5, hst5, hst5le, hpc5, h5_17, hmem5j, hreg5, hmem5⟩ :=
      ih (t - dd) (r0 - psum (digitTerm (cnt (htW l)) (m + 1) t) dd) (p + 8) v4 (by omega) (by omega) hr0'
        (hd.of_getMem_eq fun a h1 h2 => by
          rw [hmem4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; dsimp only; omega), hmem03 a])
        (by omega) (by omega) hpc4 h4_15 h4_14
        (by rw [hreg4 .x13 (by decide), h3_13]) h4_6 h4_17 (by rw [hreg4 .x7 (by decide), hreg03 .x7 (by decide), h7])
    have hstep : halfUnrank (cnt (htW l)) (htW l) (m + 1 + 1) t r0 =
        dd :: halfUnrank (cnt (htW l)) (htW l) (m + 1) (t - dd)
          (r0 - psum (digitTerm (cnt (htW l)) (m + 1) t) dd) :=
      halfUnrank_step (htW l) m t hddw hddpre hddpost
    refine ⟨v5, 1 + 3 + st3 + 6 + st5, (((hP1.trans hst2).trans hst3).trans hst4).trans hst5, by omega, ?_,
      by rw [h5_17]; congr 1; ring, ?_, ?_, ?_⟩
    · rw [hpc5, hreg4 .x28 (by decide), hreg03 .x28 (by decide)]
    · intro j hj
      rw [hstep]
      cases j with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero]
        rw [hmem5 _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left; dsimp only
          rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact hmem4p
      | succ j =>
        simp only [List.getD_cons_succ]
        have := hmem5j j (by omega)
        rwa [show p + 8 + 8 * j = p + 8 * (j + 1) by ring] at this
    · exact (RegsPreserved.trans (c := [.x6, .x13, .x14, .x15, .x17, .x29, .x30, .x31]) hreg03 hreg4 (by decide)
        (by decide)).trans hreg5 (by decide) (by decide)
    · intro a ha
      have h0 := ha (p, p + 8 * (m + 1 + 1)) (by simp)
      rw [hmem5 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; dsimp only; omega),
        hmem4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; dsimp only; omega), hmem03 a]

/-- **A half**: `n` digits of sum `t` and rank `r0` (`r0 < cnt w n t`), written at `p, p + 8, …`; at most
`7 + 20 (n - 1) + 14 t` steps and `10 + 20 (n - 1) + 14 t` cycles; returns through `t3`. -/
theorem dn_half (l : Fin 4) (n t r0 p : Nat) (u : MachineState)
    (hn : 1 ≤ n) (hnb : n ≤ denseB l) (ht : t ≤ denseU l) (hr0 : r0 < cnt (htW l) n t) (hd : DenseAt u)
    (hp : p + 8 * n ≤ 0x10000) (hal : p % 8 = 0)
    (hpc : u.pc = D + BitVec.ofNat 64 (4 * 109))
    (h15 : u.getReg .x15 = BitVec.ofNat 64 n) (h14 : u.getReg .x14 = BitVec.ofNat 64 t)
    (h13 : u.getReg .x13 = BitVec.ofNat 64 r0) (h17 : u.getReg .x17 = BitVec.ofNat 64 p)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (denseCountBase l))
    (h7 : u.getReg .x7 = BitVec.ofNat 64 32) :
    ∃ v st cyc, Steps image u st cyc v ∧ st ≤ 7 + 20 * (n - 1) + 14 * t ∧
      cyc ≤ 10 + 20 * (n - 1) + 14 * t ∧
      v.pc = u.getReg .x28 &&& ~~~1#64 ∧ v.getReg .x17 = BitVec.ofNat 64 (p + 8 * n) ∧
      (∀ j, j < n → v.getMem (BitVec.ofNat 64 (p + 8 * j)) =
        BitVec.ofNat 64 ((halfUnrank (cnt (htW l)) (htW l) n t r0).getD j 0)) ∧
      RegsPreserved [.x6, .x13, .x14, .x15, .x17, .x29, .x30, .x31] u v ∧
      MemEqOutside [(p, p + 8 * n)] u v := by
  have hU := denseU_lt l
  have hB := denseB_le l
  have hCBe := denseCount_end l
  have hSe := denseSplit_end l
  obtain ⟨hW1, hW2⟩ := dense_window
  obtain ⟨v1, hst1, hpc1, h1_15, h1_6, hreg1, hmem1⟩ :=
    dn_H0 hcode u hpc n (denseCountBase l) 32 hn (by omega) (by omega) h15 h5 h7
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1_15 h1_6
  obtain ⟨v, st, hst, hstle, hpcv, h17v, hmemv, hregv, hmemov⟩ :=
    dn_pos_loop hcode l m t r0 p v1 hnb ht hr0 (hd.of_getMem_eq fun a _ _ => hmem1 a) hp hal hpc1 h1_15
      (by rw [hreg1 .x14 (by decide), h14]) (by rw [hreg1 .x13 (by decide), h13]) h1_6
      (by rw [hreg1 .x17 (by decide), h17]) (by rw [hreg1 .x7 (by decide), h7])
  refine ⟨v, 3 + st, 6 + st, hst1.trans hst, by omega, by omega,
    by rw [hpcv, hreg1 .x28 (by decide)], h17v, hmemv, hreg1.trans hregv (by decide) (by decide),
    fun a ha => by rw [hmemov a ha, hmem1 a]⟩

end loops


/-! ### Clean forms of the symbolic operations, and the layer row -/

theorem bo_add (x y : Word) : BinOp.eval .add x y = x + y := rfl
theorem bo_sub (x y : Word) : BinOp.eval .sub x y = x - y := rfl
theorem bo_and (x y : Word) : BinOp.eval .and x y = x &&& y := rfl
theorem bo_or (x y : Word) : BinOp.eval .or x y = x ||| y := rfl
theorem bo_sll (x y : Word) : BinOp.eval .sll x y = x <<< (y.toNat % 64) := rfl
theorem bo_srl (x y : Word) : BinOp.eval .srl x y = x >>> (y.toNat % 64) := rfl
theorem bo_mul (x y : Word) : BinOp.eval .mul x y = x * y := rfl
theorem bo_remu (x y : Word) : BinOp.eval .remu x y = rv64_remu x y := rfl

theorem bo_sltu (x y : Word) :
    BinOp.eval .sltu x y = BitVec.ofNat 64 (if x.toNat < y.toNat then 1 else 0) := by
  show (if BitVec.ult x y then 1 else 0) = _
  by_cases h : x.toNat < y.toNat
  · rw [if_pos (by simp [BitVec.ult, h]), if_pos h]; rfl
  · rw [if_neg (by simp [BitVec.ult, h]), if_neg h]; rfl

theorem uo_ldwu4 (x : Word) : UnOp.eval (.ld .wu 4) x = (extractWord32 x 1).zeroExtend 64 := rfl
theorem uo_ldwu0 (x : Word) : UnOp.eval (.ld .wu 0) x = (extractWord32 x 0).zeroExtend 64 := rfl

theorem ew32_lo (n : Nat) (hn : n < 2 ^ 64) :
    (extractWord32 (BitVec.ofNat 64 n) 0).zeroExtend 64 = BitVec.ofNat 64 (n % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [extractWord32, Nat.shiftRight_eq_div_pow] <;> omega

theorem ew32_hi (n : Nat) (hn : n < 2 ^ 64) :
    (extractWord32 (BitVec.ofNat 64 n) 1).zeroExtend 64 = BitVec.ofNat 64 (n / 2 ^ 32 % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [extractWord32, Nat.shiftRight_eq_div_pow] <;> omega

/-- Field `f` of the layer row `l` (`HT_PARAMS`, at `0xfffb50 + 128 l`). -/
theorem rowField {s : MachineState} (hro : RodataAt s) (l : Fin 4) (f : Fin 16) (k : Nat)
    (hk : k = 8 * f.val) :
    s.getMem (BitVec.ofNat 64 (0xfffb50 + 128 * l.val) + BitVec.ofNat 64 k) =
      BitVec.ofNat 64 (htParamField l f) := by
  have h := hro.htParam l f
  rw [show DATA_BASE = BitVec.ofNat 64 0xfffb50 from rfl, bv_ofNat_add] at h
  rw [bv_ofNat_add, hk, Nat.add_assoc]
  exact h

/-- The rank's two words from `X - 1`'s two words (`P` = 14, 15 or 16). -/
theorem rank_words (P rl rh : Nat) (hP : P = 14 ∨ P = 15 ∨ P = 16) (hrl : rl < 2 ^ 64) (hrh : rh < 2 ^ 64) :
    rl / 2 ^ P + rh % 2 ^ P * 2 ^ (64 - P) = (rh * 2 ^ 64 + rl) / 2 ^ P % 2 ^ 64 ∧
      rh / 2 ^ P = (rh * 2 ^ 64 + rl) / 2 ^ P / 2 ^ 64 := by
  rcases hP with rfl | rfl | rfl <;> constructor <;> omega

theorem bv_shl_trunc (b k : Nat) (hk : k ≤ 64) :
    BitVec.ofNat 64 b <<< k = BitVec.ofNat 64 (b % 2 ^ (64 - k)) <<< k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  have hA : 0 < 2 ^ (64 - k) := by positivity
  have hB : 0 < 2 ^ k := by positivity
  have hlt : b % 2 ^ (64 - k) < 2 ^ (64 - k) := Nat.mod_lt _ hA
  rw [h64, Nat.mod_mul_mod, Nat.mul_mod_mul_right,
    Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ hB)),
    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hlt hB)]

theorem bv_ofNat_sub_borrow {a b : Nat} (hab : a < b) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a + 2 ^ 64 - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt hb, bv_ofNat_toNat_of_lt (show a < 2 ^ 64 by omega),
    bv_ofNat_toNat_of_lt (show a + 2 ^ 64 - b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A 128-bit subtraction on two words, with a borrow. -/
theorem sub128_borrow (rl rh Hl Hh : Nat) (hrl : rl < 2 ^ 64) (hHl : Hl < 2 ^ 64)
    (hle : Hh * 2 ^ 64 + Hl ≤ rh * 2 ^ 64 + rl) (hb : rl < Hl) :
    Hh + 1 ≤ rh ∧ rl + 2 ^ 64 - Hl = (rh * 2 ^ 64 + rl - (Hh * 2 ^ 64 + Hl)) % 2 ^ 64 ∧
      rh - Hh - 1 = (rh * 2 ^ 64 + rl - (Hh * 2 ^ 64 + Hl)) / 2 ^ 64 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- A 128-bit subtraction on two words, without a borrow. -/
theorem sub128_noborrow (rl rh Hl Hh : Nat) (hrl : rl < 2 ^ 64) (hHl : Hl < 2 ^ 64)
    (hle : Hh * 2 ^ 64 + Hl ≤ rh * 2 ^ 64 + rl) (hb : Hl ≤ rl) :
    Hh ≤ rh ∧ rl - Hl = (rh * 2 ^ 64 + rl - (Hh * 2 ^ 64 + Hl)) % 2 ^ 64 ∧
      rh - Hh - 0 = (rh * 2 ^ 64 + rl - (Hh * 2 ^ 64 + Hl)) / 2 ^ 64 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- `X - 1` on two words (`X = W1 + 2^64 W2`; `X = 0` wraps to `2^128 - 1`). -/
theorem xm1_words (W1 W2 : Nat) (h1 : W1 < 2 ^ 64) (h2 : W2 < 2 ^ 64) :
    (W1 ≠ 0 → (W1 + 2 ^ 64 * W2 + 2 ^ 128 - 1) % 2 ^ 128 % 2 ^ 64 = W1 - 1 ∧
      (W1 + 2 ^ 64 * W2 + 2 ^ 128 - 1) % 2 ^ 128 / 2 ^ 64 = W2) ∧
    (W1 = 0 → (W1 + 2 ^ 64 * W2 + 2 ^ 128 - 1) % 2 ^ 128 % 2 ^ 64 = 2 ^ 64 - 1) ∧
    (W1 = 0 → W2 ≠ 0 → (W1 + 2 ^ 64 * W2 + 2 ^ 128 - 1) % 2 ^ 128 / 2 ^ 64 = W2 - 1) ∧
    (W1 = 0 → W2 = 0 → (W1 + 2 ^ 64 * W2 + 2 ^ 128 - 1) % 2 ^ 128 / 2 ^ 64 = 2 ^ 64 - 1) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩ <;> omega

theorem xm1_lo (W1 W2 : Word) :
    W1 + 0xffffffffffffffff#64 =
      BitVec.ofNat 64 ((W1.toNat + 2 ^ 64 * W2.toNat + 2 ^ 128 - 1) % 2 ^ 128 % 2 ^ 64) := by
  have h1 := W1.isLt
  obtain ⟨hA, hB, _, _⟩ := xm1_words W1.toNat W2.toNat W1.isLt W2.isLt
  by_cases hz : W1.toNat = 0
  · rw [hB hz, show W1 = 0#64 from BitVec.eq_of_toNat_eq (by rw [hz]; rfl)]
    rfl
  · rw [(hA hz).1]
    have e : W1 = BitVec.ofNat 64 (W1.toNat - 1 + 1) :=
      BitVec.eq_of_toNat_eq (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    conv_lhs => rw [e]
    exact bv_add_neg_one (by omega)

theorem xm1_hi (W1 W2 : Word) :
    W2 - BitVec.ofNat 64 (if W1.toNat = 0 then 1 else 0) =
      BitVec.ofNat 64 ((W1.toNat + 2 ^ 64 * W2.toNat + 2 ^ 128 - 1) % 2 ^ 128 / 2 ^ 64) := by
  have h2 := W2.isLt
  obtain ⟨hA, _, hC, hD⟩ := xm1_words W1.toNat W2.toNat W1.isLt W2.isLt
  have e2 : W2 = BitVec.ofNat 64 W2.toNat := BitVec.eq_of_toNat_eq (by rw [bv_ofNat_toNat_of_lt h2])
  by_cases hz : W1.toNat = 0
  · rw [if_pos hz]
    by_cases hz2 : W2.toNat = 0
    · rw [hD hz hz2, show W2 = 0#64 from BitVec.eq_of_toNat_eq (by rw [hz2]; rfl)]
      rfl
    · rw [hC hz hz2]
      conv_lhs => rw [e2]
      exact bv_ofNat_sub (by omega) h2
  · rw [if_neg hz, (hA hz).2]
    conv_lhs => rw [e2]
    exact BitVec.sub_zero _

theorem sltu_one (W : Word) : BinOp.eval .sltu W 1#64 = BitVec.ofNat 64 (if W.toNat = 0 then 1 else 0) := by
  rw [bo_sltu]
  have h1 : (1#64 : Word).toNat = 1 := rfl
  by_cases hz : W.toNat = 0
  · rw [if_pos hz, if_pos (by rw [hz, h1]; decide)]
  · rw [if_neg hz, if_neg (by rw [h1]; omega)]

/-- The two addresses of `H[k - 1]` (words 62, 63). -/
theorem b7_addr (SB k : Nat) (hk : 1 ≤ k) (hSB : SB + 16 * k < 2 ^ 64) :
    BitVec.ofNat 64 SB + BitVec.ofNat 64 k <<< 4 + 0xfffffffffffffff0#64 =
        BitVec.ofNat 64 (SB + 16 * (k - 1)) ∧
      BitVec.ofNat 64 SB + BitVec.ofNat 64 k <<< 4 + 0xfffffffffffffff8#64 =
        BitVec.ofNat 64 (SB + 16 * (k - 1) + 8) := by
  rw [bv_ofNat_shl k 4 (by decide) (by omega), bv_ofNat_add]
  constructor
  · rw [show SB + k * 2 ^ 4 = SB + 16 * (k - 1) + 16 by omega]; exact bv_ofNat_add_neg16 (by omega)
  · rw [show SB + k * 2 ^ 4 = SB + 16 * (k - 1) + 8 + 8 by omega]; exact bv_ofNat_add_neg8 (by omega)

theorem hout_words {s : MachineState} {ans : BitVec 256}
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    s.getMem 0x1040#64 = ans.extractLsb' 0 64 ∧ s.getMem 0x1048#64 = ans.extractLsb' 64 64 ∧
      s.getMem 0x1050#64 = ans.extractLsb' 128 64 ∧ s.getMem 0x1058#64 = ans.extractLsb' 192 64 :=
  ⟨hm0, hm1, hm2, hm3⟩

theorem merkle_w1 (ans : BitVec 256) : ans.extractLsb' 0 64 = (merkleWords ans).1 := rfl

theorem merkle_w2 (ans : BitVec 256) :
    ((ans.extractLsb' 64 64 <<< 6) >>> 6) |||
      (rv64_remu (rv64_remu (ans.extractLsb' 128 64) 35#64 + (rv64_remu (ans.extractLsb' 192 64) 35#64 <<< 4))
        35#64 <<< 58) = (merkleWords ans).2 := by
  rw [loNodeM_hi_rv64, quintOf_rv64]; rfl

theorem merkle_flat (ans : BitVec 256) :
    F5d.flat (merkleWords ans) = (merkleWords ans).1.toNat + 2 ^ 64 * (merkleWords ans).2.toNat := rfl

/-! ### The head (words 0 to 44), the subtraction and the split (59 to 82), the tail (92 to 108) -/

theorem b0_x28 (s : MachineState) (ans : BitVec 256) (q : Word)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64) :
    (dnSymB0.res.st.toState s q).getReg .x28 =
      BitVec.ofNat 64 ((F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 % 2 ^ 64) := by
  have e0 : s.getMem 0x1040#64 = ans.extractLsb' 0 64 := hm0
  simp only [SymState.toState_getReg, dnSymB0.res, RegFile.get, E.eval, bo_add, e0, merkle_w1]
  rw [merkle_flat]
  exact xm1_lo _ _

theorem b0_x29 (s : MachineState) (ans : BitVec 256) (q : Word)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    (dnSymB0.res.st.toState s q).getReg .x29 =
      BitVec.ofNat 64 ((F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 / 2 ^ 64) := by
  obtain ⟨e0, e1, e2, e3⟩ := hout_words hm0 hm1 hm2 hm3
  have hslt : BinOp.eval .sltu (s.getMem 0x1040#64) 1#64 =
      BitVec.ofNat 64 (if (merkleWords ans).1.toNat = 0 then 1 else 0) := by
    rw [e0, merkle_w1]; exact sltu_one _
  simp only [SymState.toState_getReg, dnSymB0.res, RegFile.get, E.eval]
  rw [hslt]
  simp only [bo_sub, bo_or, bo_srl, bo_sll, bo_remu, bo_add, sh_4, sh_6, sh_58, e1, e2, e3]
  rw [merkle_w2, merkle_flat]
  exact xm1_hi _ _

theorem b0_x6 (s : MachineState) (l : Fin 4) (TCh : Nat) (q : Word)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (hrow : ∀ a : Word, a.toNat = 0xfffb50 + 128 * l.val + 40 → s.getMem a = BitVec.ofNat 64 TCh) :
    (dnSymB0.res.st.toState s q).getReg .x6 = BitVec.ofNat 64 TCh := by
  have hl := l.isLt
  simp only [SymState.toState_getReg, dnSymB0.res, RegFile.get, E.eval, bo_sll, bo_add, ha0, sh_7]
  rw [bv_ofNat_shl l.val 7 (by decide) (by omega), bv_ofNat_add]
  exact hrow _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

theorem b0_x5 (s : MachineState) (l : Fin 4) (q : Word)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val) :
    (dnSymB0.res.st.toState s q).getReg .x5 = BitVec.ofNat 64 (0xfffb50 + 128 * l.val) := by
  have hl := l.isLt
  simp only [SymState.toState_getReg, dnSymB0.res, RegFile.get, E.eval, bo_sll, bo_add, ha0, sh_7]
  rw [bv_ofNat_shl l.val 7 (by decide) (by omega), bv_ofNat_add]
  congr 1
  omega

theorem b0_regs (s : MachineState) (q : Word) :
    RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s (dnSymB0.res.st.toState s q) :=
  SymState.regsPreserved (by decide) s _

theorem b0_pc (D : Word) (s : MachineState) (ans : BitVec 256) (l : Fin 4) (TCh : Nat) (hTCh : TCh < 2 ^ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64)
    (hrow : ∀ a : Word, a.toNat = 0xfffb50 + 128 * l.val + 40 → s.getMem a = BitVec.ofNat 64 TCh) :
    dnSymB0.res.pc.eval s + ((D + BitVec.ofNat 64 (4 * 0)) - 0x1000#64) =
      if (F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 / 2 ^ 64 < TCh
        then D + BitVec.ofNat 64 (4 * 27) else D + BitVec.ofNat 64 (4 * 24) := by
  have v29raw := b0_x29 s ans 0 hm0 hm1 hm2 hm3
  simp only [SymState.toState_getReg, dnSymB0.res, RegFile.get, E.eval] at v29raw
  have v6raw := b0_x6 s l TCh 0 ha0 hrow
  simp only [SymState.toState_getReg, dnSymB0.res, RegFile.get, E.eval] at v6raw
  have hY : (F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 / 2 ^ 64 < 2 ^ 64 := by
    generalize F5d.flat (merkleWords ans) = X
    omega
  simp only [dnSymB0.res]
  rw [E_eval_ite]
  refine pc_branch D _ _ _ ?_ 0 27 24 _ _ rfl rfl
  simp only [CmpOp.eval, E.eval]
  rw [v29raw, v6raw, bv_ofNat_ult hY hTCh, decide_eq_true_eq]

section blocks2
variable {image : Image} {D : Word} (hcode : CodeAt image D CODE_dense_eval)
include hcode

/-- `merkleWords` (radix-35 symbol at bit 58), `X - 1` on two words, the layer row, `bltu t4, t1, dn_inrange`
(words 0 to 23). -/
theorem dn_B0 (s : MachineState) (hpc : s.pc = D + BitVec.ofNat 64 (4 * 0)) (l : Fin 4) (ans : BitVec 256)
    (TCh : Nat) (hTCh : TCh < 2 ^ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64)
    (hrow : ∀ a : Word, a.toNat = 0xfffb50 + 128 * l.val + 40 → s.getMem a = BitVec.ofNat 64 TCh) :
    ∃ v, Steps image s 24 33 v ∧
      v.pc = (if (F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 / 2 ^ 64 < TCh
        then D + BitVec.ofNat 64 (4 * 27) else D + BitVec.ofNat 64 (4 * 24)) ∧
      v.getReg .x5 = BitVec.ofNat 64 (0xfffb50 + 128 * l.val) ∧
      v.getReg .x6 = BitVec.ofNat 64 TCh ∧
      v.getReg .x28 = BitVec.ofNat 64 ((F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 % 2 ^ 64) ∧
      v.getReg .x29 = BitVec.ofNat 64 ((F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 / 2 ^ 64) ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s v ∧ (∀ a, v.getMem a = s.getMem a) := by
  have hl := l.isLt
  have hobl : dnSymB0.res.obligs s := by
    simp only [Result.obligs, dnSymB0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, bo_sll, ha0, sh_7]
    rw [bv_ofNat_shl l.val 7 (by decide) (by omega), bv_ofNat_add]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> (try simp only [MEMORY_BYTES]) <;>
      omega
  have hst := symRun_reloc dnSymB0 dnIndepB0 (dnCode hcode 0 24 (by decide)) s hpc hobl
  exact ⟨_, Steps.of_eq hst rfl rfl,
    by rw [SymState.toState_pc]; exact b0_pc D s ans l TCh hTCh ha0 hm0 hm1 hm2 hm3 hrow,
    b0_x5 s l _ ha0, b0_x6 s l TCh _ ha0 hrow, b0_x28 s ans _ hm0, b0_x29 s ans _ hm0 hm1 hm2 hm3,
    b0_regs s _, SymState.memEq_of_nil rfl s _⟩

/-- `bne t4, t1, dn_fail` (word 24). -/
theorem dn_B1 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 24)) (rh TCh : Nat)
    (hrh : rh < 2 ^ 64) (hTCh : TCh < 2 ^ 64)
    (h29 : u.getReg .x29 = BitVec.ofNat 64 rh) (h6 : u.getReg .x6 = BitVec.ofNat 64 TCh) :
    Steps image u 1 1
      (u.setPC (if rh = TCh then D + BitVec.ofNat 64 (4 * 25) else D + BitVec.ofNat 64 (4 * 106))) := by
  refine steps_pc_only dnSymB1 dnIndepB1 (dnCode hcode 24 1 (by decide)) u hpc rfl _ ?_
  simp only [dnSymB1.res]
  rw [E_eval_ite, pc_branch D _ _ (¬ rh = TCh) (by simp [CmpOp.eval, E.eval, h29, h6, bv_ofNat_bne hrh hTCh])
    24 106 25 _ _ rfl rfl, ite_not]

/-- `T·C` low word, `bgeu t3, t2, dn_fail` (words 25, 26). -/
theorem dn_B2 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 25)) (row rl TCl : Nat)
    (hrow : row + 40 ≤ 2 ^ 24) (hal : row % 8 = 0) (hrl : rl < 2 ^ 64) (hTCl : TCl < 2 ^ 64)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 row) (h28 : u.getReg .x28 = BitVec.ofNat 64 rl)
    (hm : u.getMem (BitVec.ofNat 64 row + 32#64) = BitVec.ofNat 64 TCl) :
    ∃ v, Steps image u 2 2 v ∧
      v.pc = (if TCl ≤ rl then D + BitVec.ofNat 64 (4 * 106) else D + BitVec.ofNat 64 (4 * 27)) ∧
      v.getReg .x7 = BitVec.ofNat 64 TCl ∧
      RegsPreserved [.x7] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hobl : dnSymB2.res.obligs u := by
    simp only [Result.obligs, dnSymB2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]
    apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  have hst := symRun_reloc dnSymB2 dnIndepB2 (dnCode hcode 25 2 (by decide)) u hpc hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dnSymB2.res]
    rw [E_eval_ite]
    refine pc_branch D _ _ _ ?_ 25 106 27 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, bo_add]
    rw [h5, hm, h28, bv_ofNat_uge hrl hTCl, decide_eq_true_eq]
  · simp only [SymState.toState_getReg, dnSymB2.res, RegFile.get, E.eval, bo_add, h5, hm]

/-- The label `(X - 1) mod 2^P`, `beq a1, zero, dn_rank` (words 27 to 32). -/
theorem dn_B3 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 27)) (row rl P : Nat)
    (ct : Bool) (hrow : row + 96 ≤ 2 ^ 24) (hal : row % 8 = 0) (hrl : rl < 2 ^ 64) (hP : 1 ≤ P) (hP64 : P < 64)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 row) (h28 : u.getReg .x28 = BitVec.ofNat 64 rl)
    (h11 : u.getReg .x11 = if ct then 1#64 else 0#64)
    (hm : u.getMem (BitVec.ofNat 64 row + 88#64) = BitVec.ofNat 64 P) :
    ∃ v, Steps image u 6 6 v ∧
      v.pc = (if ct = false then D + BitVec.ofNat 64 (4 * 34) else D + BitVec.ofNat 64 (4 * 33)) ∧
      v.getReg .x30 = BitVec.ofNat 64 P ∧ v.getReg .x31 = BitVec.ofNat 64 (rl % 2 ^ P) ∧
      RegsPreserved [.x30, .x31] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hobl : dnSymB3.res.obligs u := by
    simp only [Result.obligs, dnSymB3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]
    apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  have hst := symRun_reloc dnSymB3 dnIndepB3 (dnCode hcode 27 6 (by decide)) u hpc hobl
  have hpow : 2 ^ P < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hP64
  have hmask : BitVec.ofNat 64 1 <<< ((BitVec.ofNat 64 P).toNat % 64) + 0xffffffffffffffff#64 =
      BitVec.ofNat 64 (2 ^ P - 1) := by
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hP64, bv_ofNat_shl 1 P hP64 (by omega), Nat.one_mul]
    have := bv_add_neg_one (n := 2 ^ P - 1) (by omega)
    rwa [show 2 ^ P - 1 + 1 = 2 ^ P by have := Nat.one_le_two_pow (n := P); omega] at this
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dnSymB3.res]
    rw [E_eval_ite]
    refine pc_branch D _ _ _ ?_ 27 34 33 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval]
    rw [h11]
    cases ct <;> decide
  · simp only [SymState.toState_getReg, dnSymB3.res, RegFile.get, E.eval, bo_add, h5, hm]
  · simp only [SymState.toState_getReg, dnSymB3.res, RegFile.get, E.eval, bo_add, bo_and, bo_sll, h5, hm,
      h28]
    rw [hmask]
    apply BitVec.eq_of_toNat_eq
    rw [bv_and_mask_toNat _ P hP64, bv_ofNat_toNat_of_lt hrl,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity)) hpow)]

/-- `bne t6, a2, dn_fail` (word 33). -/
theorem dn_B4 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 33)) (lab tg : Nat)
    (hlab : lab < 2 ^ 64) (htg : tg < 2 ^ 64)
    (h31 : u.getReg .x31 = BitVec.ofNat 64 lab) (h12 : u.getReg .x12 = BitVec.ofNat 64 tg) :
    Steps image u 1 1
      (u.setPC (if lab = tg then D + BitVec.ofNat 64 (4 * 34) else D + BitVec.ofNat 64 (4 * 106))) := by
  refine steps_pc_only dnSymB4 dnIndepB4 (dnCode hcode 33 1 (by decide)) u hpc rfl _ ?_
  simp only [dnSymB4.res]
  rw [E_eval_ite, pc_branch D _ _ (¬ lab = tg) (by simp [CmpOp.eval, E.eval, h31, h12, bv_ofNat_bne hlab htg])
    33 106 34 _ _ rfl rfl, ite_not]

/-- The rank `(X - 1) >> P` on two words, the search's set-up (words 34 to 44). -/
theorem dn_B5 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 34)) (row rl rh P lab SB u0 m : Nat)
    (hrow : row + 80 ≤ 2 ^ 24) (hal : row % 8 = 0) (hrl : rl < 2 ^ 64) (hrh : rh < 2 ^ 64)
    (hP : P = 14 ∨ P = 15 ∨ P = 16) (hlab : lab < 2 ^ 64) (hu0 : u0 < 2 ^ 32) (hm1 : 1 ≤ m) (hm32 : m < 2 ^ 32)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 row) (h28 : u.getReg .x28 = BitVec.ofNat 64 rl)
    (h29 : u.getReg .x29 = BitVec.ofNat 64 rh) (h30 : u.getReg .x30 = BitVec.ofNat 64 P)
    (h31 : u.getReg .x31 = BitVec.ofNat 64 lab)
    (hm7 : u.getMem (BitVec.ofNat 64 row + 56#64) = BitVec.ofNat 64 SB)
    (hm9 : u.getMem (BitVec.ofNat 64 row + 72#64) = BitVec.ofNat 64 (u0 + 2 ^ 32 * m)) :
    ∃ v, Steps image u 11 11 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 45) ∧
      v.getReg .x11 = BitVec.ofNat 64 lab ∧
      v.getReg .x28 = BitVec.ofNat 64 ((rh * 2 ^ 64 + rl) / 2 ^ P % 2 ^ 64) ∧
      v.getReg .x29 = BitVec.ofNat 64 ((rh * 2 ^ 64 + rl) / 2 ^ P / 2 ^ 64) ∧
      v.getReg .x13 = BitVec.ofNat 64 SB ∧ v.getReg .x14 = BitVec.ofNat 64 0 ∧
      v.getReg .x15 = BitVec.ofNat 64 (m - 1) ∧
      RegsPreserved [.x6, .x7, .x11, .x13, .x14, .x15, .x28, .x29] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hP64 : P < 64 := by omega
  have hobl : dnSymB5.res.obligs u := by
    simp only [Result.obligs, dnSymB5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]
    repeat' apply And.intro
    all_goals first
      | (apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega)
      | (simp only [BitVec.toNat_ofNat]; omega)
  have hst := symRun_reloc dnSymB5 dnIndepB5 (dnCode hcode 34 11 (by decide)) u hpc hobl
  obtain ⟨hlo, hhi⟩ := rank_words P rl rh hP hrl hrh
  have hshP : (BitVec.ofNat 64 P).toNat % 64 = P := by rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hP64]
  have hsh64 : (64#64 - BitVec.ofNat 64 P).toNat % 64 = 64 - P := by
    rw [bv_ofNat_sub (by omega) (by decide), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hpowP : 2 ^ P * 2 ^ (64 - P) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  have ha : rl / 2 ^ P < 2 ^ (64 - P) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, hpowP]; exact hrl
  have hb : rh % 2 ^ P * 2 ^ (64 - P) < 2 ^ 64 := by
    rw [← hpowP]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
  have hm9' : (u0 + 2 ^ 32 * m) / 2 ^ 32 % 2 ^ 32 = m - 1 + 1 := by omega
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dnSymB5.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymB5.res, RegFile.get, E.eval, h31]
  · simp only [SymState.toState_getReg, dnSymB5.res, RegFile.get, E.eval, bo_or, bo_srl, bo_sll, bo_sub,
      h28, h29, h30]
    rw [hshP, hsh64, bv_ofNat_shr rl P hrl, bv_shl_trunc rh (64 - P) (by omega),
      show 64 - (64 - P) = P by omega, bv_or_shift_eq_add ha (by omega) hb, hlo]
  · simp only [SymState.toState_getReg, dnSymB5.res, RegFile.get, E.eval, bo_srl, h29, h30]
    rw [hshP, bv_ofNat_shr rh P hrh, hhi]
  · simp only [SymState.toState_getReg, dnSymB5.res, RegFile.get, E.eval, bo_add, h5, hm7]
  · (simp only [SymState.toState_getReg, dnSymB5.res, RegFile.get, E.eval]) <;> rfl
  · simp only [SymState.toState_getReg, dnSymB5.res, RegFile.get, E.eval, bo_add, uo_ldwu4, h5, hm9]
    rw [ew32_hi _ (by omega), hm9', bv_add_neg_one (by omega)]

/-- `beq a4, zero, dn_split` (word 59). -/
theorem dn_B6 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 59)) (k : Nat)
    (hk : k < 2 ^ 64) (h14 : u.getReg .x14 = BitVec.ofNat 64 k) :
    Steps image u 1 1
      (u.setPC (if k = 0 then D + BitVec.ofNat 64 (4 * 68) else D + BitVec.ofNat 64 (4 * 60))) := by
  refine steps_pc_only dnSymB6 dnIndepB6 (dnCode hcode 59 1 (by decide)) u hpc rfl _ ?_
  simp only [dnSymB6.res]
  rw [E_eval_ite]
  refine pc_branch D _ _ _ ?_ 59 68 60 _ _ rfl rfl
  simp only [CmpOp.eval, E.eval]
  rw [h14, bv_ofNat_beq (a := k) (b := 0) hk (by decide), decide_eq_true_eq]

/-- Subtract `H[k - 1]` from the rank (words 60 to 67). -/
theorem dn_B7 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 60)) (SB k rl rh Hl Hh : Nat)
    (hk : 1 ≤ k) (hSB : SB + 16 * k ≤ 2 ^ 24) (hal : SB % 8 = 0) (hk32 : k < 2 ^ 32)
    (hrl : rl < 2 ^ 64) (hrh : rh < 2 ^ 64) (hHl : Hl < 2 ^ 64) (hHh : Hh < 2 ^ 64)
    (hle : Hh * 2 ^ 64 + Hl ≤ rh * 2 ^ 64 + rl)
    (h13 : u.getReg .x13 = BitVec.ofNat 64 SB) (h14 : u.getReg .x14 = BitVec.ofNat 64 k)
    (h28 : u.getReg .x28 = BitVec.ofNat 64 rl) (h29 : u.getReg .x29 = BitVec.ofNat 64 rh)
    (hmL : ∀ a : Word, a.toNat = SB + 16 * (k - 1) → u.getMem a = BitVec.ofNat 64 Hl)
    (hmH : ∀ a : Word, a.toNat = SB + 16 * (k - 1) + 8 → u.getMem a = BitVec.ofNat 64 Hh) :
    ∃ v, Steps image u 8 8 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 68) ∧
      v.getReg .x28 = BitVec.ofNat 64 ((rh * 2 ^ 64 + rl - (Hh * 2 ^ 64 + Hl)) % 2 ^ 64) ∧
      v.getReg .x29 = BitVec.ofNat 64 ((rh * 2 ^ 64 + rl - (Hh * 2 ^ 64 + Hl)) / 2 ^ 64) ∧
      RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hobl : dnSymB7.res.obligs u := by
    simp only [Result.obligs, dnSymB7.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, bo_add, bo_sll, h13, h14,
      sh_4]
    rw [(b7_addr SB k hk (by omega)).1, (b7_addr SB k hk (by omega)).2]
    repeat' apply And.intro
    all_goals (apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;>
      (try simp only [MEMORY_BYTES]) <;> omega)
  have hst := symRun_reloc dnSymB7 dnIndepB7 (dnCode hcode 60 8 (by decide)) u hpc hobl
  set v := dnSymB7.res.st.toState u (dnSymB7.res.pc.eval u + ((D + BitVec.ofNat 64 (4 * 60)) - 0x1000#64))
    with hv
  have v30 : v.getReg .x30 = BitVec.ofNat 64 Hl := by
    rw [hv]
    simp only [SymState.toState_getReg, dnSymB7.res, RegFile.get, E.eval, bo_add, bo_sll, h13, h14, sh_4]
    rw [(b7_addr SB k hk (by omega)).1]
    exact hmL _ (bv_ofNat_toNat_of_lt (by omega))
  have v31 : v.getReg .x31 = BitVec.ofNat 64 Hh := by
    rw [hv]
    simp only [SymState.toState_getReg, dnSymB7.res, RegFile.get, E.eval, bo_add, bo_sll, h13, h14, sh_4]
    rw [(b7_addr SB k hk (by omega)).2]
    exact hmH _ (bv_ofNat_toNat_of_lt (by omega))
  have v30raw := v30
  rw [hv] at v30raw
  simp only [SymState.toState_getReg, dnSymB7.res, RegFile.get, E.eval] at v30raw
  have v31raw := v31
  rw [hv] at v31raw
  simp only [SymState.toState_getReg, dnSymB7.res, RegFile.get, E.eval] at v31raw
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · rw [hv]; simp only [SymState.toState_pc, dnSymB7.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · rw [hv]
    simp only [SymState.toState_getReg, dnSymB7.res, RegFile.get, E.eval]
    rw [v30raw, h28, bo_sub]
    by_cases hb : rl < Hl
    · obtain ⟨_, e1, _⟩ := sub128_borrow rl rh Hl Hh hrl hHl hle hb
      rw [bv_ofNat_sub_borrow hb hHl, e1]
    · obtain ⟨_, e1, _⟩ := sub128_noborrow rl rh Hl Hh hrl hHl hle (by omega)
      rw [bv_ofNat_sub (by omega) hrl, e1]
  · rw [hv]
    simp only [SymState.toState_getReg, dnSymB7.res, RegFile.get, E.eval]
    rw [v30raw, v31raw, h28, h29, bo_sub, bo_sub, bo_sltu, bv_ofNat_toNat_of_lt hrl, bv_ofNat_toNat_of_lt hHl]
    by_cases hb : rl < Hl
    · obtain ⟨hh, _, e2⟩ := sub128_borrow rl rh Hl Hh hrl hHl hle hb
      rw [if_pos hb, bv_ofNat_sub (show Hh ≤ rh by omega) hrh, bv_ofNat_sub (show 1 ≤ rh - Hh by omega)
        (by omega), e2]
    · obtain ⟨hh, _, e2⟩ := sub128_noborrow rl rh Hl Hh hrl hHl hle (by omega)
      rw [if_neg hb, bv_ofNat_sub hh hrh, bv_ofNat_sub (show 0 ≤ rh - Hh by omega) (by omega), e2]

end blocks2
/-! ### The split (words 68 to 82, cut before the table read), the two halves' set-up, the end -/

shrincs_block dnSymB8a := symRun {} (dnBlk 68 13) 0x1000#64 15

theorem dnIndepB8a : allPcIndep (dnBlk 68 13) = true := by decide

section blocks3
variable {image : Image} {D : Word} (hcode : CodeAt image D CODE_dense_eval)
include hcode

/-- `u = k + u₀`, `s - u`, `a`, `b`, the stride, the count base and the virtual column for `n(b, s - u)` (words 68 to 80; one `mul`). -/
theorem dn_B8a (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 68))
    (row k u0 m S L ST CB : Nat) (hrow : row + 88 ≤ 2 ^ 24) (hal : row % 8 = 0)
    (hk : k < 2 ^ 32) (hu0 : u0 < 2 ^ 32) (hm : m < 2 ^ 32) (hS : S < 2 ^ 32) (hL : L < 2 ^ 32)
    (hsu : k + u0 ≤ S) (hST : ST < 2 ^ 32) (hCB : CB < 2 ^ 32)
    (haddr : CB + (L - L / 2) * ST + 8 * (S - (k + u0)) < 2 ^ 64)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 row) (h14 : u.getReg .x14 = BitVec.ofNat 64 k)
    (hm72 : u.getMem (BitVec.ofNat 64 row + 72#64) = BitVec.ofNat 64 (u0 + 2 ^ 32 * m))
    (hm80 : u.getMem (BitVec.ofNat 64 row + 80#64) = BitVec.ofNat 64 S)
    (hm16 : u.getMem (BitVec.ofNat 64 row + 16#64) = BitVec.ofNat 64 L)
    (hm64 : u.getMem (BitVec.ofNat 64 row + 64#64) = BitVec.ofNat 64 ST)
    (hm48 : u.getMem (BitVec.ofNat 64 row + 48#64) = BitVec.ofNat 64 CB) :
    ∃ v, Steps image u 13 16 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 81) ∧
      v.getReg .x14 = BitVec.ofNat 64 (k + u0) ∧ v.getReg .x16 = BitVec.ofNat 64 (S - (k + u0)) ∧
      v.getReg .x17 = BitVec.ofNat 64 (L - L / 2) ∧ v.getReg .x15 = BitVec.ofNat 64 (L / 2) ∧
      v.getReg .x7 = BitVec.ofNat 64 ST ∧ v.getReg .x5 = BitVec.ofNat 64 CB ∧
      v.getReg .x6 = BitVec.ofNat 64 (CB + (L - L / 2) * ST + 8 * (S - (k + u0))) ∧
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17, .x30] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hobl : dnSymB8a.res.obligs u := by
    simp only [Result.obligs, dnSymB8a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]
    repeat' apply And.intro
    all_goals first
      | (apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega)
      | (simp only [BitVec.toNat_ofNat]; omega)
  have hst := symRun_reloc dnSymB8a dnIndepB8a (dnCode hcode 68 13 (by decide)) u hpc hobl
  have hu0' : (u0 + 2 ^ 32 * m) % 2 ^ 32 = u0 := by omega
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dnSymB8a.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymB8a.res, RegFile.get, E.eval, bo_add, uo_ldwu0, h5, h14, hm72]
    rw [ew32_lo _ (by omega), hu0', bv_ofNat_add]
  · simp only [SymState.toState_getReg, dnSymB8a.res, RegFile.get, E.eval, bo_add, bo_sub, uo_ldwu0, h5, h14,
      hm72, hm80]
    rw [ew32_lo _ (by omega), hu0', bv_ofNat_add, bv_ofNat_sub hsu (by omega)]
  · simp only [SymState.toState_getReg, dnSymB8a.res, RegFile.get, E.eval, bo_add, bo_sub, bo_srl, h5, hm16,
      sh_1]
    rw [bv_ofNat_shr L 1 (by omega), pow_one, bv_ofNat_sub (Nat.div_le_self L 2) (by omega)]
  · simp only [SymState.toState_getReg, dnSymB8a.res, RegFile.get, E.eval, bo_add, bo_srl, h5, hm16, sh_1]
    rw [bv_ofNat_shr L 1 (by omega), pow_one]
  · simp only [SymState.toState_getReg, dnSymB8a.res, RegFile.get, E.eval, bo_add, h5, hm64]
  · simp only [SymState.toState_getReg, dnSymB8a.res, RegFile.get, E.eval, bo_add, h5, hm48]
  · simp only [SymState.toState_getReg, dnSymB8a.res, RegFile.get, E.eval, bo_add, bo_sub, bo_srl, bo_sll,
      bo_mul, uo_ldwu0, h5, h14, hm72, hm80, hm16, hm64, hm48, sh_1, sh_3]
    rw [ew32_lo _ (by omega), hu0', bv_ofNat_add, bv_ofNat_sub hsu (by omega), bv_ofNat_shr L 1 (by omega),
      pow_one, bv_ofNat_sub (Nat.div_le_self L 2) (by omega), bv_ofNat_mul,
      bv_ofNat_shl _ 3 (by decide) (by omega), bv_ofNat_add, bv_ofNat_add]
    congr 1
    ring

/-- The supported divisor column, direct or reflected, followed by the division counter. -/
theorem dn_B8b (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 81)) (l : Fin 4) (j : Nat)
    (h1 : 1 ≤ denseB l) (hj : j ≤ denseU l) (hs : j ≤ foldSupport l (denseB l))
    (hd : DenseAt u) (h6 : u.getReg .x6 = BitVec.ofNat 64 (foldV l (denseB l) + 8 * j))
    (h16 : u.getReg .x16 = BitVec.ofNat 64 j) :
    ∃ v, Steps image u 10 10 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 83) ∧
      v.getReg .x30 = BitVec.ofNat 64 (cnt (htW l) (denseB l) j) ∧ v.getReg .x6 = BitVec.ofNat 64 64 ∧
      RegsPreserved [.x6, .x30, .x31] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  let z := foldSupport l (denseB l)
  have h := foldRead_of_dense hd l (denseB l) j h1 le_rfl hj
  have hv : foldV l (denseB l) < 2 ^ 25 := by fin_cases l <;> decide
  have hu := denseU_lt l
  obtain ⟨s1, p1, pc1⟩ := readBJump hcode u hpc
  obtain ⟨s2, p2, pc2, hrow⟩ := readBRow hcode s1 pc1 _ j (by omega) (by omega)
    ((p1.regs .x6 (by decide)).trans h6) ((p1.regs .x16 (by decide)).trans h16)
  have hmem2 := fun a => (p2.mem a).trans (p1.mem a)
  have hq := (p2.regs .x6 (by decide)).trans ((p1.regs .x6 (by decide)).trans h6)
  obtain ⟨s3, p3, pc3⟩ := readBMid hcode s2 pc2 _ _ _ (z / 2 < j) hrow hq (h.mid.after hmem2) h.right
  have hm3 := fun a => (p3.mem a).trans (hmem2 a)
  have hv3 := (p3.regs .x31 (by decide)).trans hrow
  have hq3 := (p3.regs .x6 (by decide)).trans hq
  have finish : ∃ t, ReadPath image [.x30] s3 t 4 ∧ t.pc = fpc D 82 ∧
      t.getReg .x30 = fw (cnt (htW l) (denseB l) j) := by
    by_cases hm : z / 2 < j
    · rw [if_pos hm] at pc3
      obtain ⟨b, hb, hc⟩ := h.mirror hm hs
      exact readBMirror hcode s3 pc3 _ _ b _ hv3 hq3 (hb.after hm3) (hc.after hm3)
    · rw [if_neg hm] at pc3
      obtain ⟨b, hb, hc⟩ := h.direct (Nat.le_of_not_gt hm)
      exact readBDirect hcode s3 pc3 _ _ b _ hv3 hq3 (hb.after hm3) (hc.after hm3)
  obtain ⟨s4, p4, pc4, hn⟩ := finish
  obtain ⟨t, p5, pc5, hinit⟩ := readBInit hcode s4 pc4
  have r2 : RegsPreserved [.x6, .x30, .x31] u s2 := p1.regs.trans p2.regs (by decide) (by decide)
  have r4 : RegsPreserved [.x6, .x30, .x31] u s4 := r2.trans (p3.join p4).regs (fun _ h => h) (by decide)
  exact ⟨t, (((p1.steps.trans p2.steps).trans p3.steps).trans p4.steps).trans p5.steps, pc5,
    (p5.regs .x30 (by decide)).trans hn, hinit, r4.trans p5.regs (by decide) (by decide),
    fun a => (p5.mem a).trans ((p4.mem a).trans (hm3 a))⟩

/-- Keep the right half's sum and length in `a0`, the ranks in `a3`, `a6`, the digit pointer (words 92 to 97). -/
theorem dn_B9 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 92)) (b su q rr : Nat)
    (hb : b < 2 ^ 32) (hsu : su < 2 ^ 32)
    (h17 : u.getReg .x17 = BitVec.ofNat 64 b) (h16 : u.getReg .x16 = BitVec.ofNat 64 su)
    (h28 : u.getReg .x28 = BitVec.ofNat 64 q) (h29 : u.getReg .x29 = BitVec.ofNat 64 rr) :
    ∃ v, Steps image u 6 6 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 98) ∧
      v.getReg .x10 = BitVec.ofNat 64 (su + b * 2 ^ 32) ∧ v.getReg .x16 = BitVec.ofNat 64 rr ∧
      v.getReg .x13 = BitVec.ofNat 64 q ∧ v.getReg .x17 = BitVec.ofNat 64 0x1500 ∧
      RegsPreserved [.x10, .x13, .x16, .x17] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dnSymB9 dnIndepB9 (dnCode hcode 92 6 (by decide)) u hpc
    (by simp [Result.obligs, dnSymB9.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dnSymB9.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymB9.res, RegFile.get, E.eval, bo_or, bo_sll, h17, h16, sh_32]
    rw [BitVec.or_comm, bv_or_shift_eq_add hsu (by decide) (by omega)]
  · simp only [SymState.toState_getReg, dnSymB9.res, RegFile.get, E.eval, h29]
  · simp only [SymState.toState_getReg, dnSymB9.res, RegFile.get, E.eval, h28]
  · (simp only [SymState.toState_getReg, dnSymB9.res, RegFile.get, E.eval]) <;> rfl

/-- `jal t3, dn_half` (word 98). -/
theorem dn_jal97 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 98)) :
    Steps image u 1 1 ((u.setReg .x28 (D + BitVec.ofNat 64 (4 * 99))).setPC (D + BitVec.ofNat 64 (4 * 109))) := by
  have hf : fetch image u = some (.base (.JAL .x28 44#21)) := by
    rw [CodeAt.fetch_at hcode 98 0x02c00e6f#32 rfl u hpc]; rfl
  have h := Steps.of_jal_x hf
  have e1 : u.pc + 4#64 = D + BitVec.ofNat 64 (4 * 99) := by rw [hpc, BitVec.add_assoc]; rfl
  have e2 : u.pc + signExtend21 44#21 = D + BitVec.ofNat 64 (4 * 109) := by rw [hpc, BitVec.add_assoc]; rfl
  rwa [e1, e2] at h

/-- `jal t3, dn_half` (word 103). -/
theorem dn_jal102 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 103)) :
    Steps image u 1 1 ((u.setReg .x28 (D + BitVec.ofNat 64 (4 * 104))).setPC (D + BitVec.ofNat 64 (4 * 109))) := by
  have hf : fetch image u = some (.base (.JAL .x28 24#21)) := by
    rw [CodeAt.fetch_at hcode 103 0x01800e6f#32 rfl u hpc]; rfl
  have h := Steps.of_jal_x hf
  have e1 : u.pc + 4#64 = D + BitVec.ofNat 64 (4 * 104) := by rw [hpc, BitVec.add_assoc]; rfl
  have e2 : u.pc + signExtend21 24#21 = D + BitVec.ofNat 64 (4 * 109) := by rw [hpc, BitVec.add_assoc]; rfl
  rwa [e1, e2] at h

/-- The right half's rank, sum and length (words 99 to 102). -/
theorem dn_B10 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 99)) (b su rr : Nat)
    (hb : b < 2 ^ 32) (hsu : su < 2 ^ 32)
    (h16 : u.getReg .x16 = BitVec.ofNat 64 rr) (h10 : u.getReg .x10 = BitVec.ofNat 64 (su + b * 2 ^ 32)) :
    ∃ v, Steps image u 4 4 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 103) ∧
      v.getReg .x13 = BitVec.ofNat 64 rr ∧ v.getReg .x14 = BitVec.ofNat 64 su ∧
      v.getReg .x15 = BitVec.ofNat 64 b ∧
      RegsPreserved [.x13, .x14, .x15] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dnSymB10 dnIndepB10 (dnCode hcode 99 4 (by decide)) u hpc
    (by simp [Result.obligs, dnSymB10.res, Oblig.all])
  have hn : su + b * 2 ^ 32 < 2 ^ 64 := by omega
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dnSymB10.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dnSymB10.res, RegFile.get, E.eval, h16]
  · simp only [SymState.toState_getReg, dnSymB10.res, RegFile.get, E.eval, bo_sll, bo_srl, h10, sh_32]
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ 32 (by decide), bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt (by omega)]
    omega
  · simp only [SymState.toState_getReg, dnSymB10.res, RegFile.get, E.eval, bo_srl, h10, sh_32]
    rw [bv_ofNat_shr _ 32 hn]
    congr 1
    omega

/-- `a0 = 1` and return (words 104, 105). -/
theorem dn_B11 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 104)) :
    ∃ v, Steps image u 2 2 v ∧ v.pc = u.getReg .x1 &&& ~~~1#64 ∧ v.getReg .x10 = 1#64 ∧
      RegsPreserved [.x10] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dnSymB11 dnIndepB11 (dnCode hcode 104 1 (by decide)) u hpc
    (by simp [Result.obligs, dnSymB11.res, Oblig.all])
  set u1 := dnSymB11.res.st.toState u (dnSymB11.res.pc.eval u + ((D + BitVec.ofNat 64 (4 * 104)) - 0x1000#64))
    with hu1
  have hu1pc : u1.pc = D + BitVec.ofNat 64 (4 * 105) := by
    rw [hu1]; simp only [SymState.toState_pc, dnSymB11.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  have hreg : RegsPreserved [.x10] u u1 := SymState.regsPreserved (by decide) u _
  have hret := Steps.of_ret hcode 105 rfl u1 hu1pc
  refine ⟨u1.setPC (u1.getReg .x1 &&& ~~~1#64), Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change u1.getReg .x1 &&& ~~~1#64 = _
    rw [hreg .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hu1]
    (simp only [SymState.toState_getReg, dnSymB11.res, RegFile.get, E.eval]) <;> rfl
  · exact fun r hr => by rw [MachineState.getReg_setPC, hreg r hr]
  · exact fun a => by rw [MachineState.getMem_setPC, hu1, SymState.memEq_of_nil rfl u _ a]

/-- `dn_fail`: `a0 = a1 = 0` and return (words 106 to 108). -/
theorem dn_F (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 106)) :
    ∃ v, Steps image u 3 3 v ∧ v.pc = u.getReg .x1 &&& ~~~1#64 ∧ v.getReg .x10 = 0#64 ∧
      v.getReg .x11 = 0#64 ∧ RegsPreserved [.x10, .x11] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dnSymF dnIndepF (dnCode hcode 106 2 (by decide)) u hpc
    (by simp [Result.obligs, dnSymF.res, Oblig.all])
  set u1 := dnSymF.res.st.toState u (dnSymF.res.pc.eval u + ((D + BitVec.ofNat 64 (4 * 106)) - 0x1000#64))
    with hu1
  have hu1pc : u1.pc = D + BitVec.ofNat 64 (4 * 108) := by
    rw [hu1]; simp only [SymState.toState_pc, dnSymF.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  have hreg : RegsPreserved [.x10, .x11] u u1 := SymState.regsPreserved (by decide) u _
  have hret := Steps.of_ret hcode 108 rfl u1 hu1pc
  refine ⟨u1.setPC (u1.getReg .x1 &&& ~~~1#64), Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change u1.getReg .x1 &&& ~~~1#64 = _
    rw [hreg .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hu1]
    (simp only [SymState.toState_getReg, dnSymF.res, RegFile.get, E.eval]) <;> rfl
  · rw [MachineState.getReg_setPC, hu1]
    (simp only [SymState.toState_getReg, dnSymF.res, RegFile.get, E.eval]) <;> rfl
  · exact fun r hr => by rw [MachineState.getReg_setPC, hreg r hr]
  · exact fun a => by rw [MachineState.getMem_setPC, hu1, SymState.memEq_of_nil rfl u _ a]

end blocks3


/-! ### The routine: from word 68 (the two halves), from word 34 (the search), from its start -/

theorem layer_facts (l : Fin 4) :
    (htP l = 14 ∨ htP l = 15 ∨ htP l = 16) ∧ 1 ≤ denseA l ∧ denseA l + denseB l = htL l ∧
      htL l ≤ 23 ∧ splitLo l ≤ splitHi l ∧ splitHi l ≤ denseU l ∧ htTargetSum l - splitLo l ≤ denseU l ∧
      splitHi l ≤ htTargetSum l ∧ htTargetSum l < 1024 ∧ splitLo l < 1024 := by
  fin_cases l <;> decide

theorem bv_and_not_one (x : Word) (hlo : x.toNat % 2 = 0) : x &&& ~~~1#64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hbit, decide_true, Bool.true_and]
  cases bit with
  | zero =>
    simp only [Nat.testBit_zero, Nat.one_mod, decide_true, Bool.not_true, Bool.and_false]
    rw [BitVec.getLsbD, Nat.testBit_zero, hlo]; rfl
  | succ k' =>
    have h0 : Nat.testBit 1 (k' + 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos k'); simp at this; omega)]; rfl
    simp [h0]

theorem j28_self (s : MachineState) (v pc : Word) : ((s.setReg .x28 v).setPC pc).getReg .x28 = v := by
  rw [MachineState.getReg_setPC]; rfl

theorem j28_ne (s : MachineState) (v pc : Word) {r : Reg} (h : r ≠ .x28) :
    ((s.setReg .x28 v).setPC pc).getReg r = s.getReg r := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x28 r v h.symm]

theorem j28_mem (s : MachineState) (v pc a : Word) : ((s.setReg .x28 v).setPC pc).getMem a = s.getMem a := by
  rw [MachineState.getMem_setPC]; rfl

theorem j28_regs (s : MachineState) (v pc : Word) : RegsPreserved [.x28] s ((s.setReg .x28 v).setPC pc) :=
  fun r hr => j28_ne s v pc (fun h => hr (h ▸ List.mem_singleton_self _))

theorem rowF_2 {s : MachineState} (hro : RodataAt s) (l : Fin 4) :
    s.getMem (BitVec.ofNat 64 (0xfffb50 + 128 * l.val) + 16#64) = BitVec.ofNat 64 (htL l) := by
  simpa [htParamField] using rowField hro l ⟨2, by decide⟩ 16 rfl
theorem rowF_4 {s : MachineState} (hro : RodataAt s) (l : Fin 4) :
    s.getMem (BitVec.ofNat 64 (0xfffb50 + 128 * l.val) + 32#64) =
      BitVec.ofNat 64 (F5d.denseT l * layerCount l % 2 ^ 64) := by
  simpa [htParamField] using rowField hro l ⟨4, by decide⟩ 32 rfl
theorem rowF_5 {s : MachineState} (hro : RodataAt s) (l : Fin 4) :
    s.getMem (BitVec.ofNat 64 (0xfffb50 + 128 * l.val) + 40#64) =
      BitVec.ofNat 64 (F5d.denseT l * layerCount l / 2 ^ 64) := by
  simpa [htParamField] using rowField hro l ⟨5, by decide⟩ 40 rfl
theorem rowF_6 {s : MachineState} (hro : RodataAt s) (l : Fin 4) :
    s.getMem (BitVec.ofNat 64 (0xfffb50 + 128 * l.val) + 48#64) = BitVec.ofNat 64 (denseCountBase l) := by
  simpa [htParamField] using rowField hro l ⟨6, by decide⟩ 48 rfl
theorem rowF_7 {s : MachineState} (hro : RodataAt s) (l : Fin 4) :
    s.getMem (BitVec.ofNat 64 (0xfffb50 + 128 * l.val) + 56#64) = BitVec.ofNat 64 (denseSplitBase l) := by
  simpa [htParamField] using rowField hro l ⟨7, by decide⟩ 56 rfl
theorem rowF_8 {s : MachineState} (hro : RodataAt s) (l : Fin 4) :
    s.getMem (BitVec.ofNat 64 (0xfffb50 + 128 * l.val) + 64#64) = BitVec.ofNat 64 32 := by
  simpa [htParamField] using rowField hro l ⟨8, by decide⟩ 64 rfl
theorem rowF_9 {s : MachineState} (hro : RodataAt s) (l : Fin 4) :
    s.getMem (BitVec.ofNat 64 (0xfffb50 + 128 * l.val) + 72#64) =
      BitVec.ofNat 64 (splitLo l + 2 ^ 32 * splitM l) := by
  simpa [htParamField, splitM] using rowField hro l ⟨9, by decide⟩ 72 rfl
theorem rowF_10 {s : MachineState} (hro : RodataAt s) (l : Fin 4) :
    s.getMem (BitVec.ofNat 64 (0xfffb50 + 128 * l.val) + 80#64) = BitVec.ofNat 64 (htTargetSum l) := by
  simpa [htParamField] using rowField hro l ⟨10, by decide⟩ 80 rfl
theorem rowF_11 {s : MachineState} (hro : RodataAt s) (l : Fin 4) :
    s.getMem (BitVec.ofNat 64 (0xfffb50 + 128 * l.val) + 88#64) = BitVec.ofNat 64 (htP l) := by
  simpa [htParamField] using rowField hro l ⟨11, by decide⟩ 88 rfl

theorem getD_append_left' {l l' : List Nat} {n : Nat} (h : n < l.length) :
    (l ++ l').getD n 0 = l.getD n 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {l l' : List Nat} {n : Nat} (h : l.length ≤ n) :
    (l ++ l').getD n 0 = l'.getD (n - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

section main
variable {image : Image} {D : Word} (hcode : CodeAt image D CODE_dense_eval)
include hcode

theorem ret_align (j : Nat) (hj : j ≤ 157) :
    (D + BitVec.ofNat 64 (4 * j)) &&& ~~~1#64 = D + BitVec.ofNat 64 (4 * j) := by
  have hbase_al := hcode.2.1
  have hbase_hi := hcode.2.2.1
  have hlen : CODE_dense_eval.length = 157 := rfl
  rw [hlen] at hbase_hi
  apply bv_and_not_one
  have h1 : 4 * j < 2 ^ 64 := by omega
  have hsum : D.toNat + 4 * j < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hsum]; omega

/-- From word 68: the split, the division, the two halves and the return. -/
theorem dn_mid (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 68)) (l : Fin 4) (kk q : Nat)
    (hkk : splitLo l + kk ≤ splitHi l)
    (hq : q < cnt (htW l) (denseA l) (splitLo l + kk) *
      cnt (htW l) (denseB l) (htTargetSum l - (splitLo l + kk)))
    (hro : RodataAt u) (hd : DenseAt u)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0xfffb50 + 128 * l.val))
    (h14 : u.getReg .x14 = BitVec.ofNat 64 kk)
    (h28 : u.getReg .x28 = BitVec.ofNat 64 (q % 2 ^ 64))
    (h29 : u.getReg .x29 = BitVec.ofNat 64 (q / 2 ^ 64)) :
    ∃ t st cyc, Steps image u st cyc t ∧
      st ≤ 627 + 20 * (htL l - 2) + 14 * htTargetSum l ∧ cyc ≤ 636 + 20 * (htL l - 2) + 14 * htTargetSum l ∧
      t.pc = u.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧
      (∀ c : Fin (htL l), t.getMem (BitVec.ofNat 64 (0x1500 + 8 * c.val)) =
        BitVec.ofNat 64 ((unrankAt (cnt (htW l)) (htW l) (denseA l) (denseB l) (htTargetSum l)
          (splitLo l + kk) q).getD c.val 0)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] u t ∧
      MemEqOutside [(0x1500, 0x1600)] u t := by
  obtain ⟨hP, ha1, hab, hL23, hlohi, hhiU, hsU, hhiS, hS, hlo⟩ := layer_facts l
  have hl := l.isLt
  have haB := denseA_le_denseB l
  have hU := denseU_lt l
  have hB := denseB_le l
  have hCBb := denseCountBase_ge l
  have hCBe := denseCount_end l
  have hSe := denseSplit_end l
  obtain ⟨hW1, hW2⟩ := dense_window
  have hCB8 := denseCountBase_mod8 l
  have hM := splitM_le l
  have hadef : htL l / 2 = denseA l := rfl
  have hbdef : htL l - htL l / 2 = denseB l := rfl
  set uu := splitLo l + kk with huu
  set Dv := cnt (htW l) (denseB l) (htTargetSum l - uu) with hDv
  have hA63 : cnt (htW l) (denseA l) uu < 2 ^ 63 := cnt_lt_pow63 l haB uu
  have hDv63 : Dv < 2 ^ 63 := cnt_lt_pow63 l le_rfl _
  have hDv0 : 0 < Dv := by
    rcases Nat.eq_zero_or_pos Dv with h | h
    · rw [h, Nat.mul_zero] at hq; omega
    · exact h
  have hqlt : q < 2 ^ 63 * Dv := lt_of_lt_of_le hq (Nat.mul_le_mul_right _ hA63.le)
  have hqh : q / 2 ^ 64 < Dv := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hq0 : q / Dv < cnt (htW l) (denseA l) uu := by rw [Nat.div_lt_iff_lt_mul hDv0]; exact hq
  -- the split (words 68 to 80)
  have hS32 : htTargetSum l < 2 ^ 32 := by omega
  have hL32 : htL l < 2 ^ 32 := by omega
  obtain ⟨u1, hst1, hpc1, h1_14, h1_16, h1_17, h1_15, h1_7, h1_5, h1_6, hreg1, hmem1⟩ :=
    dn_B8a hcode u hpc (0xfffb50 + 128 * l.val) kk (splitLo l) (splitM l) (htTargetSum l) (htL l)
      32 (denseCountBase l) (by omega) (by omega) (by omega) (by omega) (by omega) hS32 hL32
      (by omega) (by omega) (by omega) (by omega) h5 h14
      (rowF_9 hro l) (rowF_10 hro l) (rowF_2 hro l) (rowF_8 hro l) (rowF_6 hro l)
  rw [show kk + splitLo l = uu by omega] at h1_14 h1_16 h1_6
  rw [hbdef] at h1_17
  rw [hadef] at h1_15
  -- Positivity of the divisor excludes the out-of-support case.
  have hsup : htTargetSum l - uu ≤ foldSupport l (denseB l) := by
    by_contra h
    have hz : cnt (htW l) (denseB l) (htTargetSum l - uu) = 0 :=
      cnt_eq_zero_of_lt (Nat.lt_of_not_ge h)
    change 0 < cnt (htW l) (denseB l) (htTargetSum l - uu) at hDv0
    omega
  obtain ⟨u2, hst2, hpc2, h2_30, h2_6, hreg2, hmem2⟩ :=
    dn_B8b hcode u1 hpc1 l (htTargetSum l - uu) (by omega) (by omega) hsup
      (hd.of_getMem_eq fun a _ _ => hmem1 a)
      (by simpa only [foldV, foldBase_eq, hbdef] using h1_6) h1_16
  -- the division (words 83 to 91)
  obtain ⟨hdi1, hdi2, hdi3, hdi4, hdi5⟩ :=
    divInv_init (Dv := Dv) (qh := q / 2 ^ 64) (ql := q % 2 ^ 64) (Nat.mod_lt _ (by decide)) hqh
  obtain ⟨u3, st3, hst3, hst3le, hpc3, h3_28, h3_29, hreg3, hmem3⟩ :=
    dn_div_loop hcode Dv q hDv0 hDv63 63 (q / 2 ^ 64) (q % 2 ^ 64) u2 le_rfl hdi1 hdi2
      (hdi3.trans (Nat.div_add_mod' q _)) hpc2 (h2_6.trans rfl)
      (by rw [hdi4, hreg2 .x28 (by decide), hreg1 .x28 (by decide), h28])
      (by rw [hdi5, hreg2 .x29 (by decide), hreg1 .x29 (by decide), h29]) h2_30
  -- set-up of the halves (words 92 to 97), the left half (98, then 109 to 130)
  have hsu32 : htTargetSum l - uu < 2 ^ 32 := by omega
  have hb32 : denseB l < 2 ^ 32 := by omega
  obtain ⟨u4, hst4, hpc4, h4_10, h4_16, h4_13, h4_17, hreg4, hmem4⟩ :=
    dn_B9 hcode u3 hpc3 (denseB l) (htTargetSum l - uu) (q / Dv) (q % Dv) hb32 hsu32
      (by rw [hreg3 .x17 (by decide), hreg2 .x17 (by decide), h1_17])
      (by rw [hreg3 .x16 (by decide), hreg2 .x16 (by decide), h1_16]) h3_28 h3_29
  have hj1 := dn_jal97 hcode u4 hpc4
  set u5 := (u4.setReg .x28 (D + BitVec.ofNat 64 (4 * 99))).setPC (D + BitVec.ofNat 64 (4 * 109)) with hu5
  have hmem05 : ∀ a, u5.getMem a = u.getMem a := fun a => by
    rw [hu5, j28_mem, hmem4, hmem3, hmem2, hmem1]
  have hr1 : RegsPreserved [.x5, .x6, .x7, .x10, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] u u1 :=
    hreg1.mono (by decide)
  have hr2 : RegsPreserved [.x5, .x6, .x7, .x10, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] u u2 :=
    hr1.trans hreg2 (fun _ h => h) (by decide)
  have hr3 : RegsPreserved [.x5, .x6, .x7, .x10, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] u u3 :=
    hr2.trans hreg3 (fun _ h => h) (by decide)
  have hr4 : RegsPreserved [.x5, .x6, .x7, .x10, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] u u4 :=
    hr3.trans hreg4 (fun _ h => h) (by decide)
  have hreg05 : RegsPreserved [.x5, .x6, .x7, .x10, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] u u5 :=
    hr4.trans (j28_regs u4 _ _) (fun _ h => h) (by decide)
  have r5 : ∀ r, r ≠ .x28 → u5.getReg r = u4.getReg r := fun r h => j28_ne u4 _ _ h
  obtain ⟨u6, st6, cyc6, hst6, hst6le, hcyc6le, hpc6, h6_17, hdig6, hreg6, hmem6⟩ :=
    dn_half hcode l (denseA l) uu (q / Dv) 0x1500 u5 ha1 haB (by omega) hq0
      (hd.of_getMem_eq fun a _ _ => hmem05 a) (by omega) (by decide) rfl
      (by rw [r5 .x15 (by decide), hreg4 .x15 (by decide), hreg3 .x15 (by decide), hreg2 .x15 (by decide), h1_15])
      (by rw [r5 .x14 (by decide), hreg4 .x14 (by decide), hreg3 .x14 (by decide), hreg2 .x14 (by decide), h1_14])
      (by rw [r5 .x13 (by decide), h4_13]) (by rw [r5 .x17 (by decide), h4_17])
      (by rw [r5 .x5 (by decide), hreg4 .x5 (by decide), hreg3 .x5 (by decide), hreg2 .x5 (by decide), h1_5])
      (by rw [r5 .x7 (by decide), hreg4 .x7 (by decide), hreg3 .x7 (by decide), hreg2 .x7 (by decide), h1_7])
  rw [hu5, j28_self, ret_align hcode 99 (by decide)] at hpc6
  -- the right half (99 to 103, then 109 to 130)
  obtain ⟨u7, hst7, hpc7, h7_13, h7_14, h7_15, hreg7, hmem7⟩ :=
    dn_B10 hcode u6 hpc6 (denseB l) (htTargetSum l - uu) (q % Dv) hb32 hsu32
      (by rw [hreg6 .x16 (by decide), r5 .x16 (by decide), h4_16])
      (by rw [hreg6 .x10 (by decide), r5 .x10 (by decide), h4_10])
  have hj2 := dn_jal102 hcode u7 hpc7
  set u8 := (u7.setReg .x28 (D + BitVec.ofNat 64 (4 * 104))).setPC (D + BitVec.ofNat 64 (4 * 109)) with hu8
  have r8 : ∀ r, r ≠ .x28 → u8.getReg r = u7.getReg r := fun r h => j28_ne u7 _ _ h
  have hmem68 : ∀ a, u8.getMem a = u6.getMem a := fun a => by rw [hu8, j28_mem, hmem7]
  have hd8 : DenseAt u8 := hd.of_getMem_eq fun a h1 _ => by
    rw [hmem68, hmem6 a (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; dsimp only; omega), hmem05]
  obtain ⟨u9, st9, cyc9, hst9, hst9le, hcyc9le, hpc9, _, hdig9, hreg9, hmem9⟩ :=
    dn_half hcode l (denseB l) (htTargetSum l - uu) (q % Dv) (0x1500 + 8 * denseA l) u8 (by omega) le_rfl
      (by omega) (Nat.mod_lt _ hDv0) hd8 (by omega) (by omega) rfl
      (by rw [r8 .x15 (by decide), h7_15]) (by rw [r8 .x14 (by decide), h7_14])
      (by rw [r8 .x13 (by decide), h7_13])
      (by rw [r8 .x17 (by decide), hreg7 .x17 (by decide), h6_17])
      (by rw [r8 .x5 (by decide), hreg7 .x5 (by decide), hreg6 .x5 (by decide), r5 .x5 (by decide),
        hreg4 .x5 (by decide), hreg3 .x5 (by decide), hreg2 .x5 (by decide), h1_5])
      (by rw [r8 .x7 (by decide), hreg7 .x7 (by decide), hreg6 .x7 (by decide), r5 .x7 (by decide),
        hreg4 .x7 (by decide), hreg3 .x7 (by decide), hreg2 .x7 (by decide), h1_7])
  rw [hu8, j28_self, ret_align hcode 104 (by decide)] at hpc9
  -- the end (104, 105)
  obtain ⟨t, hst10, hpc10, h10_10, hreg10, hmem10⟩ := dn_B11 hcode u9 hpc9
  -- the frame
  have hr6 : RegsPreserved [.x5, .x6, .x7, .x10, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] u u6 :=
    hreg05.trans hreg6 (fun _ h => h) (by decide)
  have hr7 : RegsPreserved [.x5, .x6, .x7, .x10, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] u u7 :=
    hr6.trans hreg7 (fun _ h => h) (by decide)
  have hr8 : RegsPreserved [.x5, .x6, .x7, .x10, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] u u8 :=
    hr7.trans (j28_regs u7 _ _) (fun _ h => h) (by decide)
  have hr9 : RegsPreserved [.x5, .x6, .x7, .x10, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] u u9 :=
    hr8.trans hreg9 (fun _ h => h) (by decide)
  have hreg_all : RegsPreserved [.x5, .x6, .x7, .x10, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] u t :=
    hr9.trans hreg10 (fun _ h => h) (by decide)
  have hlenL := (halfUnrank_spec (htW l) (denseA l) uu (q / Dv) hq0).1
  refine ⟨t, 13 + 10 + st3 + 6 + 1 + st6 + 4 + 1 + st9 + 2, 16 + 10 + st3 + 6 + 1 + cyc6 + 4 + 1 + cyc9 + 2,
    (((((((((hst1.trans hst2).trans hst3).trans hst4).trans hj1).trans hst6).trans hst7).trans hj2).trans
      hst9).trans hst10), by omega, by omega, ?_, h10_10, ?_, hreg_all, ?_⟩
  · rw [hpc10, hr9 .x1 (by decide)]
  · intro c
    rw [unrankAt_def, ← hDv]
    by_cases hca : c.val < denseA l
    · rw [getD_append_left' (by rw [hlenL]; exact hca), hmem10, hmem9 _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left; dsimp only
          rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hmem68]
      exact hdig6 c.val hca
    · rw [getD_append_right' (by rw [hlenL]; omega), hlenL, hmem10]
      have h9 := hdig9 (c.val - denseA l) (by have := c.isLt; omega)
      rwa [show 0x1500 + 8 * denseA l + 8 * (c.val - denseA l) = 0x1500 + 8 * c.val by omega] at h9
  · intro a ha
    have h0 := ha (0x1500, 0x1600) (by simp)
    rw [hmem10, hmem9 a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; dsimp only at h0 ⊢; omega), hmem68,
      hmem6 a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; dsimp only at h0 ⊢; omega), hmem05]

/-- From word 34: the rank, the search, the subtraction, then `dn_mid`. -/
theorem dn_back (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 34)) (l : Fin 4)
    (k : Nat) (hk : splitM l ≤ 2 ^ k) (rl rh lab : Nat)
    (hrl : rl < 2 ^ 64) (hrh : rh < 2 ^ 64) (hlab : lab < 2 ^ 64)
    (hr : (rh * 2 ^ 64 + rl) / 2 ^ htP l < layerCount l)
    (hro : RodataAt u) (hd : DenseAt u)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0xfffb50 + 128 * l.val))
    (h28 : u.getReg .x28 = BitVec.ofNat 64 rl) (h29 : u.getReg .x29 = BitVec.ofNat 64 rh)
    (h30 : u.getReg .x30 = BitVec.ofNat 64 (htP l)) (h31 : u.getReg .x31 = BitVec.ofNat 64 lab) :
    ∃ t st cyc, Steps image u st cyc t ∧
      st ≤ 648 + 12 * k + 20 * (htL l - 2) + 14 * htTargetSum l ∧
      cyc ≤ 657 + 12 * k + 20 * (htL l - 2) + 14 * htTargetSum l ∧
      t.pc = u.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 lab ∧
      (∀ c : Fin (htL l), t.getMem (BitVec.ofNat 64 (0x1500 + 8 * c.val)) =
        BitVec.ofNat 64 (unrank l ((rh * 2 ^ 64 + rl) / 2 ^ htP l) c)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] u t ∧
      MemEqOutside [(0x1500, 0x1600)] u t := by
  obtain ⟨hP, ha1, hab, hL23, hlohi, hhiU, hsU, hhiS, hS, hlo⟩ := layer_facts l
  have hl := l.isLt
  have hM := splitM_le l
  have hSB := denseSplitBase_props l
  set r := (rh * 2 ^ 64 + rl) / 2 ^ htP l with hrdef
  have hr128 : r < 2 ^ 128 := lt_trans hr (layerCount_lt_pow128 l)
  have hm1 : 1 ≤ splitM l := by unfold splitM; omega
  -- the rank (words 34 to 44)
  obtain ⟨u1, hst1, hpc1, h1_11, h1_28, h1_29, h1_13, h1_14, h1_15, hreg1, hmem1⟩ :=
    dn_B5 hcode u hpc (0xfffb50 + 128 * l.val) rl rh (htP l) lab (denseSplitBase l) (splitLo l) (splitM l)
      (by omega) (by omega) hrl hrh hP hlab (by omega) hm1 (by omega) h5 h28 h29 h30 h31
      (rowF_7 hro l) (rowF_9 hro l)
  -- the search (words 45 to 58)
  have hhi : splitLo l + (splitM l - 1) = splitHi l := by unfold splitM; omega
  obtain ⟨u2, kk, st2, hst2, hst2le, hpc2, h2_14, hkk, hpre, hpost, hreg2, hmem2⟩ :=
    dn_bs_loop hcode l r hr128 k 0 (splitM l - 1) u1 (Nat.zero_le _) (by omega) (by omega)
      (fun _ h => absurd h (Nat.not_lt_zero _)) (by rw [hhi, splitPrefix_hi]; exact hr)
      (hd.of_getMem_eq fun a _ _ => hmem1 a) hpc1 h1_13 h1_14 h1_15 h1_28 h1_29
  have hkkhi : splitLo l + kk ≤ splitHi l := by omega
  have hb1 : splitBefore l (splitLo l + kk) ≤ r := by
    rcases Nat.eq_zero_or_pos kk with h0 | h0
    · rw [h0, Nat.add_zero, splitBefore_lo]; exact Nat.zero_le _
    · rw [splitBefore_eq_splitPrefix l (by omega), show splitLo l + kk - 1 = splitLo l + (kk - 1) by omega]
      exact hpre (kk - 1) (by omega)
  obtain ⟨huS, hunr⟩ := unrankList_of_bracket l hb1 hpost
  have hq : r - splitBefore l (splitLo l + kk) < cnt (htW l) (denseA l) (splitLo l + kk) *
      cnt (htW l) (denseB l) (htTargetSum l - (splitLo l + kk)) := by
    have := splitPrefix_eq_add l huS
    rw [this] at hpost; omega
  have hmem02 : ∀ a, u2.getMem a = u.getMem a := fun a => by rw [hmem2, hmem1]
  have hreg02 : RegsPreserved [.x6, .x7, .x11, .x13, .x14, .x15, .x28, .x29, .x30] u u2 :=
    hreg1.trans hreg2 (by decide) (by decide)
  -- the rest, from word 68
  have hcont : ∀ (v : MachineState) (c : Nat), Steps image u c c v → c ≤ 21 + 12 * k →
      v.pc = D + BitVec.ofNat 64 (4 * 68) →
      v.getReg .x5 = BitVec.ofNat 64 (0xfffb50 + 128 * l.val) → v.getReg .x14 = BitVec.ofNat 64 kk →
      v.getReg .x11 = BitVec.ofNat 64 lab →
      v.getReg .x28 = BitVec.ofNat 64 ((r - splitBefore l (splitLo l + kk)) % 2 ^ 64) →
      v.getReg .x29 = BitVec.ofNat 64 ((r - splitBefore l (splitLo l + kk)) / 2 ^ 64) →
      RegsPreserved [.x6, .x7, .x11, .x13, .x14, .x15, .x28, .x29, .x30, .x31] u v →
      (∀ a, v.getMem a = u.getMem a) →
      ∃ t st cyc, Steps image u st cyc t ∧
        st ≤ 648 + 12 * k + 20 * (htL l - 2) + 14 * htTargetSum l ∧
        cyc ≤ 657 + 12 * k + 20 * (htL l - 2) + 14 * htTargetSum l ∧
        t.pc = u.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 lab ∧
        (∀ c : Fin (htL l), t.getMem (BitVec.ofNat 64 (0x1500 + 8 * c.val)) =
          BitVec.ofNat 64 (unrank l r c)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] u t ∧
        MemEqOutside [(0x1500, 0x1600)] u t := by
    intro v c hv hc hvpc hv5 hv14 hv11 hv28 hv29 hvreg hvmem
    obtain ⟨t, st, cyc, hst, hstle, hcycle, htpc, ht10, htdig, htreg, htmem⟩ :=
      dn_mid hcode v hvpc l kk (r - splitBefore l (splitLo l + kk)) hkkhi hq (rodataAt_of_memEq hro hvmem)
        (hd.of_getMem_eq fun a _ _ => hvmem a) hv5 hv14 hv28 hv29
    refine ⟨t, c + st, c + cyc, hv.trans hst, by omega, by omega, by rw [htpc, hvreg .x1 (by decide)], ht10,
      by rw [htreg .x11 (by decide), hv11], ?_, hvreg.trans htreg (by decide) (by decide),
      fun a ha => by rw [htmem a ha, hvmem]⟩
    intro c'
    rw [htdig c']
    show _ = BitVec.ofNat 64 ((unrankList l r).getD c'.val 0)
    rw [hunr]
  -- `beq a4, zero, dn_split` (59), then `H[k - 1]` (60 to 67) unless `k = 0`
  have hB6 := dn_B6 hcode u2 hpc2 kk (by omega) h2_14
  by_cases hk0 : kk = 0
  · rw [if_pos hk0] at hB6
    have hsb0 : splitBefore l (splitLo l + kk) = 0 := by rw [hk0, Nat.add_zero, splitBefore_lo]
    exact hcont _ (11 + st2 + 1) ((hst1.trans hst2).trans hB6) (by omega) rfl
      (by rw [MachineState.getReg_setPC, hreg02 .x5 (by decide), h5])
      (by rw [MachineState.getReg_setPC, h2_14])
      (by rw [MachineState.getReg_setPC, hreg2 .x11 (by decide), h1_11])
      (by rw [MachineState.getReg_setPC, hreg2 .x28 (by decide), h1_28, hsb0, Nat.sub_zero])
      (by rw [MachineState.getReg_setPC, hreg2 .x29 (by decide), h1_29, hsb0, Nat.sub_zero])
      (RegsPreserved.trans (c := [.x6, .x7, .x11, .x13, .x14, .x15, .x28, .x29, .x30, .x31]) hreg02
        (setPC_regsPreserved [] u2 _) (by decide) (by decide))
      (fun a => by rw [MachineState.getMem_setPC, hmem02])
  · rw [if_neg hk0] at hB6
    have hent := (hd l).2 (splitLo l + kk - 1) (by omega) (by omega)
    rw [show splitLo l + kk - 1 - splitLo l = kk - 1 by omega] at hent
    obtain ⟨hHl, hHh⟩ := hent
    have hH128 := splitPrefix_lt_pow128 l (splitLo l + kk - 1)
    have hsbH : splitBefore l (splitLo l + kk) = splitPrefix l (splitLo l + kk - 1) :=
      splitBefore_eq_splitPrefix l (by omega)
    rw [hsbH] at hb1 hcont
    generalize hHg : splitPrefix l (splitLo l + kk - 1) = H at hHl hHh hH128 hb1 hcont
    obtain ⟨u3, hst3, hpc3, h3_28, h3_29, hreg3, hmem3⟩ :=
      dn_B7 hcode (u2.setPC (D + BitVec.ofNat 64 (4 * 60))) rfl (denseSplitBase l) kk (r % 2 ^ 64) (r / 2 ^ 64)
        (H % 2 ^ 64) (H / 2 ^ 64) (by omega) (by omega) hSB.1 (by omega) (Nat.mod_lt _ (by decide))
        (by omega) (Nat.mod_lt _ (by decide)) (by omega) (by omega)
        (by rw [MachineState.getReg_setPC, hreg2 .x13 (by decide), h1_13])
        (by rw [MachineState.getReg_setPC, h2_14])
        (by rw [MachineState.getReg_setPC, hreg2 .x28 (by decide), h1_28])
        (by rw [MachineState.getReg_setPC, hreg2 .x29 (by decide), h1_29])
        (getMem_of_toNat (by omega) (by rw [MachineState.getMem_setPC, hmem02, bv_ofNat_mod64]; exact hHl))
        (getMem_of_toNat (by omega) (by rw [MachineState.getMem_setPC, hmem02]; exact hHh))
    have e1 : r / 2 ^ 64 * 2 ^ 64 + r % 2 ^ 64 = r := Nat.div_add_mod' r _
    have e2 : H / 2 ^ 64 * 2 ^ 64 + H % 2 ^ 64 = H := Nat.div_add_mod' H _
    rw [e1, e2] at h3_28 h3_29
    exact hcont u3 (11 + st2 + 1 + 8) (((hst1.trans hst2).trans hB6).trans hst3) (by omega) hpc3
      (by rw [hreg3 .x5 (by decide), MachineState.getReg_setPC, hreg02 .x5 (by decide), h5])
      (by rw [hreg3 .x14 (by decide), MachineState.getReg_setPC, h2_14])
      (by rw [hreg3 .x11 (by decide), MachineState.getReg_setPC, hreg2 .x11 (by decide), h1_11])
      h3_28 h3_29
      (RegsPreserved.trans (c := [.x6, .x7, .x11, .x13, .x14, .x15, .x28, .x29, .x30, .x31])
        (RegsPreserved.trans (c := [.x6, .x7, .x11, .x13, .x14, .x15, .x28, .x29, .x30, .x31]) hreg02
          (setPC_regsPreserved [] u2 _) (by decide) (by decide)) hreg3 (by decide) (by decide))
      (fun a => by rw [hmem3, MachineState.getMem_setPC, hmem02])

end main

/-! ### The whole routine -/

theorem rp_setPC {c : List Reg} {s t : MachineState} (h : RegsPreserved c s t) (p : Word) :
    RegsPreserved c s (t.setPC p) := fun r hr => by rw [MachineState.getReg_setPC]; exact h r hr

theorem rp_then {c c' : List Reg} {s t u : MachineState} (h1 : RegsPreserved c s t) (h2 : RegsPreserved c' t u)
    (hc : c'.all (fun r => c.contains r) = true) : RegsPreserved c s u :=
  h1.trans h2 (fun _ h => h) (fun r hr => reg_mem_of_subset hc hr)

/-- What `dense_eval` does, from `s` to `t` in `st` steps and `cyc` cycles: return, frame, and on an accepted
word the label and the digits (cost by `k`, the search depth), on a rejected word `a0 = a1 = 0`. -/
def DnPost (image : Image) (s : MachineState) (l : Fin 4) (checkTarget : Bool) (target : Nat)
    (ans : BitVec 256) (k st cyc : Nat) (t : MachineState) : Prop :=
  Steps image s st cyc t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
    RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧
    MemEqOutside [(0x1500, 0x1600)] s t ∧
    ((if checkTarget then wotsAcceptC l (merkleWords ans).1 (merkleWords ans).2 target
        else wotsValidC l (merkleWords ans).1 (merkleWords ans).2) = true →
      st ≤ 682 + 12 * k + 20 * (htL l - 2) + 14 * htTargetSum l ∧
      cyc ≤ 700 + 12 * k + 20 * (htL l - 2) + 14 * htTargetSum l ∧
      t.getReg .x10 = 1#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (payloadC l (merkleWords ans).1 (merkleWords ans).2) ∧
      ∀ c : Fin (htL l), t.getMem (BitVec.ofNat 64 (0x1500 + 8 * c.val)) =
        BitVec.ofNat 64 (extractDigitC l (merkleWords ans).1 (merkleWords ans).2 c)) ∧
    ((if checkTarget then wotsAcceptC l (merkleWords ans).1 (merkleWords ans).2 target
        else wotsValidC l (merkleWords ans).1 (merkleWords ans).2) = false →
      st ≤ 37 ∧ cyc ≤ 46 ∧ t.getReg .x10 = 0#64 ∧ t.getReg .x11 = 0#64)

section main2
variable {image : Image} {D : Word} (hcode : CodeAt image D CODE_dense_eval)
include hcode

/-- **`dense_eval`**, entered at its first word with the original interface. -/
theorem dn_main (s : MachineState) (hro : RodataAt s) (hdense : DenseAt s)
    (hpc : s.pc = D + BitVec.ofNat 64 (4 * 0)) (l : Fin 4) (checkTarget : Bool) (target : Nat)
    (htgt : target < 2 ^ 64) (ans : BitVec 256) (k : Nat) (hk : splitM l ≤ 2 ^ k)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (ha1 : s.getReg .x11 = if checkTarget then 1#64 else 0#64)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 target)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    ∃ st cyc t, DnPost image s l checkTarget target ans k st cyc t := by
  obtain ⟨hP, -⟩ := layer_facts l
  have hl := l.isLt
  have hX := F5d.flat_lt (merkleWords ans)
  have hTC := F5d.denseTC_lt_pow128 l
  have hTpow : F5d.denseT l = 2 ^ htP l := denseT_eq_pow l
  have hvalid : wotsValidC l (merkleWords ans).1 (merkleWords ans).2 = true ↔
      (F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 < F5d.denseT l * layerCount l := by
    rw [wotsValidC_iff]
    show 1 ≤ F5d.flat (merkleWords ans) ∧ F5d.flat (merkleWords ans) ≤ F5d.denseT l * layerCount l ↔ _
    omega
  have hpay : wotsValidC l (merkleWords ans).1 (merkleWords ans).2 = true →
      payloadC l (merkleWords ans).1 (merkleWords ans).2 =
        (F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 % 2 ^ 64 % 2 ^ htP l := by
    intro hv
    have h1 := ((wotsValidC_iff _ _ _).mp hv).1
    change 1 ≤ F5d.flat (merkleWords ans) at h1
    show (F5d.flat (merkleWords ans) - 1) % F5d.denseT l = _
    rw [hTpow, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : htP l ≤ 64)),
      show F5d.flat (merkleWords ans) - 1 = (F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 by omega]
  have hrank : wotsValidC l (merkleWords ans).1 (merkleWords ans).2 = true →
      F5d.denseRank l ((merkleWords ans).1, (merkleWords ans).2) =
        ((F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 / 2 ^ 64 * 2 ^ 64 +
          (F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 % 2 ^ 64) / 2 ^ htP l := by
    intro hv
    have h1 := ((wotsValidC_iff _ _ _).mp hv).1
    change 1 ≤ F5d.flat (merkleWords ans) at h1
    show (F5d.flat (merkleWords ans) - 1) / F5d.denseT l = _
    rw [hTpow, Nat.div_add_mod',
      show F5d.flat (merkleWords ans) - 1 = (F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 by omega]
  have hinvalid : ¬ ((F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 < F5d.denseT l * layerCount l) →
      (if checkTarget then wotsAcceptC l (merkleWords ans).1 (merkleWords ans).2 target
        else wotsValidC l (merkleWords ans).1 (merkleWords ans).2) = false := by
    intro h
    have hv : wotsValidC l (merkleWords ans).1 (merkleWords ans).2 = false := by
      cases hc : wotsValidC l (merkleWords ans).1 (merkleWords ans).2 with
      | false => rfl
      | true => exact absurd (hvalid.mp hc) h
    cases checkTarget
    · rw [if_neg (by decide)]; exact hv
    · rw [if_pos rfl, wotsAcceptC, hv, Bool.false_and]
  generalize hYg : (F5d.flat (merkleWords ans) + 2 ^ 128 - 1) % 2 ^ 128 = Y at hvalid hpay hrank hinvalid
  have hY128 : Y < 2 ^ 128 := by rw [← hYg]; exact Nat.mod_lt _ (by positivity)
  generalize hTCg : F5d.denseT l * layerCount l = TC at hvalid hinvalid hTC
  -- the failure exit (words 106 to 108)
  have hFail : ∀ (v : MachineState) (c₁ c₂ : Nat), Steps image s c₁ c₂ v → c₁ ≤ 34 → c₂ ≤ 43 →
      v.pc = D + BitVec.ofNat 64 (4 * 106) →
      RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s v → (∀ a, v.getMem a = s.getMem a) →
      (if checkTarget then wotsAcceptC l (merkleWords ans).1 (merkleWords ans).2 target
        else wotsValidC l (merkleWords ans).1 (merkleWords ans).2) = false →
      ∃ st cyc t, DnPost image s l checkTarget target ans k st cyc t := by
    intro v c₁ c₂ hv h1 h2 hvpc hvreg hvmem hacc
    obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := dn_F hcode v hvpc
    refine ⟨c₁ + 3, c₂ + 3, t, hv.trans hstF, by rw [htpc, hvreg .x1 (by decide)],
      hvreg.trans hregF (by decide) (by decide), fun a _ => by rw [hmemF, hvmem], fun h => ?_,
      fun _ => ⟨by omega, by omega, ht10, ht11⟩⟩
    rw [hacc] at h
    exact absurd h (by decide)
  -- the accepting continuation (from word 34)
  have hAcc : ∀ (v : MachineState) (c₁ c₂ : Nat), Steps image s c₁ c₂ v → c₁ ≤ 34 → c₂ ≤ 43 →
      v.pc = D + BitVec.ofNat 64 (4 * 34) →
      v.getReg .x5 = BitVec.ofNat 64 (0xfffb50 + 128 * l.val) →
      v.getReg .x28 = BitVec.ofNat 64 (Y % 2 ^ 64) → v.getReg .x29 = BitVec.ofNat 64 (Y / 2 ^ 64) →
      v.getReg .x30 = BitVec.ofNat 64 (htP l) → v.getReg .x31 = BitVec.ofNat 64 (Y % 2 ^ 64 % 2 ^ htP l) →
      RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s v → (∀ a, v.getMem a = s.getMem a) →
      (if checkTarget then wotsAcceptC l (merkleWords ans).1 (merkleWords ans).2 target
        else wotsValidC l (merkleWords ans).1 (merkleWords ans).2) = true →
      ∃ st cyc t, DnPost image s l checkTarget target ans k st cyc t := by
    intro v c₁ c₂ hv h1 h2 hvpc hv5 hv28 hv29 hv30 hv31 hvreg hvmem hacc
    have hval : wotsValidC l (merkleWords ans).1 (merkleWords ans).2 = true := by
      cases checkTarget
      · rw [if_neg (by decide)] at hacc; exact hacc
      · rw [if_pos rfl] at hacc; exact ((wotsAcceptC_iff _ _ _ _).mp hacc).1
    have hYTC := hvalid.mp hval
    have hr : (Y / 2 ^ 64 * 2 ^ 64 + Y % 2 ^ 64) / 2 ^ htP l < layerCount l := by
      rw [Nat.div_add_mod', Nat.div_lt_iff_lt_mul (by positivity), ← hTpow, Nat.mul_comm]
      rw [← hTCg] at hYTC; exact hYTC
    obtain ⟨t, st, cyc, hst, hstle, hcycle, htpc, ht10, ht11, htdig, htreg, htmem⟩ :=
      dn_back hcode v hvpc l k hk (Y % 2 ^ 64) (Y / 2 ^ 64) (Y % 2 ^ 64 % 2 ^ htP l) (Nat.mod_lt _ (by decide))
        (by omega) (lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide))) hr (rodataAt_of_memEq hro hvmem) (hdense.of_getMem_eq fun a _ _ => hvmem a)
        hv5 hv28 hv29 hv30 hv31
    refine ⟨c₁ + st, c₂ + cyc, t, hv.trans hst, by rw [htpc, hvreg .x1 (by decide)],
      hvreg.trans htreg (by decide) (by decide), fun a ha => by rw [htmem a ha, hvmem],
      fun _ => ⟨by omega, by omega, ht10, by rw [ht11, hpay hval], fun c => ?_⟩, fun h => ?_⟩
    · rw [htdig c, extractDigitC_of_valid _ _ _ hval c, hrank hval]
    · rw [hacc] at h; exact absurd h (by decide)
  -- the label (words 27 to 33), from an in-range word
  have h26 : ∀ (v : MachineState) (c₁ c₂ : Nat), Steps image s c₁ c₂ v → c₁ ≤ 27 → c₂ ≤ 36 →
      v.pc = D + BitVec.ofNat 64 (4 * 27) →
      v.getReg .x5 = BitVec.ofNat 64 (0xfffb50 + 128 * l.val) →
      v.getReg .x28 = BitVec.ofNat 64 (Y % 2 ^ 64) → v.getReg .x29 = BitVec.ofNat 64 (Y / 2 ^ 64) →
      RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s v → (∀ a, v.getMem a = s.getMem a) → Y < TC →
      ∃ st cyc t, DnPost image s l checkTarget target ans k st cyc t := by
    intro v c₁ c₂ hv h1 h2 hvpc hv5 hv28 hv29 hvreg hvmem hYTC
    have hval : wotsValidC l (merkleWords ans).1 (merkleWords ans).2 = true := hvalid.mpr hYTC
    obtain ⟨v1, hst1, hpc1, hv1_30, hv1_31, hreg1, hmem1⟩ :=
      dn_B3 hcode v hvpc (0xfffb50 + 128 * l.val) (Y % 2 ^ 64) (htP l) checkTarget (by omega) (by omega)
        (Nat.mod_lt _ (by decide)) (by omega) (by omega) hv5 hv28 (by rw [hvreg .x11 (by decide), ha1])
        (by rw [hvmem]; exact rowF_11 hro l)
    have hv1reg : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s v1 :=
      hvreg.trans hreg1 (by decide) (by decide)
    have hv1mem : ∀ a, v1.getMem a = s.getMem a := fun a => by rw [hmem1, hvmem]
    have hv1_5 : v1.getReg .x5 = BitVec.ofNat 64 (0xfffb50 + 128 * l.val) := by
      rw [hreg1 .x5 (by decide), hv5]
    have hv1_28 : v1.getReg .x28 = BitVec.ofNat 64 (Y % 2 ^ 64) := by rw [hreg1 .x28 (by decide), hv28]
    have hv1_29 : v1.getReg .x29 = BitVec.ofNat 64 (Y / 2 ^ 64) := by rw [hreg1 .x29 (by decide), hv29]
    cases checkTarget with
    | false =>
      rw [if_pos rfl] at hpc1
      exact hAcc v1 (c₁ + 6) (c₂ + 6) (hv.trans hst1) (by omega) (by omega) hpc1 hv1_5 hv1_28 hv1_29 hv1_30
        hv1_31 hv1reg hv1mem (by rw [if_neg (by decide)]; exact hval)
    | true =>
      rw [if_neg (by decide)] at hpc1
      have hB4 := dn_B4 hcode v1 hpc1 (Y % 2 ^ 64 % 2 ^ htP l) target
        (lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide))) htgt hv1_31
        (by rw [hreg1 .x12 (by decide), hvreg .x12 (by decide), ha2])
      by_cases hlt : Y % 2 ^ 64 % 2 ^ htP l = target
      · rw [if_pos hlt] at hB4
        exact hAcc _ (c₁ + 6 + 1) (c₂ + 6 + 1) ((hv.trans hst1).trans hB4) (by omega) (by omega) rfl
          (by rw [MachineState.getReg_setPC, hv1_5]) (by rw [MachineState.getReg_setPC, hv1_28])
          (by rw [MachineState.getReg_setPC, hv1_29]) (by rw [MachineState.getReg_setPC, hv1_30])
          (by rw [MachineState.getReg_setPC, hv1_31]) (rp_setPC hv1reg _)
          (fun a => by rw [MachineState.getMem_setPC, hv1mem])
          (by rw [if_pos rfl]; exact (wotsAcceptC_iff _ _ _ _).mpr ⟨hval, by rw [hpay hval]; exact hlt⟩)
      · rw [if_neg hlt] at hB4
        exact hFail _ (c₁ + 6 + 1) (c₂ + 6 + 1) ((hv.trans hst1).trans hB4) (by omega) (by omega) rfl
          (rp_setPC hv1reg _) (fun a => by rw [MachineState.getMem_setPC, hv1mem])
          (by
            rw [if_pos rfl]
            cases hc : wotsAcceptC l (merkleWords ans).1 (merkleWords ans).2 target with
            | false => rfl
            | true =>
              exact absurd (by rw [← hpay hval]; exact ((wotsAcceptC_iff _ _ _ _).mp hc).2) hlt)
  -- `merkleWords`, `X - 1`, the range check (words 0 to 26)
  obtain ⟨s1, hst1, hpc1, h1_5, h1_6, h1_28, h1_29, hreg1, hmem1⟩ :=
    dn_B0 hcode s hpc l ans (TC / 2 ^ 64) (by omega) ha0 hm0 hm1 hm2 hm3
      (getMem_of_toNat (by omega) (by
        rw [← bv_ofNat_add, ← hTCg]; exact rowF_5 hro l))
  rw [hYg] at hpc1 h1_28 h1_29
  have hsplit : Y < TC ↔ Y / 2 ^ 64 < TC / 2 ^ 64 ∨ (Y / 2 ^ 64 = TC / 2 ^ 64 ∧ Y % 2 ^ 64 < TC % 2 ^ 64) := by
    omega
  by_cases hv1 : Y / 2 ^ 64 < TC / 2 ^ 64
  · rw [if_pos hv1] at hpc1
    exact h26 s1 24 33 hst1 (by omega) (by omega) hpc1 h1_5 h1_28 h1_29 hreg1 hmem1 (hsplit.mpr (Or.inl hv1))
  · rw [if_neg hv1] at hpc1
    have hB1 := dn_B1 hcode s1 hpc1 (Y / 2 ^ 64) (TC / 2 ^ 64) (by omega) (by omega) h1_29 h1_6
    by_cases hv2 : Y / 2 ^ 64 = TC / 2 ^ 64
    · rw [if_pos hv2] at hB1
      obtain ⟨s3, hst3, hpc3, _, hreg3, hmem3⟩ :=
        dn_B2 hcode (s1.setPC (D + BitVec.ofNat 64 (4 * 25))) rfl (0xfffb50 + 128 * l.val) (Y % 2 ^ 64)
          (TC % 2 ^ 64) (by omega) (by omega) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
          (by rw [MachineState.getReg_setPC, h1_5]) (by rw [MachineState.getReg_setPC, h1_28])
          (by rw [MachineState.getMem_setPC, hmem1, ← hTCg]; exact rowF_4 hro l)
      have hr3 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s s3 :=
        rp_then (rp_setPC (hreg1.mono (by decide)) _) hreg3 (by decide)
      have hm3' : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hmem3, MachineState.getMem_setPC, hmem1]
      by_cases hv3 : TC % 2 ^ 64 ≤ Y % 2 ^ 64
      · rw [if_pos hv3] at hpc3
        exact hFail s3 (24 + 1 + 2) (33 + 1 + 2) ((hst1.trans hB1).trans hst3) (by omega) (by omega) hpc3 hr3
          hm3' (hinvalid (by omega))
      · rw [if_neg hv3] at hpc3
        exact h26 s3 (24 + 1 + 2) (33 + 1 + 2) ((hst1.trans hB1).trans hst3) (by omega) (by omega) hpc3
          (by rw [hreg3 .x5 (by decide), MachineState.getReg_setPC, h1_5])
          (by rw [hreg3 .x28 (by decide), MachineState.getReg_setPC, h1_28])
          (by rw [hreg3 .x29 (by decide), MachineState.getReg_setPC, h1_29])
          (rp_then (rp_setPC hreg1 _) hreg3 (by decide)) hm3' (hsplit.mpr (Or.inr ⟨hv2, by omega⟩))
    · rw [if_neg hv2] at hB1
      exact hFail _ (24 + 1) (33 + 1) (hst1.trans hB1) (by omega) (by omega) rfl
        (rp_setPC (hreg1.mono (by decide)) _) (fun a => by rw [MachineState.getMem_setPC, hmem1])
        (hinvalid (by omega))

end main2


end ShrincsGolfCandidate.F5d.DenseEval

#print axioms ShrincsGolfCandidate.F5d.DenseEval.dn_main
