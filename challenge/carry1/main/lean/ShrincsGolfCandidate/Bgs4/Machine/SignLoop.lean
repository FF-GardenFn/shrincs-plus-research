import ShrincsGolfCandidate.Bgs4.Machine.SignStart
import ShrincsGolfCandidate.Bgs4.Machine.GcTable

/-!
# `S = 2,883 B` signer: the trial-loop invariant and its glue chains (`SignLoop.lean`)

- `LoopInv`: the state at `sign_hmsg_loop` (word 45) before trial `i` with memo `m`.
- `next_chain`: a trial that is not accepted (`sign_hmsg_next`): back to `LoopInv (i+1) m`, or `sign_fail`.
- `reject_chain`: an attempt rejected at HT layer `l` (`memo_reject` → `sign_reject` → `sign_hmsg_next`): back to
  `LoopInv (i+1) (memoAdd m l pos)`, or `sign_fail`.

Carry1 (`S = 2,874 B`): patched copy of the accepted 2,881-byte leader's file (the organizer's repository, Apache
License 2.0): `LoopInv` also carries the top-half digits `TgAt s tbl` (`SignTargets`), and `SignStatic` the decoder
group's state (`G`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SignMemo
open ShrincsGolfCandidate.Bgs4.Machine.SignHMsg
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.GcTable (TblAt TblAt.of_frame)
open ShrincsGolfCandidate.Bgs4.Machine.SignTargets

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

variable {G : GrpSpecs}

/-- The machine state before `H_msg` trial `i` with memo `m` (gate carry: the top table `tbl` in `TBL`; Carry1: its
    digits in `TG`). -/
structure LoopInv (G : GrpSpecs) (sk : SecretKey) (msg : Message) (r0 : RVal) (i : Nat) (m : MemoPR) (tbl : Nat → Nat → BitVec 256)
    (s : MachineState) : Prop where
  pc : s.pc = AutoLayout.SG_PC_sign_hmsg_loop
  stat : SignStatic G sk msg s
  memo : MemoAt s m
  r : RRegs s (rAt r0 i)
  x19 : s.getReg .x19 = BitVec.ofNat 64 i
  x18 : s.getReg .x18 = 0x1000#64
  x20 : s.getReg .x20 = BitVec.ofNat 64 M_FTS
  x21 : s.getReg .x21 = 0#64
  buf : HBufMsg s msg
  tblAt : TblAt s tbl
  tgAt : TgAt s tbl

/-- Frame of the loop glue: `HBUF[24..64)` only. -/
def glueMem : List (Nat × Nat) := [(0x1018, 0x1040)]

theorem staticFree_glue : ∀ r ∈ glueMem, StaticFree r := by
  intro r hr; simp [glueMem] at hr; subst hr; simp [StaticFree, SEL_LO]

/-- After `sign_hmsg_next` (`R ← R + 1`, `i ← i + 1`): the next trial, or `sign_fail` after the last one. -/
theorem next_chain (sk : SecretKey) (msg : Message) (r0 : RVal) (i : Nat) (m : MemoPR) (tbl : Nat → Nat → BitVec 256)
    (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_sign_hmsg_next) (hstat : SignStatic G sk msg s) (hmemo : MemoAt s m)
    (hr : RRegs s (rAt r0 i)) (hx19 : s.getReg .x19 = BitVec.ofNat 64 i) (hx18 : s.getReg .x18 = 0x1000#64)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 M_FTS) (hx21 : s.getReg .x21 = 0#64) (hbuf : HBufMsg s msg)
    (htbl : TblAt s tbl) (htg : TgAt s tbl) (hi : i < M_FTS) :
    ∃ t, Steps signImage s 7 7 t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      (if i + 1 < M_FTS then LoopInv G sk msg r0 (i + 1) m tbl t else t.pc = AutoLayout.SG_PC_sign_fail) := by
  obtain ⟨t, hst, hr', hx19', hpc', hregs, hmem⟩ := hmsgNext_spec r0 i s hpc hr hx19 hx20 hi
  refine ⟨t, hst, fun a => hmem a, ?_⟩
  split_ifs with hlt
  · rw [if_pos hlt] at hpc'
    refine ⟨hpc', hstat.of_memEqOutside (ranges := []) (hregs .x2 (by decide)) (fun a _ => hmem a) (by simp), ?_, hr', hx19',
      (hregs .x18 (by decide)).trans hx18, (hregs .x20 (by decide)).trans hx20, (hregs .x21 (by decide)).trans hx21,
      ?_, htbl.of_frame fun a _ _ => hmem a, htg.of_frame fun a _ _ => hmem a⟩
    · exact hmemo.of_getMem_eq fun a _ _ => hmem a
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hbuf
      exact ⟨(hmem _).trans h1, (hmem _).trans h2, (hmem _).trans h3, (hmem _).trans h4, (hmem _).trans h5⟩
  · rwa [if_neg hlt] at hpc'

/-- An attempt rejected at HT layer `l`: `memo_reject` records it, `rej_cap` counts it (SIGN-CAP: the
    `REJ_CAP + 1`-th rejection fails), `sign_reject` restores `R_i, i`, then `sign_hmsg_next`. -/
theorem reject_chain (sk : SecretKey) (msg : Message) (r0 : RVal) (i : Nat) (m : MemoPR) (tbl : Nat → Nat → BitVec 256)
    (l pos k : Nat)
    (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_memo_reject) (hl : l < 4) (hpos : pos < POS_LIMIT)
    (hgp : s.getReg .x3 = BitVec.ofNat 64 l) (htp : s.getReg .x4 = BitVec.ofNat 64 (memoIdx l pos))
    (hstat : SignStatic G sk msg s) (hmemo : MemoAt s m) (hrs : RStateAt s (rAt r0 i) i)
    (h2b10 : s.getMem 0x2b10#64 = 0#64) (hi : i < M_FTS) (hk : k ≤ REJ_CAP)
    (hcnt : s.getMem REJ_CNT = BitVec.ofNat 64 k) (htbl : TblAt s tbl) (htg : TgAt s tbl) :
    ∃ n t, n ≤ 48 ∧ Steps signImage s n n t ∧
      (if k = REJ_CAP then t.pc = AutoLayout.SG_PC_sign_fail
        else t.getMem REJ_CNT = BitVec.ofNat 64 (k + 1) ∧
          (if i + 1 < M_FTS then LoopInv G sk msg r0 (i + 1) (memoAdd m l pos) tbl t
            else t.pc = AutoLayout.SG_PC_sign_fail)) := by
  obtain ⟨k1, s0, hk1, hst1, hpc1, hmemo1, hregs1, hmem1⟩ := memoReject_spec m l pos s hpc hl hpos hgp htp hmemo
  have hcnt0 : s0.getMem REJ_CNT = BitVec.ofNat 64 k :=
    (hmem1 _ (fun r hr => by simp [memoRange] at hr; subst hr; right; decide)).trans hcnt
  obtain ⟨n2, s1, hn2, hst2, hcase, hregs2, hmem2⟩ := rejCap_spec k s0 hpc1 hk hcnt0
  by_cases hkc : k = REJ_CAP
  · rw [if_pos hkc] at hcase
    exact ⟨k1 + n2, s1, by omega, hst1.trans hst2, by rw [if_pos hkc]; exact hcase⟩
  rw [if_neg hkc] at hcase
  obtain ⟨hpc1', hcnt1⟩ := hcase
  have hmem12 : MemEqOutside [memoRange, (0x1E038, 0x1E040)] s s1 := by
    intro a ha
    rw [hmem2 a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp)),
      hmem1 a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp))]
  have hfar1 : ∀ a : Word, (a.toNat < 0x10000 ∨ 0x1E040 ≤ a.toNat) → s1.getMem a = s.getMem a := fun a ha =>
    hmem12 a (fun r hr => by
      simp [memoRange] at hr; rcases hr with rfl | rfl <;> (dsimp only; omega))
  have hregs12 : RegsPreserved memoRejectClob s s1 :=
    hregs1.trans hregs2 (fun _ h => h) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [memoRejectClob])
  have hstat1 : SignStatic G sk msg s1 :=
    hstat.of_memEqOutside (hregs12 .x2 (by decide)) hmem12
      (by intro r hr; simp [memoRange] at hr; rcases hr with rfl | rfl <;> simp [StaticFree, SEL_LO])
  have hmemo1' : MemoAt s1 (memoAdd m l pos) :=
    hmemo1.of_memEqOutside hmem2 (by intro r hr; simp at hr; subst hr; right; decide)
  have hrs1 : RStateAt s1 (rAt r0 i) i := by
    obtain ⟨lo, hi', hlo, hhi, hrp, h0, h8, h24⟩ := hrs
    exact ⟨lo, hi', hlo, hhi, hrp, (hfar1 _ (by left; decide)).trans h0, (hfar1 _ (by left; decide)).trans h8,
      (hfar1 _ (by left; decide)).trans h24⟩
  obtain ⟨s2, hst3, hpc2, hr2, hx19, hx21, hx18, hx20, hbuf2, hregs3, hmem3⟩ :=
    signReject_spec (rAt r0 i) i msg s1 hpc1' hrs1 hstat1.msg
  have hstat2 : SignStatic G sk msg s2 :=
    hstat1.of_memEqOutside (hregs3 .x2 (by decide)) hmem3 staticFree_glue
  have hmemo2 : MemoAt s2 (memoAdd m l pos) :=
    hmemo1'.of_memEqOutside hmem3 (by intro r hr; simp at hr; subst hr; left; decide)
  have hx21' : s2.getReg .x21 = 0#64 := by rw [hx21, hfar1 _ (by left; decide), h2b10]
  have hcnt2 : s2.getMem REJ_CNT = BitVec.ofNat 64 (k + 1) :=
    (hmem3 _ (fun r hr => by simp at hr; subst hr; right; decide)).trans hcnt1
  have htbl2 : TblAt s2 tbl := (htbl.of_frame fun a h1 h2 => hfar1 a (Or.inr (by omega))).of_frame fun a h1 h2 =>
    hmem3 a (fun r hr => by simp [glueMem] at hr; subst hr; right; omega)
  have htg2 : TgAt s2 tbl := (htg.of_frame fun a h1 h2 => hfar1 a (Or.inl (by omega))).of_frame fun a h1 h2 =>
    hmem3 a (fun r hr => by simp [glueMem] at hr; subst hr; right; omega)
  obtain ⟨t, hst4, hmem4, hnext⟩ := next_chain sk msg r0 i (memoAdd m l pos) tbl s2 hpc2 hstat2 hmemo2 hr2 hx19 hx18
    hx20 hx21' hbuf2 htbl2 htg2 hi
  refine ⟨k1 + n2 + 20 + 7, t, by omega, Steps.of_eq (hst1.trans (hst2.trans (hst3.trans hst4))) (by omega) (by omega),
    ?_⟩
  rw [if_neg hkc]
  exact ⟨(hmem4 _).trans hcnt2, hnext⟩

end ShrincsGolfCandidate.Bgs4.Machine.SignLoop
