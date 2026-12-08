import ShrincsGolfCandidate.SeedStream.DigitStep
import Init.Omega

namespace ShrincsGolfCandidate.SeedStream
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 8192

theorem digit_chain {im : Image} {s t u : MachineState} {n c k d : Nat}
    (p : Steps im s n c t) (q : Steps im t k d u) : Steps im s (n+k) (c+d) u := by
  induction p with
  | refl => simpa only [Nat.zero_add] using q
  | step f h _ ih =>
    simpa only [Nat.succ_add,Nat.add_succ,Nat.add_assoc,Nat.add_zero] using Steps.step f h (ih q)

/-- Exactly n base-w digit positions, adding with the machine's word arithmetic. -/
def wordSum (w : Word) : Nat → Word → Word → Word
  | 0,_,_ => 0
  | n+1,x,y => (rv64_remu x w+rv64_remu y w)+wordSum w n (rv64_divu x w) (rv64_divu y w)

theorem zero_sum (w : Word) (nz : w≠0#64) (n : Nat) : wordSum w n 0#64 0#64=0#64 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordSum,rv64_remu,rv64_divu,nz,ih]

theorem digit_traversal (n : Nat) (s : MachineState) (p : s.pc=10792#64)
    (positive : 0<(radix s).toNat)
    (a : (lo s).toNat < (radix s).toNat^(n+1))
    (b : (hi s).toNat < (radix s).toNat^(n+1)) :
    ∃ j t, 1≤j ∧ j≤n+1 ∧ Steps verify s (8*j) (20*j) t ∧ t.pc=10824#64 ∧
      acc t=acc s+wordSum (radix s) (n+1) (lo s) (hi s) ∧
      t.getReg .x17=s.getReg .x17 ∧ (∀ x, t.getMem x=s.getMem x) := by
  induction n generalizing s with
  | zero | succ n ih =>
    have nz : radix s≠0#64 := by intro eq; rw [eq] at positive; exact Nat.not_lt_zero _ positive
    obtain ⟨qa,qb⟩ := digit_quotients s nz
    rw [Nat.pow_succ] at a b
    have shrinkA := (Nat.div_lt_iff_lt_mul positive).2 a
    have shrinkB := (Nat.div_lt_iff_lt_mul positive).2 b
    rw [←qa] at shrinkA; rw [←qb] at shrinkB
    obtain ⟨ela,elb,ew,ea,et,em⟩ := digit_after s
    cases h : more s with
    | false =>
      obtain ⟨za,zb⟩ := (digit_done_iff s).1 h
      refine ⟨1,nextDigit s,by decide,by omega,digit_round s p,?_,?_,et,em⟩
      · rw [digit_branch,h]; rfl
      · change acc (nextDigit s) = acc s+((rlo s+rhi s)+wordSum _ _ (qlo s) (qhi s))
        rw [ea,za,zb,zero_sum _ nz,BitVec.add_zero,BitVec.add_assoc]
    | true =>
      first
      | have za : qlo s=0#64 := BitVec.eq_of_toNat_eq (by change _=0; simpa using shrinkA)
        have zb : qhi s=0#64 := BitVec.eq_of_toNat_eq (by change _=0; simpa using shrinkB)
        have no := (digit_done_iff s).2 ⟨za,zb⟩; rw [h] at no; contradiction
      | have pp : (nextDigit s).pc=10792#64 := by rw [digit_branch,h]; rfl
        obtain ⟨j,t,jpos,jmax,steps,done,accum,target,mem⟩ := ih (nextDigit s) pp
          (by rw [ew]; exact positive) (by rw [ela,ew]; exact shrinkA) (by rw [elb,ew]; exact shrinkB)
        refine ⟨j+1,t,by omega,by omega,?_,done,?_,target.trans et,fun x => (mem x).trans (em x)⟩
        · simpa only [Nat.mul_add,Nat.mul_one,Nat.add_comm] using digit_chain (digit_round s p) steps
        · rw [accum,ea,ew,ela,elb]
          change _=acc s+((rlo s+rhi s)+wordSum _ _ (qlo s) (qhi s)); simp only [BitVec.add_assoc]


/-- The four register profiles installed by the generated candidate. The ranges are the
two comparisons at the top of the probe. Their connection to HASH setup is a separate lemma. -/
def profileRanges (s : MachineState) : Prop :=
  (radix s=56#64 ∧ (lo s).toNat<56^10 ∧ (hi s).toNat<56^11) ∨
  (radix s=45#64 ∧ (lo s).toNat<45^11 ∧ (hi s).toNat<45^11) ∨
  (radix s=68#64 ∧ (lo s).toNat<68^10 ∧ (hi s).toNat<68^10) ∨
  (radix s=46#64 ∧ (lo s).toNat<46^11 ∧ (hi s).toNat<46^11)

theorem digit_profile_bounds (s : MachineState) (fit : profileRanges s) :
    0<(radix s).toNat ∧ (lo s).toNat < (radix s).toNat^11 ∧
      (hi s).toNat < (radix s).toNat^11 := by
  rcases fit with ⟨r,a,b⟩ | ⟨r,a,b⟩ | ⟨r,a,b⟩ | ⟨r,a,b⟩
  all_goals rw [r]; exact ⟨by decide, Nat.lt_of_lt_of_le a (by decide), Nat.lt_of_lt_of_le b (by decide)⟩

theorem target_miss (t : MachineState) (p : t.pc=10824#64) (ne : acc t ≠ t.getReg .x17) :
    Steps verify t 1 1 (t.setPC 10832#64) := by
  have br : ordinaryStep t (.base (.BNE .x8 .x17 8#13))=some (t.setPC 10832#64) := by
    change some (if t.getReg .x8 != t.getReg .x17 then t.setPC (t.pc+signExtend13 8#13) else t.setPC (t.pc+4))=_
    change t.getReg .x8 ≠ t.getReg .x17 at ne
    simp only [bne_iff_ne,if_pos ne,p]; rfl
  exact Steps.step (digit_fetch_1682 t p) br (Steps.refl _)

theorem target_pass (t : MachineState) (p : t.pc=10824#64) (eq : acc t = t.getReg .x17) :
    Steps verify t 2 2 ((t.setPC 10828#64).setPC 10856#64) := by
  have br : ordinaryStep t (.base (.BNE .x8 .x17 8#13))=some (t.setPC 10828#64) := by
    change some (if t.getReg .x8 != t.getReg .x17 then t.setPC (t.pc+signExtend13 8#13) else t.setPC (t.pc+4))=_
    change t.getReg .x8 = t.getReg .x17 at eq
    rw [eq,p]; simp
  refine Steps.step (digit_fetch_1682 t p) br (k:=1) (c:=1) ?_
  exact Steps.step (digit_fetch_1683 _ rfl) (by rfl) (Steps.refl _)

theorem wots_digit_gate (s : MachineState) (p : s.pc=10792#64) (fit : profileRanges s) (zero : acc s=0#64) :
    let pass := wordSum (radix s) 11 (lo s) (hi s) = s.getReg .x17
    ∃ t k c, Steps verify s k c t ∧ k≤90 ∧ c≤222 ∧
      t.pc=(if pass then 10856#64 else 10832#64) ∧ (∀ x, t.getMem x=s.getMem x) := by
  obtain ⟨pos,qa,qb⟩ := digit_profile_bounds s fit
  obtain ⟨j,u,_jp,jle,run,exit,accum,tar,mem⟩ := digit_traversal 10 s p pos qa qb
  simp only [zero,BitVec.zero_add] at accum
  dsimp only
  split
  · rename_i yes
    have ok := target_pass u exit (accum.trans (yes.trans tar.symm))
    exact ⟨_,_,_,digit_chain run ok,by omega,by omega,rfl,fun x => mem x⟩
  · rename_i no
    have bad := target_miss u exit (fun e => no (accum.symm.trans (e.trans tar)))
    exact ⟨_,_,_,digit_chain run bad,by omega,by omega,rfl,fun x => mem x⟩


def digitTotal (w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => (a%w+b%w)+digitTotal w n (a/w) (b/w)

theorem wordSum_value (w : Word) (nz : w≠0#64) (n : Nat) (x y : Word) :
    wordSum w n x y=BitVec.ofNat 64 (digitTotal w.toNat n x.toNat y.toNat) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum,digitTotal,ih,BitVec.ofNat_add]
    simp only [rv64_remu,rv64_divu,beq_iff_eq,if_neg nz,BitVec.toNat_udiv]
    have repr (a : Word) : a%w=BitVec.ofNat 64 (a.toNat%w.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod,BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le a.toNat w.toNat) a.isLt)).symm
    rw [repr x,repr y]

theorem digitTotal_bound {w : Nat} (pos : 0<w) (n a b : Nat) :
    digitTotal w n a b ≤ n*(2*(w-1)) := by
  induction n generalizing a b with
  | zero => simp [digitTotal]
  | succ n ih =>
    have smallA := Nat.mod_lt a pos
    have smallB := Nat.mod_lt b pos
    have h := ih (a/w) (b/w)
    rw [digitTotal,Nat.succ_mul]; omega

theorem digit_natural_gate (s : MachineState) (p : s.pc=10792#64) (fit : profileRanges s) (zero : acc s=0#64) :
    let z := digitTotal (radix s).toNat 11 (lo s).toNat (hi s).toNat
    ∃ t k c, Steps verify s k c t ∧ k≤90 ∧ c≤222 ∧
      t.pc=(if z=(s.getReg .x17).toNat then 10856#64 else 10832#64) ∧ (∀ x, t.getMem x=s.getMem x) := by
  obtain ⟨hw,_,_⟩ := digit_profile_bounds s fit
  have nz : radix s≠0#64 := by intro eq; rw [eq] at hw; exact Nat.not_lt_zero _ hw
  have bound : (radix s).toNat≤68 := by
    rcases fit with ⟨r,_,_⟩ | ⟨r,_,_⟩ | ⟨r,_,_⟩ | ⟨r,_,_⟩ <;> rw [r] <;> decide
  have sm := digitTotal_bound hw 11 (lo s).toNat (hi s).toNat
  have exactSum : (wordSum (radix s) 11 (lo s) (hi s)).toNat =
      digitTotal (radix s).toNat 11 (lo s).toNat (hi s).toNat := by
    rw [wordSum_value _ nz,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have equiv : wordSum (radix s) 11 (lo s) (hi s)=s.getReg .x17 ↔
      digitTotal (radix s).toNat 11 (lo s).toNat (hi s).toNat=(s.getReg .x17).toNat := by
    rw [←exactSum]; exact ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
  obtain ⟨t,k,c,run,ks,cs,pc,mem⟩ := wots_digit_gate s p fit zero
  exact ⟨t,k,c,run,ks,cs,by simpa only [equiv] using pc,mem⟩

end ShrincsGolfCandidate.SeedStream
