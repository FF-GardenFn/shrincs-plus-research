import ShrincsGolfCandidate.Enum15.Full.Gate16.ProbeIteration
import Search
import Init.Omega
namespace ShrincsGolfCandidate.Enum15.Full.Gate16
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
open ShrincsGolfCandidate.Enum15.Search
set_option maxRecDepth 8192

/-- The machine stops at the canonical numerical lower_bound, spending at most 18 cycles
for each probe actually made by the numerical search. At equal bounds the exit is reached. -/
theorem run_lower (d : List Byte) (row th tl : Word) (p : Nat → Nat) (cap : Nat) (bound : cap≤524)
    (fuel : Nat) (s : MachineState) (l h : Nat)
    (mem : readsRow s.mem row cap p) (state : AtBounds s row th tl l h) (ord : l≤h)
    (size : h≤cap) (span : h-l<2^fuel) :
    let z := lower p (wide th tl) fuel l h
    ∃ t k, Steps (verifyImage d) s k k t ∧ k≤18*z.2 ∧ AtBounds t row th tl z.1 z.1 ∧ t.mem=s.mem := by
  induction fuel generalizing s l h with
  | zero =>
    have eq : l=h := by change h-l<1 at span;omega
    subst h
    exact ⟨s,0,Steps.refl _,Nat.zero_le _,state,rfl⟩
  | succ f ih =>
    by_cases live : l<h
    · let target := wide th tl
      let x := newL p target l h
      let y := newH p target l h
      have branches : (x=l ∧ y=mid l h ∧ target<p (mid l h)) ∨
          (x=mid l h+1 ∧ y=h ∧ p (mid l h)≤target) := by
        by_cases g : target<p (mid l h)
        · exact Or.inl ⟨if_pos g,if_pos g,g⟩
        · exact Or.inr ⟨if_neg g,if_neg g,by omega⟩
      have shrunk : x≤y ∧ y≤cap ∧ y-x<2^f := by
        rw [Nat.pow_succ] at span
        rcases branches with ⟨hx,hy,_⟩ | ⟨hx,hy,_⟩ <;> rw [hx,hy] <;> unfold mid <;> omega
      have unfoldOne : lower p target (f+1) l h =
          ((lower p target f x y).1,(lower p target f x y).2+1) := by
        rcases branches with ⟨hx,hy,gt⟩ | ⟨hx,hy,le⟩
        · have no : ¬p (l+(h-l)/2)≤target := by change ¬p (mid l h)≤target;omega
          rw [hx,hy];simp only [lower,if_pos live,if_neg no,mid]
        · have yes : p (l+(h-l)/2)≤target := le
          rw [hx,hy];simp only [lower,if_pos live,if_pos yes,mid]
      obtain ⟨t,n,step,cost,st,tm⟩ := probe_iteration d s row th tl p cap l h mem state live size bound
      have mt : readsRow t.mem row cap p := by rw [tm];exact mem
      obtain ⟨v,k,rest,tail,last,vm⟩ := ih t x y mt st shrunk.1 shrunk.2.1 shrunk.2.2
      change ∃ v k, Steps (verifyImage d) s k k v ∧ k≤18*(lower p target (f+1) l h).2 ∧
        AtBounds v row th tl (lower p target (f+1) l h).1 (lower p target (f+1) l h).1 ∧ v.mem=s.mem
      rw [unfoldOne]
      exact ⟨v,n+k,join_steps step rest,by dsimp only;change k≤18*(lower p target f x y).2 at tail;omega,
        last,vm.trans tm⟩
    · have eq : l=h := by omega
      subst h
      simpa only [lower,if_neg (Nat.lt_irrefl l),Nat.mul_zero] using
        (show ∃ t k, Steps (verifyImage d) s k k t ∧ k≤0 ∧ AtBounds t row th tl l l ∧ t.mem=s.mem from
          ⟨s,0,Steps.refl _,Nat.zero_le _,state,rfl⟩)

/-- End-to-end ordinary search on the signed verifier image. Equal prefixes are skipped and
the first strictly larger one is returned. The real width-65 and width-43 ranges fit six probes. -/
theorem first_strict_machine (d : List Byte) (s : MachineState) (row th tl : Word) (p : Nat → Nat)
    (cap l h : Nat) (bound : cap≤524) (mem : readsRow s.mem row cap p) (state : AtBounds s row th tl l h)
    (ord : l≤h) (size : h≤cap) (span : h-l<64) (mono : ∀ i j, i≤j → p i≤p j) (hit : wide th tl<p h) :
    ∃ t k a, Steps (verifyImage d) s k k t ∧ k≤108 ∧ t.pc=0x270c#64 ∧
      t.getReg .x20=ix a ∧ t.getReg .x25=ix a ∧ l≤a ∧ a≤h ∧ wide th tl<p a ∧
      (∀ i, l≤i → i<a → p i≤wide th tl) ∧ t.mem=s.mem := by
  obtain ⟨t,k,run,cycles,st,memEq⟩ := run_lower d row th tl p cap bound 6 s l h mem state ord size span
  obtain ⟨a0,a1,strict,prior,num⟩ := lower_spec p mono (wide th tl) 6 l h ord hit span
  exact ⟨t,k,_,run,by omega,by rw [st.pc,nextPC,if_neg (Nat.lt_irrefl _)],st.lower,st.upper,
    a0,a1,strict,prior,memEq⟩
end ShrincsGolfCandidate.Enum15.Full.Gate16
