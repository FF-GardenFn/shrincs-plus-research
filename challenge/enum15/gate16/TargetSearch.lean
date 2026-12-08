import ShrincsGolfCandidate.Enum15.Full.Gate16.ReadMass
import ShrincsGolfCandidate.Enum15.Full.Gate16.PathsetTarget
import ShrincsGolfCandidate.Enum15.Full.Gate16.PathnoProbe
namespace ShrincsGolfCandidate.Enum15.Full.Gate16
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
open ShrincsGolfCandidate.Enum15.Search
set_option maxRecDepth 8192

theorem built_threshold (s : MachineState)
    (lt : wide (s.getReg .x31) (s.getReg .x10)<wide (s.getReg .x22) (s.getReg .x21)) :
    wide (setTarget2830V s) (setTarget2824V s)=
      wide (s.getReg .x22) (s.getReg .x21)-1-wide (s.getReg .x31) (s.getReg .x10) := by
  have neg : signExtend12 4095#12=BitVec.allOnes 64 := by decide +kernel
  unfold setTarget2830V setTarget282cV setTarget2828V setTarget2824V setTarget281cV setTarget2820V
  rw [neg,BitVec.xor_allOnes,BitVec.xor_allOnes]
  exact threshold_wide _ _ _ _ lt

/-- Covers the real short-circuit for singleton intervals; only the live branch writes the
threshold pair and enters the search at 0x2848. -/
theorem search_from_caller (d : List Byte) (s : MachineState) (row : Word) (p : Nat → Nat)
    (cap l n rank : Nat) (pc : s.pc=0x2818#64) (base : s.getReg .x19=row)
    (low : s.getReg .x20=ix l) (sum : s.getReg .x15=ix n)
    (top : wide (s.getReg .x22) (s.getReg .x21)=p n) (rk : wide (s.getReg .x31) (s.getReg .x10)=rank)
    (live : rank<p n) (mem : readsRow s.mem row cap p) (bound : cap≤524) (ord : l≤n)
    (size : n≤cap) (span : n-l<64) (mono : ∀ i j,i≤j → p i≤p j) :
    let ans := lower p (p n-1-rank) 6 l n
    ∃ t k, Steps (verifyImage d) s k k t ∧ k≤117 ∧ t.pc=0x270c#64 ∧
      t.getReg .x20=ix ans.1 ∧ t.mem=s.mem := by
  have test := ix_slt l n (by omega) (by omega)
  by_cases lt : l<n
  · have g : setTarget2818Guard s=true := by unfold setTarget2818Guard;rw [low,sum];exact test.mpr lt
    let a := setTargetEnd s
    have st : AtBounds a row (setTarget2830V s) (setTarget2824V s) l n := by
      refine ⟨?_,low,?_,base,rfl,rfl⟩
      · change 0x2848#64=nextPC l n;rw [nextPC,if_pos lt]
      · change s.getReg .x15+0#64=ix n;rw [BitVec.add_zero,sum]
    have val := built_threshold s (by rw [top,rk];exact live)
    rw [top,rk] at val
    obtain ⟨t,k,steps,cycles,endState,same⟩ := run_lower d row (setTarget2830V s) (setTarget2824V s) p cap bound 6 a l n mem st ord size span
    have hit : (p n-1-rank)<p n := by omega
    obtain ⟨_,_,_,_,num⟩ := lower_spec p mono (p n-1-rank) 6 l n ord hit span
    rw [val] at cycles endState
    refine ⟨t,9+k,join_steps (setTarget_steps d s pc g) steps,by omega,?_,endState.lower,same⟩
    rw [endState.pc,nextPC,if_neg (Nat.lt_irrefl _)]
  · have eq : l=n := by omega
    subst n
    have g : noProbe2818Guard s=false := by
      unfold noProbe2818Guard;rw [low,sum];exact Bool.eq_false_iff.mpr (fun h => lt (test.mp h))
    refine ⟨noProbeEnd s,1,noProbe_steps d s pc g,by decide,rfl,?_,rfl⟩
    change s.getReg .x20=ix (lower p (p l-1-rank) 6 l l).1
    simpa only [lower,if_neg (Nat.lt_irrefl l)] using low

end ShrincsGolfCandidate.Enum15.Full.Gate16
