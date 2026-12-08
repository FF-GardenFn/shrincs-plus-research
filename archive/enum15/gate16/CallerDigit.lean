import ShrincsGolfCandidate.Enum15.Full.Gate16.SuffixCaller
import Fast
namespace ShrincsGolfCandidate.Enum15.Full.Gate16
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
open ShrincsGolfCandidate.Enum15.Search
open ShrincsGolfCandidate.Enum15.Language (row row_mono)

theorem left_mono (p : Nat → Nat) (mono : ∀ i j, i≤j → p i≤p j)
    (i j : Nat) (le : i≤j) : leftAt p i≤leftAt p j := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => cases j with
    | zero => omega
    | succ j => exact mono i j (by omega)

theorem point_left (p : Nat → Nat) (i : Nat) : point p i=p i-leftAt p i := by
  cases i <;> rfl

/-- A real ordinary rank bucket, in the genuine early or late WOTS language. The returned
register identifies its digit. The final natural equality is the residual required by the next
suffix; the separate machine residual block must receive its live input registers. -/
theorem ordinary_digit (d : List Byte) (s : MachineState) (late : Bool) (m a n digit u : Nat)
    (al : a≤1) (sum : n≤capOf late) (ordinary : digit≤baseOf late-3) (fit : digit≤n)
    (mem : readsRow s.mem (ix (rowBase late m a)) (capOf late) (row (baseOf late) m a))
    (live : u<point (row (baseOf late) m a) (n-digit))
    (input : SuffixIn s late m a n (row (baseOf late) m a n - row (baseOf late) m a (n-digit)+u)) :
    ∃ t k j, Steps (verifyImage d) s k k t ∧ k≤145 ∧ t.pc=0x270c#64 ∧ t.getReg .x20=ix j ∧
      n-j=digit ∧ (row (baseOf late) m a n-row (baseOf late) m a (n-digit)+u)-
        (row (baseOf late) m a n-row (baseOf late) m a j)=u ∧ t.mem=s.mem := by
  let w := baseOf late
  let p := row w m a
  let l := loOf w n
  let r := p n - p (n-digit)+u
  have mono := row_mono w m a
  have lk : l≤n-digit := by unfold l loOf;change digit≤w-3 at ordinary;omega
  have ru : r<p n-leftAt p l := by
    have q := left_mono p mono _ _ lk
    have ub : p (n-digit)≤p n := mono (n-digit) n (by omega)
    change u<point p (n-digit) at live;rw [point_left] at live;unfold r;omega
  obtain ⟨t,k,path,cost,pc,out,mm⟩ := ordinary_caller_index d s late m a n r p input al sum mem mono ru
  have width : w≤66 := by cases late <;> decide
  obtain ⟨chosen,res,_⟩ := ordinary_choice p mono w n digit u width ordinary fit live
  exact ⟨t,k,_,path,cost,pc,out,chosen,res,mm⟩

end ShrincsGolfCandidate.Enum15.Full.Gate16
