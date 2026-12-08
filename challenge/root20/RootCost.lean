import ShrincsGolfCandidate.Enum15.Full.Root20.RootDigits
import ShrincsGolfCandidate.Enum15.Full.Root20.RootScan
namespace ShrincsGolfCandidate.Enum15.Full.Root20
open ShrincsGolfCandidate.Enum15
open ShrincsGolfCandidate.Enum15.Language

/-- Exact number of links in range(w-1-d,w-1) for the verified WOTS chains. -/
def chainCosts (w : Nat) (ds : List Nat) := (ds.map (fun d => (w-1)-(w-1-d))).sum
theorem chain_sum (w : Nat) (ds : List Nat) (valid : ∀ d∈ds,d<w) : chainCosts w ds=ds.sum := by
  induction ds with
  | nil => rfl
  | cons d xs ih =>
    have hd:=valid d List.mem_cons_self
    have ht:=ih (fun x hx=>valid x (List.mem_cons_of_mem _ hx))
    change ((w-1)-(w-1-d))+chainCosts w xs=d+xs.sum
    rw [ht];omega

theorem decoded_chain_cost {C w n s t : Nat} {a : Answer} {ds : List Nat}
    (got : vector20 C w n s t a=some ds) : chainCosts w ds=s := by
  obtain ⟨_,sum,bound,_⟩:=(legal_shape w n s 1 ds).1 (decoded_legal got)
  exact (chain_sum w ds bound).trans sum

/-- One forest layer: six full left chains, six selected right suffixes and a
seventh selected suffix; each of the six binary combines hashes one frame. -/
def forestCost (ds : List Nat) :=
  let caps:=[3,4,5,6,7,7,8]
  32+6+((caps.zip ds).map fun v=>v.1-(v.1-v.2)).sum

theorem forest_54 (d0 d1 d2 d3 d4 d5 d6 : Nat)
    (a0:d0≤3) (a1:d1≤4) (a2:d2≤5) (a3:d3≤6) (a4:d4≤7) (a5:d5≤7) (a6:d6≤8)
    (sum:d0+d1+d2+d3+d4+d5+d6=16) : forestCost [d0,d1,d2,d3,d4,d5,d6]=54 := by
  change 32+6+(3-(3-d0)+(4-(4-d1)+(5-(5-d2)+(6-(6-d3)+(7-(7-d4)+(7-(7-d5)+(8-(8-d6)+0)))))))=54
  omega

/-- Charges of the public verification specification. Includes the message hash,
eight forest layers plus seven cross-layer combines and two owner-tree hashes;
four WOTS digests and six-block leaf hashes; all HT climbs but the last hash. -/
def prefixBlocks (f w0 w1 w2 w3 : Nat) :=
  1+8*f+7+2+4+(w0+w1+w2+w3)+4*6+((9-1)+(9-1)+(10-1)+(9-1))

theorem recorded_schedule {t0 t1 t2 t3 : Nat} {a0 a1 a2 a3 : Answer} {v0 v1 v2 v3 : List Nat}
    (w0:vector20 56317 65 20 521 t0 a0=some v0)
    (w1:vector20 56317 65 20 521 t1 a1=some v1)
    (w2:vector20 54837 43 22 400 t2 a2=some v2)
    (w3:vector20 55810 43 22 399 t3 a3=some v3)
    (q f : Nat) (accept : Nat → Bool) :
    let preCost:=prefixBlocks 54 (chainCosts 65 v0) (chainCosts 65 v1) (chainCosts 43 v2) (chainCosts 43 v3)
    preCost=2344 ∧ preCost+(scan accept (lifts q f)).1≤2364 := by
  simp only [decoded_chain_cost w0,decoded_chain_cost w1,decoded_chain_cost w2,decoded_chain_cost w3]
  have h:=Nat.le_trans (scan_bound accept (lifts q f)) (at_most_twenty q f)
  change 2344=2344 ∧ 2344+(scan accept (lifts q f)).1≤2364
  omega
end ShrincsGolfCandidate.Enum15.Full.Root20
