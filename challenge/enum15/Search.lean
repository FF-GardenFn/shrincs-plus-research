import Init.Omega
namespace ShrincsGolfCandidate.Enum15.Search

/-- The midpoint and comparisons are the ones in unrank.c. Fuel makes the probe count observable. -/
def lower (p : Nat → Nat) (t : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, l, _ => (l,0)
  | f+1, l, h => if l<h then
      let m := l+(h-l)/2
      let next := if p m ≤ t then lower p t f (m+1) h else lower p t f l m
      (next.1,next.2+1)
    else (l,0)

theorem lower_spec (p : Nat → Nat) (mono : ∀ i j, i≤j → p i≤p j) (t fuel : Nat)
    (l h : Nat) (ord : l≤h) (hit : t<p h) (span : h-l < 2^fuel) :
    let out := lower p t fuel l h
    l≤out.1 ∧ out.1≤h ∧ t<p out.1 ∧ (∀ i, l≤i → i<out.1 → p i≤t) ∧ out.2≤fuel := by
  induction fuel generalizing l h with
  | zero =>
    have he : l=h := by change h-l<1 at span;omega
    subst h;simp [lower,hit];intro i hi hj;omega
  | succ f ih =>
    rw [Nat.pow_succ] at span
    by_cases lt : l<h
    · let m := l+(h-l)/2
      have ml : l≤m := by dsimp [m];omega
      have mh : m<h := by dsimp [m];omega
      have sz1 : h-(m+1)<2^f := by dsimp [m];omega
      have sz2 : m-l<2^f := by dsimp [m];omega
      by_cases hm : p m≤t
      · obtain ⟨lb,ub,ok,first,cost⟩ := ih (m+1) h mh hit sz1
        change l≤(lower p t (f+1) l h).1 ∧ _
        simp only [lower,if_pos lt,if_pos (show p (l+(h-l)/2)≤t from hm)]
        refine ⟨Nat.le_trans ml (Nat.le_trans (Nat.le_succ m) lb),ub,ok,?_,Nat.succ_le_succ cost⟩
        intro i _hlo hii
        by_cases pre : i≤m
        · exact Nat.le_trans (mono _ _ pre) hm
        · exact first i (by omega) hii
      · obtain ⟨lb,ub,ok,first,cost⟩ := ih l m ml (by omega) sz2
        change l≤(lower p t (f+1) l h).1 ∧ _
        simp only [lower,if_pos lt,if_neg (show ¬p (l+(h-l)/2)≤t from hm)]
        exact ⟨lb,Nat.le_trans ub (Nat.le_of_lt mh),ok,first,Nat.succ_le_succ cost⟩
    · have he : l=h := by omega
      subst h;simp [lower,hit];intro i hi hj;omega

def point (p : Nat → Nat) (k : Nat) := p k - (if k=0 then 0 else p (k-1))

/-- The ordinary-digit branch: for a given valid digit and suffix rank, the search returns that
digit, leaves exactly the suffix rank, and takes at most six probes for the actual radices. -/
theorem ordinary_choice (p : Nat → Nat) (mono : ∀ i j, i≤j → p i≤p j)
    (w s d u : Nat) (width : w ≤ 66) (ordinary : d≤w-3) (sum : d≤s)
    (live : u < point p (s-d)) :
    let lo := s-(w-3)
    let r := p s-p (s-d)+u
    let out := lower p (p s-1-r) 6 lo s
    s-out.1=d ∧ r-(p s-p out.1)=u ∧ out.2≤6 := by
  let k := s-d
  let lo := s-(w-3)
  let r := p s-p k+u
  let t := p s-1-r
  have kl : lo≤k := by dsimp [lo,k];omega
  have ks : k≤s := by dsimp [k];omega
  have pk := mono k s ks
  have cell : u < p k - (if k=0 then 0 else p (k-1)) := live
  have uk : u < p k := by omega
  have hitk : t < p k := by dsimp [t,r];omega
  have before : k≠0 → p (k-1)≤t := by
    intro nz;rw [if_neg nz] at cell;dsimp [t,r];omega
  have span : s-lo<2^6 := by change s-(s-(w-3))<64;omega
  obtain ⟨ol,oh,ot,first,cost⟩ := lower_spec p mono t 6 lo s (by omega) (by omega) span
  let x := (lower p t 6 lo s).1
  have ox : x=k := by
    have hlow : k≤x := by
      by_cases h : k≤x
      · exact h
      · have hk : k≠0 := by omega
        have bound := mono x (k-1) (by omega)
        have pre := before hk
        change t<p x at ot
        omega
    have hupp : x≤k := by
      by_cases h : x≤k
      · exact h
      · have := first k kl (by change k<x;omega)
        omega
    omega
  change s-x=d ∧ r-(p s-p x)=u ∧ _
  rw [ox];refine ⟨?_,?_,cost⟩
  · dsimp [k];omega
  · dsimp [r];omega

end ShrincsGolfCandidate.Enum15.Search
