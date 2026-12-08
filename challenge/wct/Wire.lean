import Init.Data.BitVec.Lemmas
import Init.Data.List.OfFn
/- The official Bytes n is BitVec (8*n). All indices below are little-endian bit positions. -/
namespace ShrincsGolfCandidate.WctCompact
abbrev N := 28784 -- 3598 * 8
abbrev B := 28792 -- 3599 * 8
abbrev P := 28637 -- bit 5 of byte 3579
abbrev T := 28664 -- bit 0 of byte 3583

def e (i : Nat) : Nat := if i = P then T else if T ≤ i ∧ i < T+8 then N+(i-T) else i
/-- The out-of-range source index N returns zero. -/
def d (i : Nat) : Nat := if i = P then N else if i=T then P else
  if T<i ∧ i<T+8 then N else if N≤i then T+(i-N) else i

theorem e_lt {i : Nat} (hi : i<N) : e i < B := by
  simp only [e,N,B,P,T] at *
  repeat' split
  all_goals omega

theorem d_le {i : Nat} (hi : i<B) : d i ≤ N := by
  simp only [d,N,B,P,T] at *
  repeat' split
  all_goals omega

theorem d_e {i : Nat} (hi : i<N) : d (e i)=i := by
  change i<28784 at hi
  by_cases hp : i=28637
  · subst i; decide
  · by_cases hm : 28664≤i ∧ i<28664+8
    · simp (disch := omega) [d,e,P,T,N,hp,hm]
      repeat' split
      all_goals omega
    · simp (disch := omega) [d,e,P,T,N,hp,hm]
      repeat' split
      all_goals omega

theorem e_d {i : Nat} (hi : i<B) (h : d i ≠ N) : e (d i)=i := by
  change i<28792 at hi
  by_cases hp : i=28637
  · subst i; exact False.elim (h (by decide))
  · by_cases ht : i=28664
    · subst i; decide
    · by_cases hm : 28664<i ∧ i<28664+8
      · exfalso; apply h; simp [d,P,T,N,hp,ht,hm]
      · by_cases hn : 28784≤i
        · simp (disch := omega) [e,d,P,T,N,hp,ht,hm,hn]
          repeat' split
          all_goals omega
        · simp (disch := omega) [e,d,P,T,N,hp,ht,hm,hn]
          omega

def build {n : Nat} (f : Nat → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (n := n) (fun i => f i.val))).cast List.length_ofFn

theorem at_build {n : Nat} (f : Nat → Bool) {i : Nat} (hi : i<n) :
    (build (n:=n) f).getLsbD i=f i := by
  rw [build,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  have hj : i < (List.ofFn (n := n) (fun j => f j.val)).length := by simpa using hi
  rw [List.getElem?_eq_getElem hj]
  exact List.getElem_ofFn hj

def pack (y : BitVec B) : BitVec N := build fun i => y.getLsbD (e i)
def expand (x : BitVec N) : BitVec B := build fun i => x.getLsbD (d i)
def Domain (y : BitVec B) : Prop := ∀ i, i<B → d i=N → y.getLsbD i=false

theorem pack_expand (x : BitVec N) : pack (expand x)=x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [pack,at_build _ hi,expand,at_build _ (e_lt hi),d_e hi]

theorem expand_domain (x : BitVec N) : Domain (expand x) := by
  intro i hi h; rw [expand,at_build _ hi,h,BitVec.getLsbD_of_ge x N (by decide)]

theorem expand_pack (y : BitVec B) (h : Domain y) : expand (pack y)=y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [expand,at_build _ hi]
  by_cases h0 : d i=N
  · rw [h0,BitVec.getLsbD_of_ge _ N (by decide),h i hi h0]
  · have hj := d_le hi
    rw [pack,at_build _ (show d i<N by omega),e_d hi h0]

theorem domain_iff (y : BitVec B) : Domain y ↔
    y.getLsbD P=false ∧ ∀ i, T<i → i<T+8 → y.getLsbD i=false := by
  constructor
  · intro h; constructor
    · exact h P (by decide) (by decide)
    · intro i ha hb; simp only [T] at ha hb; apply h i (by simp only [B]; omega)
      simp [d,P,T,show i≠28637 by omega,show i≠28664 by omega,ha,hb]
  · rintro ⟨hP,hT⟩ i hi hz
    by_cases he : i=P
    · simpa [he] using hP
    · by_cases hm : T<i ∧ i<T+8
      · exact hT i hm.1 hm.2
      · simp only [d,N,B,P,T] at *
        repeat' split at hz
        all_goals omega

theorem expand_injective {x x' : BitVec N} (h : expand x=expand x') : x=x' := by
  simpa only [pack_expand] using congrArg pack h

/-- Strong freshness includes the same message signed twice and exact old signature reuse. -/
theorem signed_pair_iff {m m' : BitVec 256} (x : BitVec N) (y : BitVec B) (h : Domain y) :
    (m,x)=(m',pack y) ↔ (m,expand x)=(m',y) := by
  simp only [Prod.mk.injEq]; constructor
  · rintro ⟨hm,hx⟩; exact ⟨hm,hx ▸ expand_pack y h⟩
  · rintro ⟨hm,hx⟩; exact ⟨hm,by simpa only [pack_expand] using congrArg pack hx⟩

theorem no_new_oracle_budget :
    (2924*5024 ≤ 4121*3598) ∧ (80345+1+130*2924+14 ≤ 200*3598) ∧
    (26000000000+12601+21+130+11+1 < 2^36) := by decide
end ShrincsGolfCandidate.WctCompact
