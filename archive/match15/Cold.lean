import ShrincsGolfCandidate.Enum15.Full.Match15.Stopped
import Init.Data.List.Perm
import Init.Data.List.Range
import Init.Data.List.Count
import Init.Omega

namespace ShrincsGolfCandidate.Enum15.Full.Match15
set_option maxRecDepth 8192

/-- The quotient above bit 119 suffices for the cold-search bound. This
intentionally gives up the modulo-132 gain in the tighter binding estimate. -/
def remainderCode (x : A256) : Nat :=
    x.toNat / 2^120

private theorem reduced_nat (x : A256) :
    (reduceN x).toNat = x.toNat % 2^120 + (x.toNat / 2^128 % 2^64 % 132) * 2^120 := by
  simp only [reduceN,BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
    Nat.pow_zero,Nat.div_one]
  exact Nat.mod_eq_of_lt (by omega)

theorem remainder_bound (x : A256) : remainderCode x < 2^136 := by
  have hx:=x.isLt
  unfold remainderCode
  omega

theorem reduced_pair_injective {a b : A256} (h : reduceN a=reduceN b)
    (c : remainderCode a=remainderCode b) : a=b := by
  have hh:=congrArg BitVec.toNat h
  rw [reduced_nat,reduced_nat] at hh
  have low := congrArg (· % 2^120) hh
  simp at low
  unfold remainderCode at c
  apply BitVec.eq_of_toNat_eq
  omega

private theorem same_slice (u v a b c : Nat) (h : u%c=v%c) (d : a*b ∣ c) :
    u/a%b=v/a%b := by
  have small:=congrArg (· % (a*b)) h
  simp only [Nat.mod_mod_of_dvd _ d] at small
  exact (Nat.mod_mul_right_div_self u a b).symm.trans
    ((congrArg (· / a) small).trans (Nat.mod_mul_right_div_self v a b))

private theorem low120 (x : A256) : (reduceN x).toNat%2^120=x.toNat%2^120 := by
  rw [reduced_nat];simp

private theorem label_divisor : (2^16*2^15 : Nat) ∣ 2^120 := ⟨2^89,by decide +kernel⟩

theorem terminal_label (x : A256) :
    (labN (reduceN x)).toNat = x.toNat / 2^16 % 2^15 := by
  unfold labN
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  exact same_slice (reduceN x).toNat x.toNat (2^16) (2^15) (2^120) (low120 x) label_divisor

def alphabet (w : Nat) := (List.range (2^w)).map (BitVec.ofNat w)
theorem alphabet_nodup (w : Nat) : (alphabet w).Nodup := by
  unfold alphabet
  rw [List.Nodup,List.pairwise_map]
  apply List.nodup_range.imp_of_mem
  intro x y hx hy ne eq
  have e:=congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (List.mem_range.mp hx),
    Nat.mod_eq_of_lt (List.mem_range.mp hy)] at e
  exact ne e

theorem alphabet_size (w : Nat) : (alphabet w).length=2^w := by simp [alphabet]
theorem mem_alphabet (a : BitVec w) : a∈alphabet w := by
  apply List.mem_map.mpr
  exact ⟨a.toNat,List.mem_range.mpr a.isLt,by simp⟩

/-- Cardinality of the preimage of any one historical row (128-bit node).
The alphabet is listed symbolically: no enumeration of its 2^256 elements. -/
theorem one_node_count (xs : List A256) (nd : xs.Nodup) (v : N128) :
    (xs.filter (fun a=>reduceN a==v)).length ≤ 2^136 := by
  let ys:=xs.filter (fun a=>reduceN a==v)
  have hy : ys.Nodup := nd.sublist (List.filter_sublist ..)
  have hc : (ys.map remainderCode).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply hy.imp_of_mem
    intro a b ha hb ne eq
    have ea:= (List.mem_filter.mp ha).2
    have eb:= (List.mem_filter.mp hb).2
    exact ne (reduced_pair_injective ((beq_iff_eq.mp ea).trans (beq_iff_eq.mp eb).symm) eq)
  have bound : ys.map remainderCode ⊆ List.range (2^136) := by
    intro x h
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp h
    exact List.mem_range.mpr (remainder_bound _)
  have := hc.length_le_of_subset bound
  simpa only [List.length_map,List.length_range,ys] using this

private theorem count_union (xs : List X) (p q : X → Bool) :
    xs.countP (fun x=>p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h:p x <;> cases h':q x <;> simp [h,h'] <;> omega

private theorem count_compl (xs : List X) (p : X → Bool) :
    xs.countP (fun x=> !p x)+xs.countP p=xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h:p x <;> simp [h] <;> omega

noncomputable section
local instance : DecidableEq Q := Classical.typeDecidableEq Q

def reach (s : MergeSite) (fixed : N128) (a : A256) := siteQuery s fixed (reduceN a)
def occupied (old : List Q) (q : Q) := decide (q∈old)

theorem cached_one (xs : List A256) (nd : xs.Nodup) (s : MergeSite) (f : N128) (q : Q) :
    xs.countP (fun a=>decide (reach s f a=q)) ≤ 2^136 := by
  by_cases e : ∃v, siteQuery s f v=q
  · obtain ⟨v,rfl⟩:=e
    have eq : (fun a=>decide (reach s f a=siteQuery s f v)) = (fun a=>reduceN a==v) := by
      funext a;apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,beq_iff_eq]
      exact ⟨fun h=>(row_hit h).2.2,fun h=>by simp [reach,h]⟩
    rw [eq,List.countP_eq_length_filter];exact one_node_count xs nd v
  · have z : xs.countP (fun a=>decide (reach s f a=q))=0 := by
      apply List.countP_eq_zero.mpr
      intro a _;simp only [decide_eq_true_eq];exact fun h=>e ⟨_,h⟩
    rw [z];exact Nat.zero_le _

theorem cached_union (xs : List A256) (nd : xs.Nodup) (old : List Q) (s : MergeSite) (f : N128) :
    xs.countP (fun a=>occupied old (reach s f a)) ≤ old.length*2^136 := by
  induction old with
  | nil => simp [occupied]
  | cons q qs ih =>
    have eq : (fun a=>occupied (q::qs) (reach s f a)) =
        (fun a=>decide (reach s f a=q) || occupied qs (reach s f a)) := by
      funext a;simp [occupied,List.mem_cons]
    rw [eq]
    refine Nat.le_trans (count_union _ _ _) ?_
    have h:=cached_one xs nd s f q
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega

def freshRows (old : List Q) (s : MergeSite) (f : N128) :=
  (alphabet 256).filter (fun a=> !occupied old (reach s f a))

theorem fresh_count (old : List Q) (s : MergeSite) (f : N128) :
    2^256-old.length*2^136 ≤ (freshRows old s f).length := by
  have h:=cached_union (alphabet 256) (alphabet_nodup 256) old s f
  have eq:= count_compl (alphabet 256) (fun a=>occupied old (reach s f a))
  rw [alphabet_size, List.countP_eq_length_filter (p:=fun a=> !occupied old (reach s f a))] at eq
  have room (a b c d : Nat) (he : a+b=c) (hl : b≤d) : c-d≤a := by omega
  exact room _ _ _ _ eq h

/-- Give the last draw as a uniform pair: 241 free bits and the label.
Changing the order of enumeration does not change the uniform answer law. -/
def terminalRaw (y : Lab15) (z : BitVec 241) : A256 :=
  (z.extractLsb' 16 225) ++ (y ++ (z.extractLsb' 0 16))
def unpackTerminal (a : A256) : Lab15 × BitVec 241 :=
  let top:=a.extractLsb' 31 225;let bot:=a.extractLsb' 0 31
  (bot.extractLsb' 16 15,top ++ bot.extractLsb' 0 16)

theorem terminal_inverse (y : Lab15) (z : BitVec 241) :
    unpackTerminal (terminalRaw y z)=(y,z) := by
  simp only [unpackTerminal,terminalRaw,BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right,BitVec.extractLsb'_append_extractLsb']

theorem terminal_surjective (x : A256) :
    terminalRaw (unpackTerminal x).1 (unpackTerminal x).2=x := by
  simp only [unpackTerminal,terminalRaw,BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right,BitVec.extractLsb'_append_extractLsb']

theorem terminal_target (y : Lab15) (z : BitVec 241) : labN (reduceN (terminalRaw y z))=y := by
  apply BitVec.eq_of_toNat_eq
  rw [terminal_label]
  have h : (terminalRaw y z).extractLsb' 16 15=y := by
    unfold terminalRaw
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide : 16+15≤15+16),
      BitVec.extractLsb'_append_eq_left]
  exact (congrArg BitVec.toNat h) |> fun eq=>by
    simpa only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] using eq

def lqs (f : FixedHalves) (j : Nat) (a b c : A256) :=
  [padQ f.seed false j,reach .l5 f.l5 a,reach .l6 f.l6 b,reach .l7 f.l7 c]
def rqs (f : FixedHalves) (j : Nat) (a b : A256) :=
  [padQ f.seed true j,reach .r6 f.r6 a,reach .r7 f.r7 b]

private theorem sites_ne (s t : MergeSite) (d : s≠t) (f g : N128) (a b : A256) :
    reach s f a≠reach t g b := fun e=>d (row_hit e).1

private theorem pad_ne (f : FixedHalves) (side : Bool) (j : Nat) (s : MergeSite) (x : N128) (a : A256) :
    padQ f.seed side j≠reach s x a := pad_not_row f.seed side j s x (reduceN a) 

theorem left_distinct (f : FixedHalves) (j : Nat) (a b c : A256) : (lqs f j a b c).Nodup := by
  simp [lqs,List.nodup_cons,pad_ne,sites_ne .l5 .l6 (by decide),sites_ne .l5 .l7 (by decide),
    sites_ne .l6 .l7 (by decide)]
theorem right_distinct (f : FixedHalves) (j : Nat) (a b : A256) : (rqs f j a b).Nodup := by
  simp [rqs,List.nodup_cons,pad_ne,sites_ne .r6 .r7 (by decide)]

private theorem fresh_absent (old : List Q) (s : MergeSite) (f : N128) (x : A256)
    (h : x∈freshRows old s f) : reach s f x∉old := by
  have :=(List.mem_filter.mp h).2
  simpa only [Bool.not_eq_true',occupied,decide_eq_false_iff_not] using this

/-- Every favorable predecessor tape is a sequence of distinct fresh real queries,
even though the second and subsequent query addresses are computed adaptively. -/
theorem left_new (old : List Q) (f : FixedHalves) (j : Nat) (a b c : A256)
    (pad : padQ f.seed false j∉old) (ha : a∈freshRows old .l5 f.l5)
    (hb : b∈freshRows old .l6 f.l6) (hc : c∈freshRows old .l7 f.l7) :
    ∀q∈lqs f j a b c,q∉old := by
  intro q h;simp only [lqs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact pad
  · exact fresh_absent _ _ _ _ ha
  · exact fresh_absent _ _ _ _ hb
  · exact fresh_absent _ _ _ _ hc

theorem right_new (old : List Q) (f : FixedHalves) (j : Nat) (a b : A256)
    (pad : padQ f.seed true j∉old) (ha : a∈freshRows old .r6 f.r6)
    (hb : b∈freshRows old .r7 f.r7) : ∀q∈rqs f j a b,q∉old := by
  intro q h;simp only [rqs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact pad
  · exact fresh_absent _ _ _ _ ha
  · exact fresh_absent _ _ _ _ hb

/-- Both directions; none of these keys can be sampled again after it has
been observed. A successful tuple fixes exactly these four (or three) cells. -/
theorem left_cylinder (g : Q → A256) (f : FixedHalves) (j : Nat) (a b c d : A256) :
    (leftTrial f j).views g=[a,b,c,d] ↔ g (padQ f.seed false j)=a ∧
      g (reach .l5 f.l5 a)=b ∧ g (reach .l6 f.l6 b)=c ∧ g (reach .l7 f.l7 c)=d := by
  simp only [leftTrial,rawAsk,rawDone,Reader.views,id_eq,List.cons.injEq,and_true,reach,siteQuery,addr]
  constructor <;> rintro ⟨rfl,rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem right_cylinder (g : Q → A256) (f : FixedHalves) (j : Nat) (a b c : A256) :
    (rightTrial f j).views g=[a,b,c] ↔ g (padQ f.seed true j)=a ∧
      g (reach .r6 f.r6 a)=b ∧ g (reach .r7 f.r7 b)=c := by
  simp only [rightTrial,rawAsk,rawDone,Reader.views,id_eq,List.cons.injEq,and_true,reach,siteQuery,addr]
  constructor <;> rintro ⟨rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩

private theorem floor_count (old : List Q) (m : old.length≤2^22) (s : MergeSite) (v : N128) :
    2^256-2^158 ≤ (freshRows old s v).length := by
  have h:=Nat.mul_le_mul_right (2^136) m
  exact Nat.le_trans (Nat.sub_le_sub_left h _) (fresh_count old s v)

def leftMass (old : List Q) (f : FixedHalves) (k : Nat) :=
  (freshRows old .l5 f.l5).length * (freshRows old .l6 f.l6).length *
  (freshRows old .l7 f.l7).length * (k * 2^241)
def rightMass (old : List Q) (f : FixedHalves) (k : Nat) :=
  (freshRows old .r6 f.r6).length * (freshRows old .r7 f.r7).length * (k * 2^241)

theorem left_fraction (old : List Q) (m : old.length≤2^22) (f : FixedHalves) (k : Nat)
    (h : 32768-159≤k) : 127*(2^256)^4 ≤ 128*leftMass old f k := by
  have n := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (floor_count old m .l5 f.l5)
    (floor_count old m .l6 f.l6)) (floor_count old m .l7 f.l7)) (Nat.mul_le_mul_right (2^241) h)
  exact Nat.le_trans (by decide +kernel) (Nat.mul_le_mul_left 128 n)

theorem right_fraction (old : List Q) (m : old.length≤2^22) (f : FixedHalves) (k : Nat)
    (h : 160≤k) : (2^256)^3 ≤ 208*rightMass old f k := by
  have n := Nat.mul_le_mul (Nat.mul_le_mul (floor_count old m .r6 f.r6)
    (floor_count old m .r7 f.r7)) (Nat.mul_le_mul_right (2^241) h)
  exact Nat.le_trans (by decide +kernel) (Nat.mul_le_mul_left 208 n)

/-- Replacing a single previously unobserved raw answer leaves all old answers
unchanged. The inverse frees exactly one arbitrary 256-bit coordinate. -/
def oldFibre (old : List Q) (base : Q → A256) :=
    {g : Q → A256 // ∀ x∈old,g x=base x}
def setRow (g : Q → A256) (q : Q) (a : A256) := fun x=>if x=q then a else g x
def setFresh (old : List Q) (base : Q → A256) (q : Q) (hq : q∉old)
    (g : oldFibre old base) (a : A256) : oldFibre old base :=
  ⟨setRow g.val q a,fun x hx=>by
    have ne : x≠q := fun h=>hq (h ▸ hx)
    simp only [setRow,if_neg ne];exact g.property x hx⟩

def pinOne (old : List Q) (base : Q → A256) (q : Q) (hq : q∉old) (a : A256)
    (g : oldFibre old base) : A256 × {k : oldFibre old base // k.val q=a} :=
  (g.val q,⟨setFresh old base q hq g a,by simp [setFresh,setRow]⟩)
def freeOne (old : List Q) (base : Q → A256) (q : Q) (hq : q∉old) (a : A256)
    (v : A256 × {k : oldFibre old base // k.val q=a}) : oldFibre old base :=
  setFresh old base q hq v.2.val v.1

theorem pin_free (old : List Q) (base : Q → A256) (q : Q) (hq : q∉old) (a : A256)
    (v : A256 × {k : oldFibre old base // k.val q=a}) :
    pinOne old base q hq a (freeOne old base q hq a v)=v := by
  apply Prod.ext
  · simp [pinOne,freeOne,setFresh,setRow]
  · apply Subtype.ext;apply Subtype.ext;funext i
    by_cases eq:i=q
    · subst i;simpa [pinOne,freeOne,setFresh,setRow] using v.2.property.symm
    · simp [pinOne,freeOne,setFresh,setRow,eq]
theorem free_pin (old : List Q) (base : Q → A256) (q : Q) (hq : q∉old) (a : A256)
    (g : oldFibre old base) : freeOne old base q hq a (pinOne old base q hq a g)=g := by
  apply Subtype.ext;funext i
  by_cases eq:i=q <;> simp [pinOne,freeOne,setFresh,setRow,eq]

theorem left_wins (g : Q → A256) (f : FixedHalves) (j : Nat) (a b c : A256)
    (y : Lab15) (z : BitVec 241)
    (h : (leftTrial f j).views g=[a,b,c,terminalRaw y z]) :
    labN ((leftTrial f j).result g)=y := by
  obtain ⟨ha,hb,hc,hd⟩:=(left_cylinder ..).mp h
  change labN (reduceN (g (reach .l7 f.l7 (g (reach .l6 f.l6 (g (reach .l5 f.l5 (g (padQ f.seed false j)))))))))=y
  rw [ha,hb,hc,hd];exact terminal_target _ _
theorem right_wins (g : Q → A256) (f : FixedHalves) (j : Nat) (a b : A256)
    (y : Lab15) (z : BitVec 241)
    (h : (rightTrial f j).views g=[a,b,terminalRaw y z]) :
    labN ((rightTrial f j).result g)=y := by
  obtain ⟨ha,hb,hc⟩:=(right_cylinder ..).mp h
  change labN (reduceN (g (reach .r7 f.r7 (g (reach .r6 f.r6 (g (padQ f.seed true j)))))))=y
  rw [ha,hb,hc];exact terminal_target _ _

theorem history_room : 416*941+411+4*1024+3*32768+4+1 < 2^22 := by decide +kernel

end

end ShrincsGolfCandidate.Enum15.Full.Match15
