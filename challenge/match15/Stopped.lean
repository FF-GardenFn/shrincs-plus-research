import PinnedQuery
import Init.Data.BitVec.Lemmas
namespace ShrincsGolfCandidate.Enum15.Full.Match15
set_option maxRecDepth 8192

/-- A deterministic reader with an observation at each adaptive query. Terminal
statuses include failures. For a full audit log use the identity observation. -/
inductive Reader (I A V R : Type) where
  | done (out : R)
  | ask (q : I) (see : A → V) (next : V → Reader I A V R)

namespace Reader
variable {I A V R : Type}
def views (g : I → A) : Reader I A V R → List V
  | .done _ => []
  | .ask q see k => see (g q) :: views g (k (see (g q)))
def queries (g : I → A) : Reader I A V R → List I
  | .done _ => []
  | .ask q see k => q :: queries g (k (see (g q)))
def result (g : I → A) : Reader I A V R → R
  | .done r => r
  | .ask q see k => result g (k (see (g q)))

/-- All constraints on ONE raw table row after observing h's stopped path.
Revisiting i intersects another predicate, not another table coordinate. -/
def Cell (h : I → A) : Reader I A V R → I → A → Prop
  | .done _, _, _ => True
  | .ask q see k, i, a =>
      (i=q → see a=see (h q)) ∧ Cell h (k (see (h q))) i a

end Reader

variable {I A V R : Type}

theorem history_iff_cells (p : Reader I A V R) (h g : I → A) :
    p.views g=p.views h ↔ ∀ i, p.Cell h i (g i) := by
  induction p with
  | done => simp [Reader.views,Reader.Cell]
  | ask q see next ih =>
    simp only [Reader.views,List.cons.injEq,Reader.Cell]
    constructor
    · rintro ⟨head,tail⟩ i
      rw [head] at tail
      exact ⟨fun e => by subst i; exact head,(ih _).mp tail i⟩
    · intro f
      have head:see (g q)=see (h q):=(f q).1 rfl
      refine ⟨head,?_⟩
      rw [head]; exact (ih _).mpr (fun i=>(f i).2)

theorem same_outcome_and_bill (p : Reader I A V R) (h g : I → A) (v : p.views g=p.views h) :
    p.result g=p.result h ∧ p.queries g=p.queries h := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | ask q see next ih =>
    obtain ⟨head,tail⟩:=List.cons.inj v
    rw [head] at tail
    obtain ⟨res,qs⟩:=ih _ tail
    simp only [Reader.result,Reader.queries,head,res,qs,and_self]

def Accepted (p : Reader I A V R) (h : I → A) (W : I → A → Prop) :=
  {g : I → A // p.views g=p.views h ∧ ∀ i, W i (g i)}
def Cells (p : Reader I A V R) (h : I → A) (W : I → A → Prop) :=
  (i : I) → {a : A // p.Cell h i a ∧ W i a}
def splitTable (p : Reader I A V R) (h : I → A) (W : I → A → Prop) (g : Accepted p h W) : Cells p h W :=
  fun i=>⟨g.val i,(history_iff_cells p h g.val).mp g.property.1 i,g.property.2 i⟩
def joinTable (p : Reader I A V R) (h : I → A) (W : I → A → Prop) (x : Cells p h W) : Accepted p h W :=
  ⟨fun i=>(x i).val,(history_iff_cells p h _).mpr (fun i=>(x i).property.1),fun i=>(x i).property.2⟩

/-- Explicit two-sided equivalence; on any finite footprint this is the product
of the sizes of the allowed raw cells, also for an arbitrary partial-table restriction W. -/
theorem table_left (p : Reader I A V R) (h : I → A) (W : I → A → Prop) (g : Accepted p h W) :
    joinTable p h W (splitTable p h W g)=g := by apply Subtype.ext;rfl
theorem table_right (p : Reader I A V R) (h : I → A) (W : I → A → Prop) (x : Cells p h W) :
    splitTable p h W (joinTable p h W x)=x := by funext i;apply Subtype.ext;rfl

def FullReads : Reader I A A R → Prop
  | .done _ => True
  | .ask _ see next => (∀ a, see a=a) ∧ ∀ v, FullReads (next v)

theorem full_cell (p : Reader I A A R) (raw : FullReads p) (h : I → A) (i : I) (a : A) :
    p.Cell h i a ↔ (i∈p.queries h → a=h i) := by
  induction p with
  | done => simp [Reader.Cell,Reader.queries]
  | ask q see next ih =>
    obtain ⟨ident,children⟩:=raw
    simp only [Reader.Cell,Reader.queries,List.mem_cons,ident,ih _ (children _)]
    constructor
    · rintro ⟨head,tail⟩ (eq|mem)
      · subst i;exact head rfl
      · exact tail mem
    · intro f
      exact ⟨fun hi=>by subst i;exact f (Or.inl rfl),fun ht=>f (Or.inr ht)⟩

theorem full_history (p : Reader I A A R) (raw : FullReads p) (h g : I → A) :
    p.views g=p.views h ↔ ∀ i, i∈p.queries h → g i=h i := by
  rw [history_iff_cells]
  exact forall_congr' (fun i=>full_cell p raw h i (g i))

/-- A fresh cache-coordinate can be changed while fixing the FULL stopped execution;
a previously answered coordinate cannot be resampled just because its projected label agrees. -/
theorem patch_unseen [DecidableEq I] (p : Reader I A A R) (raw : FullReads p) (h : I → A)
    (q : I) (absent : q∉p.queries h) (a : A) :
    p.views (fun i=>if i=q then a else h i)=p.views h :=
  by
  apply (full_history p raw h _).mpr
  intro i hi
  have ne : i≠q := by intro he;subst i;exact absent hi
  exact if_neg ne

theorem conflict_seen (p : Reader I A A R) (raw : FullReads p) (h g : I → A)
    (q : I) (seen : q∈p.queries h) (ne : g q≠h q) : p.views g≠p.views h :=
  fun e=>ne ((full_history p raw h g).mp e q seen)

abbrev Q := ShrincsGolf.Query
abbrev A256 := BitVec 256
abbrev N128 := BitVec 128
abbrev Lab15 := BitVec 15
abbrev RawRun (X : Type) := Reader Q A256 A256 X
def rawDone (v : X) : RawRun X := .done v
def rawAsk (q : Q) (next : A256 → RawRun X) : RawRun X := .ask q id next
def thenRead (p : RawRun X) (k : X → RawRun Y) : RawRun Y :=
  match p with
  | .done v => k v
  | .ask q see t => .ask q see (fun a=>thenRead (t a) k)

theorem bind_full (p : RawRun X) (k : X → RawRun Y)
    (hp : FullReads p) (hk : ∀x, FullReads (k x)) : FullReads (thenRead p k) := by
  induction p with
  | done x => exact hk x
  | ask q see next ih => exact ⟨hp.1,fun v=>ih v (hp.2 v)⟩

/-- Actual 64-byte little-endian HASH frames, with the official length tag. -/
def words8 (a b c d e f g h : BitVec 64) : Q :=
  ⟨0,h ++ (g ++ (f ++ (e ++ (d ++ (c ++ (b ++ a))))))⟩
def padQ (seed : N128) (right : Bool) (ctr : Nat) : Q :=
  words8 5 (if right then 1 else 0) (BitVec.ofNat 64 ctr)
    (seed.extractLsb' 0 64) (seed.extractLsb' 64 64) 0 0 0
def mergeQ (height idx : Nat) (left right : N128) : Q :=
  words8 (BitVec.ofNat 64 (512+3*4096+idx*2^16+height*2^28)) 0
    (left.extractLsb' 0 64) (left.extractLsb' 64 64)
    (right.extractLsb' 0 64) (right.extractLsb' 64 64) 0 0
def reduceN (a : A256) : N128 :=
  BitVec.ofNat 128 ((a.extractLsb' 0 120).toNat + ((a.extractLsb' 128 64).toNat % 132)*2^120)
def labN (x : N128) : Lab15 := x.extractLsb' 16 15

structure FixedHalves where
  seed : N128
  l5 : N128
  l6 : N128
  l7 : N128
  r6 : N128
  r7 : N128


/-- Recover both fixed-width operands, without arithmetic on the 512-bit number. -/
private theorem pieces {m n : Nat} {a c : BitVec m} {b d : BitVec n}
    (e : a++b=c++d) : a=c ∧ b=d := by
  have hi:=congrArg (fun x : BitVec (m+n)=>x.extractLsb' n m) e
  have lo:=congrArg (fun x : BitVec (m+n)=>x.extractLsb' 0 n) e
  simp only [BitVec.extractLsb'_append_eq_left] at hi
  simp only [BitVec.extractLsb'_append_eq_right] at lo
  exact ⟨hi,lo⟩

theorem block_injective (a b c d e f g h a' b' c' d' e' f' g' h' : BitVec 64)
    (eq : words8 a b c d e f g h=words8 a' b' c' d' e' f' g' h') :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' ∧ e=e' ∧ f=f' ∧ g=g' ∧ h=h' := by
  have v : h++(g++(f++(e++(d++(c++(b++a))))))=h'++(g'++(f'++(e'++(d'++(c'++(b'++a')))))) :=
    eq_of_heq (Sigma.mk.inj eq).2
  obtain ⟨hh,v⟩:=pieces v
  obtain ⟨hg,v⟩:=pieces v
  obtain ⟨hf,v⟩:=pieces v
  obtain ⟨he,v⟩:=pieces v
  obtain ⟨hd,v⟩:=pieces v
  obtain ⟨hc,v⟩:=pieces v
  obtain ⟨hb,ha⟩:=pieces v
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩

private theorem two_words {a b : N128} (lo : a.extractLsb' 0 64=b.extractLsb' 0 64)
    (hi : a.extractLsb' 64 64=b.extractLsb' 64 64) : a=b := by
  have ea : a.extractLsb' 64 64 ++ a.extractLsb' 0 64 = a := BitVec.extractLsb'_append_extractLsb'
  have eb : b.extractLsb' 64 64 ++ b.extractLsb' 0 64 = b := BitVec.extractLsb'_append_extractLsb'
  rw [lo,hi,eb] at ea;exact ea.symm

theorem pad_coords {seed other : N128} {side side' : Bool} {j k : Nat} (hj : j<2^64) (hk : k<2^64)
    (e : padQ seed side j=padQ other side' k) : seed=other ∧ side=side' ∧ j=k := by
  obtain ⟨_,hs,hj',sl,sh,_⟩:=block_injective _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e
  have sj:=congrArg BitVec.toNat hj'
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] at sj
  exact ⟨two_words sl sh,by cases side <;> cases side' <;> first | rfl | contradiction,sj⟩

inductive MergeSite where | l5 | l6 | l7 | r6 | r7 deriving DecidableEq

def addr : MergeSite → Nat × Nat
  | .l5 => (5,3) | .l6 => (6,1) | .l7 => (7,0) | .r6 => (6,3) | .r7 => (7,1)
def siteHeader (s : MergeSite) : BitVec 64 :=
  BitVec.ofNat 64 (512+3*4096+(addr s).2*2^16+(addr s).1*2^28)
def siteQuery (s : MergeSite) (fixed varying : N128) : Q :=
  mergeQ (addr s).1 (addr s).2 fixed varying

theorem different_headers (a b : MergeSite) (e : siteHeader a=siteHeader b) : a=b := by
  cases a <;> cases b <;> first | rfl | exact False.elim ((by decide : ¬ _) e)

/-- Each cold changing-address row has at most one old varying child per prior
attempt: a repeated concrete query must use the same site and the identical child. -/
theorem row_hit {a b : MergeSite} {f f' v v' : N128} (e : siteQuery a f v=siteQuery b f' v') :
    a=b ∧ f=f' ∧ v=v' := by
  obtain ⟨hdr,_,fl,fh,vl,vh,_⟩:=block_injective _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e
  exact ⟨different_headers a b hdr,two_words fl fh,two_words vl vh⟩

theorem pad_not_row (seed : N128) (side : Bool) (j : Nat) (a : MergeSite) (f v : N128) :
    padQ seed side j≠siteQuery a f v := by
  intro eq
  have e : (5#64)=siteHeader a := (block_injective _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq).1
  cases a <;> exact (by decide : ¬ _) e

def leftTrial (f : FixedHalves) (j : Nat) : RawRun N128 :=
  rawAsk (padQ f.seed false j) fun a=>
  rawAsk (mergeQ 5 3 f.l5 (reduceN a)) fun b=>
  rawAsk (mergeQ 6 1 f.l6 (reduceN b)) fun c=>
  rawAsk (mergeQ 7 0 f.l7 (reduceN c)) fun d=>rawDone (reduceN d)
def rightTrial (f : FixedHalves) (j : Nat) : RawRun N128 :=
  rawAsk (padQ f.seed true j) fun a=>
  rawAsk (mergeQ 6 3 f.r6 (reduceN a)) fun b=>
  rawAsk (mergeQ 7 1 f.r7 (reduceN b)) fun c=>rawDone (reduceN c)

theorem left_full (f : FixedHalves) (j : Nat) : FullReads (leftTrial f j) :=
  ⟨fun _=>rfl,fun _=>⟨fun _=>rfl,fun _=>⟨fun _=>rfl,fun _=>⟨fun _=>rfl,fun _=>True.intro⟩⟩⟩⟩
theorem right_full (f : FixedHalves) (j : Nat) : FullReads (rightTrial f j) :=
  ⟨fun _=>rfl,fun _=>⟨fun _=>rfl,fun _=>⟨fun _=>rfl,fun _=>True.intro⟩⟩⟩
theorem trial_bills (f : FixedHalves) (j : Nat) (h : Q → A256) :
    ((leftTrial f j).queries h).length=4 ∧ ((rightTrial f j).queries h).length=3 := ⟨rfl,rfl⟩

abbrev Kept := List (Lab15 × Nat)
def counterFor (xs : Kept) (y : Lab15) : Option Nat := (xs.find? (fun p=>p.1==y)).map Prod.snd
def addFresh (xs : Kept) (y : Lab15) (j : Nat) := if (counterFor xs y).isSome then xs else (y,j)::xs

def collect (f : FixedHalves) : Nat → Nat → Kept → RawRun (Option Kept)
  | 0,_,xs => rawDone (if xs.length=160 then some xs else none)
  | fuel+1,j,xs => if xs.length=160 then rawDone (some xs) else
      thenRead (leftTrial f j) (fun n=>collect f fuel (j+1) (addFresh xs (labN n) j))
def seekMatch (f : FixedHalves) (xs : Kept) : Nat → Nat → RawRun (Option (Nat × N128))
  | 0,_ => rawDone none
  | fuel+1,j => thenRead (rightTrial f j) fun n=>
      match counterFor xs (labN n) with
      | some kept => rawDone (some (kept,n))
      | none => seekMatch f xs fuel (j+1)

theorem collect_full (f : FixedHalves) (fuel j : Nat) (xs : Kept) : FullReads (collect f fuel j xs) := by
  induction fuel generalizing j xs with
  | zero => trivial
  | succ k ih =>
    unfold collect;split
    · trivial
    · exact bind_full _ _ (left_full _ _) (fun _=>ih _ _)
theorem seek_full (f : FixedHalves) (xs : Kept) (fuel j : Nat) : FullReads (seekMatch f xs fuel j) := by
  induction fuel generalizing j with
  | zero => trivial
  | succ k ih =>
    unfold seekMatch;apply bind_full _ _ (right_full _ _)
    intro n;split
    · trivial
    · exact ih _

/-- The searched portion of the cold keygen, after the fixed builder. The winning
left path is deliberately queried a second time and the final root costs one call. -/
def stopKey (f : FixedHalves) : RawRun (Option A256) :=
  thenRead (collect f 1024 0 []) fun xs=>match xs with
  | none => rawDone none
  | some xs => thenRead (seekMatch f xs 32768 0) fun win=>match win with
    | none => rawDone none
    | some (j,right) => thenRead (leftTrial f j) fun left=>
      if labN left=labN right then rawAsk (mergeQ 8 0 left right) (fun a=>rawDone (some a)) else rawDone none

theorem stopKey_full (f : FixedHalves) : FullReads (stopKey f) := by
  apply bind_full _ _ (collect_full _ _ _ _)
  intro xs;cases xs with
  | none => trivial
  | some xs =>
    apply bind_full _ _ (seek_full _ _ _ _)
    intro win;cases win with
    | none => trivial
    | some pair =>
      apply bind_full _ _ (left_full _ _)
      intro left;split
      · exact ⟨fun _=>rfl,fun _=>True.intro⟩
      · trivial

theorem stopped_key_compatibility (f : FixedHalves) (h g : Q → A256) :
    (stopKey f).views g=(stopKey f).views h ↔ ∀ q, q∈(stopKey f).queries h → g q=h q :=
  full_history _ (stopKey_full _) _ _
theorem stopped_key_replay (f : FixedHalves) (h g : Q → A256)
    (consistent : ∀ q, q∈(stopKey f).queries h → g q=h q) :
    (stopKey f).result g=(stopKey f).result h ∧ (stopKey f).queries g=(stopKey f).queries h :=
  same_outcome_and_bill _ _ _ ((stopped_key_compatibility f h g).mpr consistent)

/-- Two different synthetic RAW VALUES with the very same full reduced node.
This is not a pair of found hash inputs or a cryptographic collision. -/
theorem reduced_value_noninjective :
    (0#256) ≠ (1#256 <<< 200) ∧ reduceN 0#256=reduceN (1#256 <<< 200) := by decide +kernel

end ShrincsGolfCandidate.Enum15.Full.Match15
