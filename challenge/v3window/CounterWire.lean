import ShrincsGolfCandidate.V3Window.Lanes

namespace ShrincsGolfCandidate.V3Window.Wire
open Colex
set_option maxRecDepth 8192

structure CounterCode where
  low : Quad
  z : Nat
  deriving DecidableEq

def zero : Quad := ⟨0,0,0,0⟩
def highs (q : Quad) : Quad := ⟨(fields 46 8 q.a).high,(fields 56 4 q.b).high,(fields 65 4 q.c).high,(fields 33 4 q.d).high⟩
def mids (q : Quad) : Quad := ⟨(fields 46 8 q.a).mid,(fields 56 4 q.b).mid,(fields 65 4 q.c).mid,(fields 33 4 q.d).mid⟩
def lows (q : Quad) : Quad := ⟨(fields 46 8 q.a).low,(fields 56 4 q.b).low,(fields 65 4 q.c).low,(fields 33 4 q.d).low⟩
def offsets (q : Quad) : Quad := ⟨(fields 46 8 q.a).offset,(fields 56 4 q.b).offset,(fields 65 4 q.c).offset,(fields 33 4 q.d).offset⟩
def Low (q : Quad) : Prop := q.a<1024 ∧ q.b<2048 ∧ q.c<2048 ∧ q.d<2048
def Off (q : Quad) : Prop := q.a<8 ∧ q.b<4 ∧ q.c<4 ∧ q.d<4
def InRange (q : Quad) : Prop := q.a<2^23 ∧ q.b<2^23 ∧ q.c<2^23 ∧ q.d<2^22
def Whole (q : Quad) : Prop := q.a+8≤2^23 ∧ q.b+4≤2^23 ∧ q.c+4≤2^23 ∧ q.d+4≤2^22

def enc (q : Quad) : CounterCode := ⟨lows q,mixed (mids q) (Colex.encode (highs q))⟩
def decoded (c : CounterCode) (e : Quad) : Quad :=
  let h := Colex.decode (top c.z)
  let m := middle c.z
  ⟨number 46 8 ⟨h.a,m.a,c.low.a,e.a⟩,number 56 4 ⟨h.b,m.b,c.low.b,e.b⟩,
   number 65 4 ⟨h.c,m.c,c.low.c,e.c⟩,number 33 4 ⟨h.d,m.d,c.low.d,e.d⟩⟩

def Usable (c : CounterCode) : Prop := c.z<limit ∧ Low c.low ∧ Whole (decoded c zero)
instance (c : CounterCode) : Decidable (Usable c) := by unfold Usable Low Whole; infer_instance

theorem field_bounds (q : Quad) : Middle (mids q) ∧ Low (lows q) ∧ Off (offsets q) := by
  obtain ⟨a,b,c⟩ := lane0.bounds q.a
  obtain ⟨d,e,f⟩ := lane1.bounds q.b
  obtain ⟨g,h,i⟩ := lane2.bounds q.c
  obtain ⟨j,k,l⟩ := lane3.bounds q.d
  exact ⟨⟨a,d,g,j⟩,⟨b,e,h,k⟩,⟨c,f,i,l⟩⟩

theorem decoded_fields (z : CounterCode) (e : Quad) (lo : Low z.low) (off : Off e) :
    highs (decoded z e)=Colex.decode (top z.z) ∧ mids (decoded z e)=middle z.z ∧
    lows (decoded z e)=z.low ∧ offsets (decoded z e)=e := by
  let h := Colex.decode (top z.z)
  let m := middle z.z
  obtain ⟨m0,m1,m2,m3⟩ := middle_bound z.z
  obtain ⟨l0,l1,l2,l3⟩ := lo
  obtain ⟨e0,e1,e2,e3⟩ := off
  have a := lane0.join h.a m.a z.low.a e.a m0 l0 e0
  have b := lane1.join h.b m.b z.low.b e.b m1 l1 e1
  have c := lane2.join h.c m.c z.low.c e.c m2 l2 e2
  have d := lane3.join h.d m.d z.low.d e.d m3 l3 e3
  dsimp only [decoded,highs,mids,lows,offsets]
  simp only [show Colex.decode (top z.z)=h from rfl,show middle z.z=m from rfl,a,b,c,d]
  simp

theorem decoded_enc {q : Quad} (hf : Colex.Fits (highs q)) :
    decoded (enc q) (offsets q)=q := by
  have mid := (field_bounds q).1
  simp only [enc,decoded,top_mixed mid,middle_mixed mid,Colex.decode_encode hf]
  change (⟨number 46 8 (fields 46 8 q.a),number 56 4 (fields 56 4 q.b),
    number 65 4 (fields 65 4 q.c),number 33 4 (fields 33 4 q.d)⟩ : Quad)=q
  rw [lane0.split,lane1.split,lane2.split,lane3.split]

theorem decoded_offset (z : CounterCode) (e : Quad) :
    (decoded z zero).a+e.a=(decoded z e).a ∧ (decoded z zero).b+e.b=(decoded z e).b ∧
    (decoded z zero).c+e.c=(decoded z e).c ∧ (decoded z zero).d+e.d=(decoded z e).d := by
  simp [decoded,number,zero]

theorem decoded_in_range {z : CounterCode} {e : Quad} (ok : Usable z) (off : Off e) : InRange (decoded z e) := by
  obtain ⟨_,_,a,b,c,d⟩ := ok
  obtain ⟨ea,eb,ec,ed⟩ := off
  obtain ⟨pa,pb,pc,pd⟩ := decoded_offset z e
  unfold InRange; omega

theorem usable_enc {q : Quad} (hr : InRange q) (hf : Colex.Fits (highs q)) : Usable (enc q) := by
  obtain ⟨m,l,_⟩ := field_bounds q
  refine ⟨mixed_range m (Colex.encode_lt hf),l,?_⟩
  have ds := decoded_offset (enc q) (offsets q)
  rw [decoded_enc hf] at ds
  obtain ⟨a,b,c,d⟩ := ds
  change _ + q.a%8=q.a at a
  change _ + q.b%4=q.b at b
  change _ + q.c%4=q.c at c
  change _ + q.d%4=q.d at d
  obtain ⟨ra,rb,rc,rd⟩ := hr
  have wa := lane0.fitsWindow q.a ra
  have wb := lane1.fitsWindow q.b rb
  have wc := lane2.fitsWindow q.c rc
  have wd := lane3.fitsTopWindow q.d rd
  unfold Whole; omega

theorem enc_decoded {z : CounterCode} {e : Quad} (ok : Usable z) (off : Off e) :
    Colex.Fits (highs (decoded z e)) ∧ enc (decoded z e)=z := by
  have cr := Colex.decode_spec (top_bound ok.1)
  obtain ⟨h,m,l,_⟩ := decoded_fields z e ok.2.1 off
  refine ⟨h ▸ cr.1,?_⟩
  simp only [enc,h,m,l,cr.2,mixed_again]

end ShrincsGolfCandidate.V3Window.Wire
