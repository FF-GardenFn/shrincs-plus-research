prelude
import FieldBits
namespace PackedWire
open FixedSumFields
structure Meta where
  nonce : Bits 134
  powHigh : Bits 21
  bottomHigh : Bits 17
  one : Bits 23
  two : Bits 23
  three : Bits 23
  four : Bits 23
def pack (x : Meta) : Bits 264 :=
  join x.nonce (join x.powHigh (join x.bottomHigh (join x.one (join x.two (join x.three (x.four))))))
def read (b : Bits 264) : Meta :=
  let f0 := split 134 (m:=130) b
  let f1 := split 21 (m:=109) f0.2
  let f2 := split 17 (m:=92) f1.2
  let f3 := split 23 (m:=69) f2.2
  let f4 := split 23 (m:=46) f3.2
  let f5 := split 23 (m:=23) f4.2
  ⟨f0.1,f1.1,f2.1,f3.1,f4.1,f5.1,f5.2⟩

theorem read_pack (x : Meta) : read (pack x)=x := by
  cases x with
  | mk a b c d e f g => simp only [read,pack,split_join]
theorem pack_read (b : Bits 264) : pack (read b)=b := by
  simp only [pack,read]
  rw [join_split 23 23,join_split 23 46,join_split 23 69,join_split 17 92,join_split 21 109,join_split 134 130]

/-- Original order is RC, FORS, then counter/chains/path at each layer.
    The six node spans below are retained byte-for-byte, in that order. -/
structure Nodes where
  fors : Bits (1920*8)
  layer0 : Bits (464*8)
  layer1 : Bits (464*8)
  layer2 : Bits (464*8)
  layer3 : Bits (448*8)
  layer4 : Bits (448*8)
structure Old where
  rc : Bits 160
  w0 : Bits 24
  w1 : Bits 24
  w2 : Bits 24
  w3 : Bits 24
  w4 : Bits 24
  nodes : Nodes
structure New where
  header : Bits 264
  nodes : Nodes

def high (w : Bits 24) : Bits 23 := (split 23 (m:=1) w).1
def full (w : Bits 23) : Bits 24 := join w (.bit false .nil)

def fields (y : Old) : Meta :=
  let rc := split 26 (m:=134) y.rc
  ⟨rc.2,(split 5 (m:=21) rc.1).2,(split 6 (m:=17) (high y.w0)).2,
    high y.w1, high y.w2, high y.w3, high y.w4⟩
def encode (y : Old) : New := ⟨pack (fields y),y.nodes⟩
def fill (x : New) (p : Bits 5) (w : Bits 6) : Old :=
  let m := read x.header
  ⟨join (join p m.powHigh) m.nonce,full (join w m.bottomHigh),
    full m.one,full m.two,full m.three,full m.four,x.nodes⟩

/-- For arbitrary accepted packed bytes: recovered lows cannot affect any transmitted bit. -/
theorem encode_fill (x : New) (p : Bits 5) (w : Bits 6) : encode (fill x p w)=x := by
  cases x with
  | mk h n =>
    simp only [encode,fill,fields,high,full,split_join]
    exact congrArg (fun hh => New.mk hh n) (pack_read h)

def pLow (y : Old) : Bits 5 := (split 5 (m:=21) (split 26 (m:=134) y.rc).1).1
def wLow (y : Old) : Bits 6 := (split 6 (m:=17) (high y.w0)).1
def small (w : Bits 24) : Prop := (split 23 (m:=1) w).2=.bit false .nil
theorem full_high (w : Bits 24) (h : small w) : full (high w)=w := by
  unfold small at h
  change join (split 23 (m:=1) w).1 (.bit false .nil)=w
  rw [←h,join_split]
theorem fill_encode (y : Old) (a : small y.w0) (b : small y.w1) (c : small y.w2)
    (d : small y.w3) (e : small y.w4) : fill (encode y) (pLow y) (wLow y)=y := by
  cases y with
  | mk rc w0 w1 w2 w3 w4 n =>
    simp only [encode,fill,fields,pLow,wLow,read_pack,join_split]
    rw [full_high _ a,full_high _ b,full_high _ c,full_high _ d,full_high _ e]
end PackedWire
#print axioms PackedWire.read_pack
#print axioms PackedWire.pack_read
#print axioms PackedWire.encode_fill
#print axioms PackedWire.fill_encode
