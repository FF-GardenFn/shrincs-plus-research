import ShrincsGolfCandidate.CounterRank.Rank
import ShrincsGolfCandidate.Wct5.Scheme

namespace ShrincsGolfCandidate.CounterRank
open ShrincsGolf ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Codebook ShrincsGolfCandidate.Wct5.Scheme

local instance : NeZero D_LAYERS := ⟨by decide⟩
set_option maxRecDepth 4096
attribute [local irreducible] encodeSig

def htRadix : Nat → Nat
  | 0 => 8
  | 1 => 8
  | 2 => 7
  | 3 => 7
  | _ => 7
def ftsCap : Nat := 47*1048576
def htCap (l : Nat) := htRadix l*1048576

theorem cap_ranges (l : Nat) : ftsCap≤M_FTS ∧ htCap l≤M_WOTS ∧ htCap l≤2^24 := by
  rcases l with (_ | _ | _ | _ | l) <;> simp only [ftsCap,htCap,htRadix,M_WOTS,M_FTS] <;> decide

theorem full_view (y : Full) : fullFields.to y =
    (y.extractLsb' 27600 24,y.extractLsb' 27576 24,y.extractLsb' 27552 24,
     y.extractLsb' 27528 24,y.extractLsb' 27504 24,y.extractLsb' 27476 28,y.extractLsb' 0 27476) := by
  simp (disch := decide) only [fullFields,cons,same,id_eq,BitVec.extractLsb'_extractLsb'_of_le]

theorem high_lt {w : Nat} (v : BitVec w) (width r : Nat) (h : v.toNat<r*1048576) :
    (v.extractLsb' 20 width).toNat<r := by
  simp only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
  apply Nat.div_lt_of_lt_mul
  simpa only [show 2^20=1048576 from rfl,Nat.mul_comm 1048576 r] using h

theorem original_counter_slices (p : ParsedSig) :
    (encodeSig p).extractLsb' 27476 28=p.ctrFts ∧
    ∀ l : Fin D_LAYERS,(encodeSig p).extractLsb' (8*(OFF_CTR_HT+3*l.val)) 24=p.ctrsHt l := by
  have hd := decodeSig_encodeSig p
  constructor
  · exact Option.some.inj (congrArg (Option.map ParsedSig.ctrFts) hd)
  · intro l
    exact Option.some.inj (congrArg (Option.map (fun q : ParsedSig => q.ctrsHt l)) hd)

theorem raw_fits (y : Full) (p : ParsedSig)
    (f : y.extractLsb' 27476 28=p.ctrFts)
    (t : ∀ l : Fin D_LAYERS,y.extractLsb' (8*(OFF_CTR_HT+3*l.val)) 24=p.ctrsHt l) (hf : p.ctrFts.toNat<ftsCap)
    (hh : ∀ l : Fin D_LAYERS,(p.ctrsHt l).toNat<htCap l.val) :
    (pack y).isSome=true := by
  have fits : Fits ⟨(p.ctrFts.extractLsb' 20 8).toNat,
      ((p.ctrsHt 0).extractLsb' 20 4).toNat,((p.ctrsHt 1).extractLsb' 20 4).toNat,
      ((p.ctrsHt 2).extractLsb' 20 4).toNat,((p.ctrsHt 3).extractLsb' 20 4).toNat,
      ((p.ctrsHt 4).extractLsb' 20 4).toNat⟩ :=
    ⟨high_lt _ 8 47 hf,high_lt _ 4 8 (hh 0),high_lt _ 4 8 (hh 1),high_lt _ 4 7 (hh 2),
      high_lt _ 4 7 (hh 3),high_lt _ 4 7 (hh 4)⟩
  unfold pack
  rw [full_view]
  have h0 : y.extractLsb' 27504 24=p.ctrsHt 0 := t 0
  have h1 : y.extractLsb' 27528 24=p.ctrsHt 1 := t 1
  have h2 : y.extractLsb' 27552 24=p.ctrsHt 2 := t 2
  have h3 : y.extractLsb' 27576 24=p.ctrsHt 3 := t 3
  have h4 : y.extractLsb' 27600 24=p.ctrsHt 4 := t 4
  simp only [f,h0,h1,h2,h3,h4,split28,split24,cons,same,id_eq,if_pos fits,Option.isSome_some]

theorem encoded_fits (p : ParsedSig) (hf : p.ctrFts.toNat<ftsCap)
    (hh : ∀ l : Fin D_LAYERS,(p.ctrsHt l).toNat<htCap l.val) :
    (pack (encodeSig p)).isSome=true :=
  raw_fits (encodeSig p) p (original_counter_slices p).1 (original_counter_slices p).2 hf hh

end ShrincsGolfCandidate.CounterRank
