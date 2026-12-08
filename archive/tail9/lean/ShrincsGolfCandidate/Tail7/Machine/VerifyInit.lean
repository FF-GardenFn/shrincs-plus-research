import ShrincsGolfCandidate.Tail7.Machine.Submission
import ShrincsGolfCandidate.Tail7.SchemeLemmas

/-!
# Tail7 machine: the verifier's initial state for a 2,886-byte signature (package M-verify; ported to #403)

The contract loads the signature at `80` with `MachineState.writeBytesAsWords`, which writes 8-byte chunks and
pads a short last chunk with zero bytes (`bytesToWordLE`). `2,886 = 8 · 360 + 6`, so the last chunk has `6` bytes
and its seventh and eighth bytes are `0`: loading `sig` writes exactly the memory that loading `padByte sig` (the
signature followed by one zero byte, `Tail7.padByte`, `2,887 = 8 · 360 + 7` bytes) writes. Hence

    initialState submission7 .verify (msg, pk, sig) = initialState submission .verify (msg, pk, padByte sig)

(`initialState_verify7_eq`): the two submissions share the verifier image (`Images.verifyImage`, the patched one)
and the layout, and `Images.submission` keeps the parent's 2,887-byte sizes. Every initial-state lemma of
`VerifyProof` (stated on `initialState submission .verify` at 2,887 bytes) then applies to `padByte sig`.
-/

namespace ShrincsGolfCandidate.Tail7.Machine.VerifyInit

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Tail7
open ShrincsGolfCandidate.Tail7.Machine (submission7)

theorem getD_append_zero (l : List (BitVec 8)) (i : Nat) :
    ((l ++ [0])[i]?).getD 0 = (l[i]?).getD 0 := by
  by_cases hi : i < l.length
  · rw [List.getElem?_append_left hi]
  · rw [List.getElem?_eq_none (by omega : l.length ≤ i), List.getElem?_append_right (by omega)]
    by_cases h : i - l.length = 0
    · rw [h]; rfl
    · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)]

/-- A trailing zero byte does not change a little-endian word (`bytesToWordLE` pads with zeros). -/
theorem bytesToWordLE_append_zero (l : List (BitVec 8)) :
    bytesToWordLE (l ++ [0]) = bytesToWordLE l := by
  unfold bytesToWordLE
  simp only [getD_append_zero]

private theorem writeBytesAsWords_cons (s : MachineState) (base : Word) (b : BitVec 8) (bs : List (BitVec 8)) :
    s.writeBytesAsWords base (b :: bs) =
      (s.setMem base (bytesToWordLE ((b :: bs).take 8))).writeBytesAsWords (base + 8) ((b :: bs).drop 8) := by
  rw [MachineState.writeBytesAsWords]

/-- Appending one zero byte to a byte stream whose length is not a multiple of `8` writes the same memory: the
    byte lands in the last, partial chunk, where `bytesToWordLE` already reads a zero. -/
theorem writeBytesAsWords_append_zero :
    ∀ (n : Nat) (s : MachineState) (base : Word) (bs : List (BitVec 8)), bs.length = n → n % 8 ≠ 0 →
      s.writeBytesAsWords base (bs ++ [0]) = s.writeBytesAsWords base bs := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s base bs hlen hmod
    cases bs with
    | nil =>
      simp only [List.length_nil] at hlen
      omega
    | cons b bs' =>
      simp only [List.length_cons] at hlen
      rw [List.cons_append, writeBytesAsWords_cons, writeBytesAsWords_cons]
      by_cases hn : n < 8
      · have h1 : (b :: (bs' ++ [0])).take 8 = (b :: bs') ++ [0] :=
          List.take_of_length_le (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
        have h2 : (b :: (bs' ++ [0])).drop 8 = [] :=
          List.drop_eq_nil_of_le (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
        have h3 : (b :: bs').take 8 = b :: bs' :=
          List.take_of_length_le (by simp only [List.length_cons]; omega)
        have h4 : (b :: bs').drop 8 = [] :=
          List.drop_eq_nil_of_le (by simp only [List.length_cons]; omega)
        rw [h1, h2, h3, h4, bytesToWordLE_append_zero]
      · have h1 : (b :: (bs' ++ [0])).take 8 = (b :: bs').take 8 := by
          rw [← List.cons_append, List.take_append_of_le_length (by simp only [List.length_cons]; omega)]
        have h2 : (b :: (bs' ++ [0])).drop 8 = (b :: bs').drop 8 ++ [0] := by
          rw [← List.cons_append, List.drop_append_of_le_length (by simp only [List.length_cons]; omega)]
        rw [h1, h2]
        exact ih (n - 8) (by omega) _ _ _ (by simp only [List.length_drop, List.length_cons]; omega) (by omega)

theorem length_bytes_sig7 (sig : Bytes S7_BYTES) : (ShrincsGolf.bytes sig).length = 2886 := by
  simp only [ShrincsGolf.bytes, List.length_map, List.length_range]; rfl

/-- **The verifier's initial state** for a 2,886-byte signature is the parent submission's (same image and layout,
    2,887-byte sizes) on the signature followed by one zero byte. -/
theorem initialState_verify7_eq (msg : Message) (pk : PublicKey) (sig : Bytes S7_BYTES) :
    initialState submission7 .verify (msg, pk, sig) = initialState submission .verify (msg, pk, padByte sig) := by
  have e7 : initialState submission7 .verify (msg, pk, sig) =
      ((((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase verifyImage))
          verifyImage.data).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_MSG) (ShrincsGolf.bytes msg)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_PK) (ShrincsGolf.bytes pk)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_SIG) (ShrincsGolf.bytes sig)).setReg .x2
        (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) := rfl
  have e8 : initialState submission .verify (msg, pk, padByte sig) =
      ((((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase verifyImage))
          verifyImage.data).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_MSG) (ShrincsGolf.bytes msg)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_PK) (ShrincsGolf.bytes pk)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_SIG) (ShrincsGolf.bytes (padByte sig))).setReg .x2
        (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) := rfl
  rw [e7, e8, bytes_padByte,
    writeBytesAsWords_append_zero 2886 _ _ _ (length_bytes_sig7 sig) (by decide)]

end ShrincsGolfCandidate.Tail7.Machine.VerifyInit
