import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
import ShrincsGolfCandidate.Tail7.Scheme

/-!
# Tail7 machine: the submission object and the statements the machine packages prove (the lead's interface file)

Nobody but the lead edits this file. It fixes

* `submission7`: 2,886-byte signatures (`sizes7`), the parent's layout, the K1 key generator
  (`Images.keygenImage7`) and the patched `Images.signImage`, `Images.verifyImage`;
* the per-program statements the three machine packages prove against `idealProgram7`
  (`OutputAt`, `CompAt`, `CallsAt`, `TermAt`), and their conjunctions over the three programs
  (`OutputRefines7`, `CompRefines7`, `CallsDom7`), which the final package feeds to the `Certificate`;
* `VERIFY7_CYCLES`: the verifier's claimed cycle bound `C` (200 cycles per signature byte).

Package M-keygen proves the four `…At .keygen` statements, M-sign the four `…At .sign`, M-verify the four
`…At .verify` plus `submission7.VerificationCycles VERIFY7_CYCLES` and
`submission7.VerificationCompressionLimit`.
-/

namespace ShrincsGolfCandidate.Tail7.Machine

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Tail7

/-- The Tail7 submission. -/
def submission7 : Submission where
  sizes := sizes7
  layout := bgs4Layout
  image
    | .keygen => keygenImage7
    | .sign   => signImage
    | .verify => verifyImage

theorem signature_bytes7 : submission7.sizes.signature = 2886 := rfl

theorem layout_offsets7 : submission7.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem image_keygen7 : submission7.image .keygen = keygenImage7 := rfl
theorem image_sign7 : submission7.image .sign = signImage := rfl
theorem image_verify7 : submission7.image .verify = verifyImage := rfl

set_option maxRecDepth 8000 in
theorem submission7_algorithm_bytes :
    (submission7.image .keygen).byteSize +
    (submission7.image .sign).byteSize +
    (submission7.image .verify).byteSize = 22560 := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem submission7_admission : submission7.Admission := by
  decide +kernel

/-- The verifier's claimed cycle bound: 200 cycles per signature byte. -/
def VERIFY7_CYCLES : Nat := 577200

theorem verify7_cycleLimit :
    VERIFY7_CYCLES ≤ submission7.sizes.signature * VERIFICATION_CYCLES_PER_BYTE := by decide

/-! ### The statements, one program at a time -/

/-- The image of program `p` returns the output of `idealProgram7 p` on every oracle and input. -/
def OutputAt (p : Program) : Prop :=
  ∀ (h : Hash) (input : Input submission7.sizes p),
    (evalWithAnswerFn h (submission7.run p input)).output =
      evalWithAnswerFn h (idealProgram7 p input)

/-- The image of program `p` spends exactly the compression blocks of `idealProgram7 p`. -/
def CompAt (p : Program) : Prop :=
  ∀ (h : Hash) (input : Input submission7.sizes p),
    (evalWithAnswerFn h (submission7.run p input)).compressions =
      compBlocks h (idealProgram7 p input)

/-- The image of program `p` makes at least the hash calls of `idealProgram7 p`. -/
def CallsAt (p : Program) : Prop :=
  ∀ (h : Hash) (input : Input submission7.sizes p),
    ShrincsGolfCandidate.Bgs4.Security.FiniteTable.calls h (idealProgram7 p input) ≤
      ShrincsGolfCandidate.Bgs4.Security.FiniteTable.calls h (submission7.run p input)

/-- The image of program `p` halts inside the cycle limit on every oracle and input. -/
def TermAt (p : Program) : Prop :=
  ∀ (h : Hash) (input : Input submission7.sizes p),
    (evalWithAnswerFn h (submission7.run p input)).cycles < CYCLE_LIMIT

/-! ### The three programs together -/

def OutputRefines7 : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input submission7.sizes p),
    (evalWithAnswerFn h (submission7.run p input)).output =
      evalWithAnswerFn h (idealProgram7 p input)

def CompRefines7 : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input submission7.sizes p),
    (evalWithAnswerFn h (submission7.run p input)).compressions =
      compBlocks h (idealProgram7 p input)

def CallsDom7 : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input submission7.sizes p),
    ShrincsGolfCandidate.Bgs4.Security.FiniteTable.calls h (idealProgram7 p input) ≤
      ShrincsGolfCandidate.Bgs4.Security.FiniteTable.calls h (submission7.run p input)

theorem outputRefines7_of (hk : OutputAt .keygen) (hs : OutputAt .sign) (hv : OutputAt .verify) :
    OutputRefines7 := by
  intro h p input
  cases p with
  | keygen => exact hk h input
  | sign => exact hs h input
  | verify => exact hv h input

theorem compRefines7_of (hk : CompAt .keygen) (hs : CompAt .sign) (hv : CompAt .verify) :
    CompRefines7 := by
  intro h p input
  cases p with
  | keygen => exact hk h input
  | sign => exact hs h input
  | verify => exact hv h input

theorem callsDom7_of (hk : CallsAt .keygen) (hs : CallsAt .sign) (hv : CallsAt .verify) :
    CallsDom7 := by
  intro h p input
  cases p with
  | keygen => exact hk h input
  | sign => exact hs h input
  | verify => exact hv h input

theorem termination7_of (hk : TermAt .keygen) (hs : TermAt .sign) (hv : TermAt .verify) :
    submission7.Termination := by
  intro h p input
  cases p with
  | keygen => exact hk h input
  | sign => exact hs h input
  | verify => exact hv h input

end ShrincsGolfCandidate.Tail7.Machine
