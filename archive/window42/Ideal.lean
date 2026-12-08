import ShrincsGolfCandidate.Window42.Wire
import ShrincsGolfCandidate.Wct5.Scheme

namespace ShrincsGolfCandidate.Window42
open ShrincsGolf OracleComp ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Codebook ShrincsGolfCandidate.Wct5.Wire

def sizes : Sizes := ⟨3450⟩
def firstResidue (k : Nat) : BitVec 3 := BitVec.ofNat 3 k

/-- Public recovery carries the preceding root; the winning digest is never issued twice. -/
def recoverHt (nodes : Fin TOTAL_NODES → Node) (start : Fin D_LAYERS → BitVec 24) :
    Nat → Nat → Node → List (BitVec 3) → OracleComp HashSpec (Option (Node × List (BitVec 3)))
  | 0,_,root,rev => pure (some (root,rev.reverse))
  | rem+1,pos,root,rev => do
    let l := D_LAYERS-(rem+1)
    let height := htHeight l
    let leaf := pos % 2^height
    let tree := pos / 2^height
    let fromCtr := (start ⟨l,by dsimp only [l]; unfold D_LAYERS; omega⟩).toNat
    let hit ← searchLoop (fun c => wireHWots l tree leaf c root) decodeWots 8 fromCtr
    match hit with
    | none => pure none
    | some (ctr,ds) => do
      let vf : Nat → Nat := fun i => if hi : i<HT_L then (ds ⟨i,hi⟩).val else 0
      let base := htSigBase l
      let next ← verifyTreeM false l tree leaf height vf (sliceNodes nodes base HT_L)
        (sliceNodes nodes (base+HT_L) height)
      recoverHt nodes start rem tree next (firstResidue ctr::rev)

/-- Recover all six residues while performing one public verification. -/
def recoverEvidence (msg : Message) (pk : PublicKey) (x : Small) :
    OracleComp HashSpec (Option Residues) := do
  let some base := restore x (0,0,0,0,0,0) | return none
  let some p := decodeSig base | return none
  let some (ctr,(position,coords)) ← searchLoop (fun c => wireHMsg c p.r msg) decodeHMsg 8 p.ctrFts.toNat
    | return none
  let pos := position.toNat
  let roots ← verifyWctLoop pos coords p.nodes WCT_K []
  let ans ← hQuery (wireForestRoot pos roots)
  let found ← recoverHt p.nodes p.ctrsHt D_LAYERS pos (ansNode ans) []
  match found with
  | some (top,[a,b,c,d,e]) =>
    if nodeLo top=pk then pure (some (firstResidue ctr,a,b,c,d,e)) else pure none
  | _ => pure none

def afterPublic {α β : Type} (q : OracleComp HashSpec α) (f : α → β) : OracleComp HashSpec β := do
  let v ← q
  pure (f v)

/-- Return the exact V495 wire on success, without issuing any further queries. -/
def publicLift (msg : Message) (pk : PublicKey) (x : Small) : OracleComp HashSpec (Option (Bytes 3453)) :=
  afterPublic (recoverEvidence msg pk x) (fun e => e.bind (restore x))

def windowProgram : (p : Program) → Input sizes p → OracleComp HashSpec (Option (Output sizes p))
  | .keygen,sk => keygenIdeal sk
  | .sign,input => afterPublic (signIdeal input) (fun y => y.bind pack)
  | .verify,(m,k,x) => afterPublic (publicLift m k x) (fun y => y.map (fun _ => ()))
end ShrincsGolfCandidate.Window42
