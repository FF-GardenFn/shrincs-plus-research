import ShrincsGolfCandidate.F5_2871.SecCarrySites

/-!
# F5_2871 Pre-Grind Merkle Site Disjointness (`preMerkle_no_chain`)
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf Requests Spec SecCodec BgsCode Digits Extraction
open SecBlindGame (Address Frame address chainAt xmssAt)

set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem tableCarryTarget_of_position (g : BlindCore.Table Address) (d e : HMsgDecoded) (l : Fin 4)
    (leaf : htLeafIdx d.pos.val l = htLeafIdx e.pos.val l)
    (tree : htTreeAddr d.pos.val l = htTreeAddr e.pos.val l) :
    tableCarryTarget g d l = tableCarryTarget g e l := by
  simp only [tableCarryTarget, tableAuth, xmssAuthSite, leaf, tree]

theorem preMerkle_shape (d : HMsgDecoded) (l : Fin 4) {a : Address} (seen : a ∈ preMerkleSites d l) :
    ∃ k p, a = xmssAt l.val k p (htTreeAddr d.pos.val l) := by
  change a ∈ layerOpens d l (0 : BitVec 256) at seen
  simp only [layerOpens, List.mem_append] at seen
  rcases seen with (list | auth) | path
  · obtain ⟨c, _, hx⟩ := List.mem_flatMap.mp list
    rw [receiptDigit_zero, Nat.sub_self] at hx
    simp at hx
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp auth
    exact ⟨k.val, _, rfl⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp path
    exact ⟨k, _, rfl⟩

open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem preMerkle_no_chain (d : HMsgDecoded) (l other : Fin 4) (leaf chain step : Nat) (tree : BitVec 64) :
    chainAt other.val leaf chain step tree ∉ preMerkleSites d l := by
  intro seen
  obtain ⟨k, p, eq⟩ := preMerkle_shape d l seen
  simp only [chainAt, xmssAt] at eq
  split at eq <;> split at eq <;>
    have head := congrArg BitVec.toNat (address_injective eq).1 <;>
    simp only [w0PrfWots, w0WotsStep, w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] at head <;>
    omega

end ShrincsGolfCandidate.F5_2871.SecFinish
