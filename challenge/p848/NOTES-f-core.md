Working notes from the build of the 2,848-byte digest and parameter definitions; kept for their technical detail.

# `DigitsCarry.lean`, `Spec.lean` on 496's tree `K` (target 2,848) (source checks only)

FROZEN (FREEZE.txt): widths 14, 15, 15, 14 (`F5d.denseP`).

- Changed against `K`'s text: `DigitsCarry.lean` = our p852 file with `htP := F5d.denseP` (one definition), `validC_hi_lt` at `35 * 2^58`, and `K`'s fibre block (`card_loNodeM_eq` … `card_wotsAcceptAns_le`, radix 35, `64 *`) verbatim; `Spec.lean` = `K`'s file with only `SIG_BYTES 2848`, `MID_BYTES 100` (800 of 824 middle bits), a comment and the docstrings changed: `REM_MID_BITS 24`, `TOP_BITS 244`, `TAIL_LIMIT`, `tail_limit_lt` (its proof too), `VERIFY_COMPS 2336`, `verifyCallsF` are `K`'s text.
- Not checked without a build: the one-term proofs using the fiber lemmas (`htP_le_16 := F5d.denseP_le_16 l`, `denseT_eq_pow := rfl` needs `denseT l = 2 ^ denseP l` by definition, `validC_hi_lt` needs `flat_lt_of_valid : flat p < 35 * 2^122`); that `K`'s fibre block still closes beside our definitions (it uses only `validC_hi_lt`, `card_wotsAcceptC_eq_layerCount` and the `wotsAcceptC` body, all as `K` states them). DigitsCarry uses no lower gate.
- Most sensitive proof steps: the five `htP_le_14` sites and `CarryFacts:65-67` listed below (dependent modules). `htP` is now `F5d.denseP l` by definition; a grep of `K` finds no proof that unfolds `htP` to a numeral by `simp`/`rw`, so nothing else is expected from that change.

- Alternative (B) 15, 15, 15, 15: `ShrincsGolfCandidate/F5_2871/Spec.lean` (`REM_MID_BITS 22`, `TOP_BITS 242`, `tail_limit_lt` re-proved with `2^908 * 2^242 ≤ 2^1152`); `DigitsCarry` is the same file for (B) and (C) (the widths live only in `F5d.DenseGate`). Not built.
- How `htP` reduces: `htP l := F5d.denseP l`, `denseP` a `match` on `⟨0,_⟩ … ⟨3,_⟩`, so `htP ⟨k, h⟩` is definitionally the literal (`rfl`, `decide`, type checking); with simp use `simp only [htP, F5d.denseP]`.

## Exported statements for the specified widths

Namespace `ShrincsGolfCandidate.F5_2871.Digits` (as `K`). `NodeM = BitVec 64 × BitVec 58 × Fin 35` (`K`'s).

```lean
def htP (l : Fin 4) : Nat := F5d.denseP l          -- ONE definition: the widths live only in F5d.DenseGate
theorem htP_eq_denseP (l : Fin 4) : htP l = F5d.denseP l                  -- rfl
theorem denseT_eq_pow (l : Fin 4) : F5d.denseT l = 2 ^ htP l
theorem htP_le_16 (l : Fin 4) : htP l ≤ 16                               -- from F5d.denseP_le_16
def payloadC (l) (lo hi : BitVec 64) : Nat := F5d.denseLabel l (lo, hi)   -- (X - 1) % T, X = F5d.flat (lo, hi)
def wotsValidC (l) (lo hi : BitVec 64) : Bool := F5d.denseValid l (lo, hi) -- 1 ≤ X ≤ T * C
def extractDigitC (l) (lo hi) (c : Fin (htL l)) : Nat :=
  if wotsValidC l lo hi then F5d.unrank l (F5d.denseRank l (lo, hi)) c else 0
def wotsAcceptC (l) (lo hi) (t : Nat) : Bool := wotsValidC l lo hi && decide (payloadC l lo hi = t)   -- K's body
def wotsValidAns / wotsAcceptAns : K's bodies (through merkleWords = packNodeM (loNodeM x))
def carryTarget (l) (n : NodeM) : Nat := n.1.toNat % 2 ^ htP l           -- K's text
def carryClear / carrySplice : K's text (only n.1 changes; n.2.1, n.2.2 passed through)
theorem wotsAcceptC_iff, wotsValidC_iff (… ↔ 1 ≤ F5d.flat (lo, hi) ∧ F5d.flat (lo, hi) ≤ F5d.denseT l * layerCount l)
theorem wotsAcceptC_eq_denseAccept : wotsAcceptC l lo hi t = F5d.denseAccept l (lo, hi) t   -- rfl
theorem payloadC_lt (l lo hi) : payloadC l lo hi < 2 ^ htP l               -- unconditional
theorem validC_payload_lt (l lo hi) (valid) : payloadC l lo hi < 2 ^ htP l
theorem validC_rank_lt (l lo hi) (valid) : F5d.denseRank l (lo, hi) < layerCount l
theorem validC_hi_lt (l lo hi) (valid) : hi.toNat < 35 * 2 ^ 58           -- K's statement
theorem extractDigitC_of_valid / _of_invalid, extractDigitC_lt, extractDigitC_le_max, extractDigitC_sum  -- as K/p852
theorem acceptC_inj (l t) {p q} (hp) (hq)
    (hd : ∀ c : Fin (htL l), extractDigitC l p.1 p.2 c = extractDigitC l q.1 q.2 c) : p = q   -- as p852
theorem carryTarget_lt, carryTarget_carryClear, carrySplice_carryClear, carryClear_carrySplice,
        carryTarget_carrySplice                                           -- K's statements
theorem card_wotsAcceptC_eq_layerCount (l t) (ht : t < 2 ^ htP l) : … = layerCount l
theorem card_loNodeM_eq, unpackNodeM (h : p.2.toNat < 35 * 2 ^ 58), packNodeM_unpackNodeM  -- K's text
theorem card_wotsAcceptAns_ge (l t) (ht) : layerCount l * (64 * QUINT_PAIR_NZ) ≤ …       -- K's statement
theorem card_wotsAcceptAns_le (l t) (ht) : … ≤ layerCount l * (64 * QUINT_PAIR_0)         -- K's statement
```

Retired (users in `K`): `htP_le_14` (`Wire.lean:291,397`, `Machine/GcL3Proof.lean:305`,
`Machine/HtTreeSignProof.lean:426`, `Machine/WotsEvalProof.lean:521`: rename to `htP_le_16`); `acceptC_inj`'s old
form (`CarryFacts.lean:65-67`: `exact acceptC_inj l t hp hq heq`); `htR`, `htQ1`, `htLHiC`, `htLimHiC`, `htL_eq`,
`carryDigit`, `carryPrefix` (`Machine/Base.lean:2215-2219`, `Machine/WotsEvalProof.lean`). `GateCarry` uses none.

Fiber dependencies (`F5d`): `denseP`, `denseT`, `denseT_pos`, `denseP_le_16`, `flat`, `denseValid`, `denseLabel`,
`denseRank`, `denseAccept`, `denseValid_iff`, `denseLabel_lt`, `denseRank_lt`, `flat_div`, `denseValid_zero`,
`dense_eq_of_label_rank`, `card_denseAccept_eq_layerCount` (p852 shapes), and
`flat_lt_of_valid (l) (p) (h : denseValid l p = true) : flat p < 35 * 2 ^ 122` (new bound). Rank dependencies: `unrank`,
`rankOf`, `unrank_lt`, `unrank_sum`, `rankOf_unrank` (p852 shapes).

## Spec (2,848)

`K`'s file with `SIG_BYTES 2848`, `MID_BYTES 100`; middle bits `882 - ΣP` = 824 with the frozen widths, so
`REM_MID_BITS 24`, `TOP_BITS 244`, `TAIL_LIMIT`, `tail_limit_lt` are `K`'s unchanged. `VERIFY_COMPS 2336` and
`verifyCallsF` are `K`'s unchanged (the cap at 2,848 is also 2,336).
