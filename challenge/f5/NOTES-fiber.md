Working notes from the build of the F5 dense width gate and fiber counts; kept for their technical detail.

# F5d width gate and fiber counts

Design: `SPEC.md` §2 and §3; the study
`../radical/d4-f5dense.md` §1, "Exact raw mass" and "Which bound pays for what". Base: the organizer's master
`de9b7034946b`, read only at `submission/ShrincsGolfCandidate/F5_2871` (`F` below).

## State

Both files are done and built together on the build host:
`BUILD_EXIT=0 LOG=f-fiber-20261206T041620.log` (3,388 jobs; no error or warning from either file).
Every `#print axioms` line reports a subset of `propext, Classical.choice, Quot.sound`.

| Item | File | State |
|---|---|---|
| A. width gate | `lean/ShrincsGolfCandidate/F5d/DenseGate.lean` | done, standalone build (`f-fiber-20261206T041232.log`, exit 0) |
| B.1 rank, label, `flat_eq`, zero invalid | `F5d/DenseFiber.lean` | done |
| B.2 injectivity | `F5d/DenseFiber.lean` | done |
| B.3 word-level fiber (Equiv and card) | `F5d/DenseFiber.lean` | done |
| B.4 raw count: bounds and exact equality | `F5d/DenseFiber.lean` | done |

Build command (from `f5/`): `tools/vmbuild.sh f-fiber ShrincsGolfCandidate.F5d.DenseGate ShrincsGolfCandidate.F5d.DenseFiber`.

## Interface (namespace `ShrincsGolfCandidate.F5d`)

`DenseGate.lean` imports only `F5_2871.Digits`. `DenseFiber.lean` imports `DenseGate` and `F5_2871.Requests`; it
does not import `DigitsCarry` (the patched `DigitsCarry` is meant to import it).

Definitions:

```lean
def denseP : Fin 4 → Nat                               -- 15, 16, 15, 14
def denseT (l : Fin 4) : Nat := 2 ^ denseP l
def flat (p : Node) : Nat := p.1.toNat + 2 ^ 64 * p.2.toNat
def unflat (x : Nat) : Node := (BitVec.ofNat 64 x, BitVec.ofNat 64 (x / 2 ^ 64))
def denseValid (l : Fin 4) (p : Node) : Bool := decide (1 ≤ flat p ∧ flat p ≤ denseT l * layerCount l)
def denseLabel (l : Fin 4) (p : Node) : Nat := (flat p - 1) % denseT l
def denseRank (l : Fin 4) (p : Node) : Nat := (flat p - 1) / denseT l
def denseAccept (l : Fin 4) (p : Node) (t : Nat) : Bool := denseValid l p && decide (denseLabel l p = t)
def denseWord (l : Fin 4) (t r : Nat) : Node := unflat (1 + t + denseT l * r)
def denseFiberEquiv (l) (t) (ht : t < denseT l) : {p : Node // denseAccept l p t = true} ≃ Fin (layerCount l)
```

Gate (`DenseGate.lean`):

```lean
theorem dense_gate (l : Fin 4) :
    2 ^ 125 < denseT l * layerCount l ∧ denseT l * layerCount l < 5 * 2 ^ 125
theorem denseP_values : denseP ⟨0, by decide⟩ = 15 ∧ denseP ⟨1, by decide⟩ = 16 ∧
    denseP ⟨2, by decide⟩ = 15 ∧ denseP ⟨3, by decide⟩ = 14
theorem denseP_le_16 (l) : denseP l ≤ 16          theorem denseP_ge_14 (l) : 14 ≤ denseP l
theorem denseP_le_125 (l) : denseP l ≤ 125        theorem denseT_pos (l) : 0 < denseT l
theorem denseT_le (l) : denseT l ≤ 2 ^ 16         theorem dense_layerCount_pos (l) : 0 < layerCount l
theorem denseT_mul_quot (l) : denseT l * 2 ^ (125 - denseP l) = 2 ^ 125
theorem denseT_dvd (l) : denseT l ∣ 2 ^ 125
theorem dense_quot_pos (l) : 0 < 2 ^ (125 - denseP l)
theorem dense_quot_lt_layerCount (l) : 2 ^ (125 - denseP l) < layerCount l
theorem denseTC_pos (l) : 0 < denseT l * layerCount l
theorem denseTC_lt_pow128 (l) : denseT l * layerCount l < 2 ^ 128
```

Decoder core (`DenseFiber.lean`):

```lean
theorem flat_lt (p) : flat p < 2 ^ 128
theorem flat_mod (p) : flat p % 2 ^ 64 = p.1.toNat      theorem flat_div (p) : flat p / 2 ^ 64 = p.2.toNat
theorem flat_injective : Function.Injective flat
theorem flat_unflat (x) (hx : x < 2 ^ 128) : flat (unflat x) = x
theorem unflat_flat (p) : unflat (flat p) = p
theorem denseValid_iff (l p) : denseValid l p = true ↔ 1 ≤ flat p ∧ flat p ≤ denseT l * layerCount l
theorem denseAccept_iff (l p t) : denseAccept l p t = true ↔ denseValid l p = true ∧ denseLabel l p = t
theorem denseLabel_lt (l p) : denseLabel l p < denseT l
theorem denseRank_lt (l p) (h : denseValid l p = true) : denseRank l p < layerCount l
theorem flat_eq (l p) (h : denseValid l p = true) : flat p = 1 + denseLabel l p + denseT l * denseRank l p
theorem flat_lt_of_valid (l p) (h : denseValid l p = true) : flat p < 5 * 2 ^ 125
theorem denseValid_zero (l) : denseValid l (0#64, 0#64) = false
theorem dense_eq_of_label_rank {l p q} (hp : denseValid l p = true) (hq : denseValid l q = true)
    (hl : denseLabel l p = denseLabel l q) (hr : denseRank l p = denseRank l q) : p = q
```

The accepted words of one label (`t < denseT l`, `r < layerCount l`):

```lean
theorem dense_word_le (l) {t r} (ht) (hr) : 1 + t + denseT l * r ≤ denseT l * layerCount l
theorem flat_denseWord (l t r) (ht) (hr) : flat (denseWord l t r) = 1 + t + denseT l * r
theorem denseValid_denseWord / denseLabel_denseWord (= t) / denseRank_denseWord (= r) / denseAccept_denseWord
theorem denseWord_denseRank (l p t) (h : denseAccept l p t = true) : denseWord l t (denseRank l p) = p
theorem denseWord_injOn (l t) (ht) : Set.InjOn (denseWord l t) ↑(Finset.range (layerCount l))
theorem denseAccept_set_eq (l t) (ht : t < denseT l) :
    Finset.univ.filter (fun p : Node => denseAccept l p t = true) =
      (Finset.range (layerCount l)).image (denseWord l t)
theorem card_denseAccept_eq_layerCount (l t) (ht : t < denseT l) :
    (Finset.univ.filter (fun p : Node => denseAccept l p t = true)).card = layerCount l
theorem card_denseAccept_flat_lt_eq_layerCount (l t) (ht : t < denseT l) :
    (Finset.univ.filter (fun p : Node => denseAccept l p t = true ∧ flat p < 5 * 2 ^ 125)).card = layerCount l
```

Merkle words and the raw count:

```lean
theorem flat_merkleWords (x : BitVec 256) : flat (merkleWords x) =
    (x.extractLsb' 0 64).toNat + 2 ^ 64 * (x.extractLsb' 64 61).toNat + 2 ^ 125 * (quintOf x).val
theorem flat_merkleWords_lt (x) : flat (merkleWords x) < 5 * 2 ^ 125
theorem denseValid_merkleWords_zero (l) : denseValid l (merkleWords 0#256) = false
theorem card_merkleWords_fiber_flat (p : Node) (hp : flat p < 5 * 2 ^ 125) :
    (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card =
      8 * (if flat p < 2 ^ 125 then QUINT_PAIR_NZ + 1 else QUINT_PAIR_NZ)
theorem dense_heavy_iff (l t r) (ht : t < denseT l) :
    1 + t + denseT l * r < 2 ^ 125 ↔ r < 2 ^ (125 - denseP l) - (if t = denseT l - 1 then 1 else 0)
theorem dense_heavy_count (l t) (ht) :
    ((Finset.range (layerCount l)).filter (fun r => 1 + t + denseT l * r < 2 ^ 125)).card =
      2 ^ (125 - denseP l) - (if t = denseT l - 1 then 1 else 0)
theorem card_denseAcceptAns_eq (l t) (ht : t < denseT l) :
    (Finset.univ.filter (fun x : BitVec 256 => denseAccept l (merkleWords x) t = true)).card =
      8 * (QUINT_PAIR_NZ * layerCount l + 2 ^ (125 - denseP l) - (if t = denseT l - 1 then 1 else 0))
theorem card_denseValidLabelAns_eq (l t) (ht) :      -- the same count, filter written as validity ∧ label = t
theorem card_denseAcceptAns_ge (l t) (ht) :
    layerCount l * (8 * QUINT_PAIR_NZ) ≤ (Finset.univ.filter (fun x => denseAccept l (merkleWords x) t = true)).card
theorem card_denseAcceptAns_le (l t) (ht) :
    (Finset.univ.filter (fun x => denseAccept l (merkleWords x) t = true)).card ≤ layerCount l * (8 * (QUINT_PAIR_NZ + 1))
theorem card_denseAcceptAns_le_pair0 (l t) (ht) :   -- the leader's form of the upper bound
    (Finset.univ.filter (fun x => denseAccept l (merkleWords x) t = true)).card ≤ layerCount l * (8 * QUINT_PAIR_0)
theorem card_denseAcceptAns_of_ge (l t) (ht : denseT l ≤ t) : (… the same filter …).card = 0
```

Helpers repeated from the leader under our names (needed because `DigitsCarry` cannot be imported):
`denseSplit256` (= `F/DigitsCarry.lean:430` `splitMerkle256`, private there), `dense_card_loNodeM_eq`
(= `:490` `card_loNodeM_eq`), `denseUnpackM` (= `:525` `unpackNodeM`), `packNodeM_denseUnpackM`
(= `:528` `packNodeM_unpackNodeM`); the fiberwise sum `card_denseAcceptAns_eq_sum` follows `:539`
`card_wotsAcceptAns_eq_sum`. Proof text copied as it compiles in the leader; only names changed.

## Leader lemmas used

- `F/Digits.lean`: `layerCount` (:224), `QUINT_PAIR_0` (:231), `QUINT_PAIR_NZ` (:234), `card_bv64_pair_quint` (:532).
  The heavy and light preimage counts come from `card_bv64_pair_quint` through `dense_card_loNodeM_eq`: the 64-bit
  words `w2, w3` give the top quint; quint `0` has `QUINT_PAIR_0 = QUINT_PAIR_NZ + 1` pairs, each other quint
  `QUINT_PAIR_NZ`; the three free bits `125..127` of the answer give the factor 8.
- `F/Requests.lean`: `quintOf` (:37), `loNodeM` (:49), `packNodeM` (:144), `merkleWords` (:149),
  `packNodeM_snd_toNat` (:152), `packNodeM_injective` (:191).

## For the patched `DigitsCarry`

Names used by `DigitsCarry`: `denseValid`, `denseLabel`, `denseRank`,
`card_denseAccept_eq_layerCount`, `flat_div`, `flat_lt_of_valid`, `denseRank_lt`, `denseLabel_lt`, `denseValid_iff`,
`denseValid_zero`, `dense_eq_of_label_rank`. These names and statements form the decoder interface.

- `wotsValidC l lo hi := denseValid l (lo, hi)`, `payloadC l lo hi := denseLabel l (lo, hi)`,
  `wotsAcceptC l lo hi t := denseAccept l (lo, hi) t`; `(p.1, p.2)` is `p` by structure eta, so the leader's
  filters `fun p => wotsAcceptC l p.1 p.2 t = true` meet these lemmas by `exact` or `show`.
- `card_wotsAcceptC_eq_layerCount` ← `card_denseAccept_eq_layerCount`; `card_wotsAcceptAns_ge` ← `card_denseAcceptAns_ge`;
  `card_wotsAcceptAns_le` (leader form, `QUINT_PAIR_0`) ← `card_denseAcceptAns_le_pair0`. The hypothesis
  `t < 2 ^ htP l` is `t < denseT l` by unfolding `denseT` once `htP = denseP`.
- Only consumer outside `DigitsCarry` in the leader: `F/Completeness.lean:680`, `card_wotsAcceptAns_ge l t.val t.isLt`.
- `acceptC_inj` (same target, same digits) follows from `dense_eq_of_label_rank` plus the rank inverse of
  `DenseRank` (`rankOf_unrank`): equal digits give equal ranks.

## Decoder conventions

1. `denseValid` is one `decide` of the conjunction; `denseValid_iff` turns it into the two inequalities.
2. The interface includes `denseAccept` (valid and label `= t`) and `denseWord`/`unflat` (the inverse `X = 1 + t + T * r`,
   split at bit 64). Neither name copies a leader name.
3. Item 3's condition `flat p < 5 * 2^125` is implied by validity (`flat_lt_of_valid`, from the gate); the card
   is stated with and without it, and the bijection is `denseFiberEquiv`.
4. Item 4's count is stated on `denseAccept l (merkleWords x) t = true` and, equivalently, on
   `denseValid … = true ∧ denseLabel … = t` (`card_denseValidLabelAns_eq`). The upper bound is given in the
   expanded form (`QUINT_PAIR_NZ + 1`) and in the leader's (`QUINT_PAIR_0`).

## Build results

- The standalone `DenseGate` target depended on completion of the base build.
- `DenseGate` built: exit 0, `f-fiber-20261206T041232.log`. Gate holds on all four layers.
- `DenseFiber`: two errors, both "maximum recursion depth" at `apply Finset.filter_congr` after
  `congr 1` on a card of a filter over `Node` and over `BitVec 256`. Replaced by explicit set equalities.
- One remaining lemma (`card_denseAccept_flat_lt_eq_layerCount`) hit the same limit at an
  anonymous constructor on `p ∈ Finset.univ ∧ …` after `ext; rw [Finset.mem_filter]` over `Node`. Rewritten
  through `Fintype.card_subtype` and `Equiv.subtypeEquivRight`, with no membership terms.
- Both modules built, exit 0; the build with all `#print axioms` lines also returned exit 0,
  `f-fiber-20261206T041620.log`.

Trap: over `Node` or `BitVec 256`, avoid `congr 1` / `Finset.filter_congr` and anonymous
constructors on `x ∈ Finset.univ`; go through `rw [Finset.mem_filter, …]` ending in `rfl`, or through subtypes
(`Fintype.card_subtype`, `Fintype.card_congr`).

## What is left

Possible extensions are a version of `card_denseAccept_eq_layerCount`
taking `(lo hi)` separately (the patched `DigitsCarry` can state it in one line), and probability-level
statements (they live in `Rates`/`Completeness`, not here).
