Working notes from the build of the 2,848-byte digest gate and fiber counts; kept for their technical detail.

- **Changed against K's text and our 2,852 files** (`ShrincsGolfCandidate/F5d/DenseGate.lean`, `DenseFiber.lean`, text only, nothing built). Widths follow the freeze: `denseP` = 14, 15, 15, 14, as a `match` on `⟨0, _⟩ … ⟨3, _⟩`, so `htP ⟨k, _⟩` reduces to its numeral, as required by the wire and digest definitions. `denseT l := 2 ^ denseP l`. The digest domain is `35 * 2^122` and the heavy boundary `11 * 2^122`.
  - `DenseGate`, new: `denseK l = 11 * 2^(122 - P)`; `denseT_mul_K` (`T * K = 11 * 2^122`); `dense_gate_hi` (`T * C < 35 * 2^122`, the only gate). Kept names: `denseP_le_16`, `denseP_ge_14`, `denseP_values`, `denseTC_lt_pow128`.
  - `DenseFiber`, what downstream uses (`card_denseAccept_eq_layerCount`, `card_denseAcceptAns_ge`, `card_denseAcceptAns_le_pair0` with `64 * QUINT_PAIR_NZ` / `64 * QUINT_PAIR_0`, and `flat_lt_of_valid` at `35 * 2^122`): proved from the per-word fibre (`card_merkleWords_fiber_flat`) and the word count, in the base's own proof shape. They do not depend on the exact count.
  - `DenseFiber`, the exact count: `card_denseAcceptAns_eq` = `64 * (Q_NZ * C + min C (K - [t = T-1]))`, with `dense_heavy_iff` and `dense_heavy_count`, is an extra. The bounds do not require `dense_heavy_iff`, `dense_heavy_count`, `card_denseAcceptAns_eq`, `card_denseValidLabelAns_eq` and their `#print axioms` lines. They do require `card_denseAcceptAns_eq_sum`, which sits between them and which the bounds use.
  - **Alternative 15, 15, 15, 15:** only the four numbers of `denseP` and the statement of `denseP_values` change. Every other statement is the same text, and `dense_gate_hi` re-decides (it holds for both). With 15 on every layer, every layer is above the heavy boundary and the minimum is `K - [t = T-1]` on all of them; the general statement covers both.
- **Not checked without a build:** every proof. Checked as text or arithmetic:
  - K's `quint_pair_spec` (`35 * Q_NZ + 11 = 2^128`) and `card_bv64_pair_quint` (`if t.val < 11`);
  - `packNodeM_snd_toNat` at `2^58`;
  - an independent count reproduces K's four `layerCount` literals;
  - the upper gate holds at 14, 15, 15, 14 (`T*C/2^122` = 10.53, 16.72, 17.09, 14.45);
  - every `F5d.` name the ported `DigitsCarry` uses exists in the shape it expects.
- **Most sensitive proof steps:** `dense_card_loNodeM_eq` and `denseValid_merkleWords_zero` if K's `quintOf` simp-unfolds differently in the copied context. Then, in the extra only, `Nat.lt_min` (fallback: `lt_min_iff`) and `omega` over `min`.
- **Alternative file:** `ShrincsGolfCandidate/F5d/DenseGate.lean` uses the same `DenseGate` with 15 on every layer: the four numbers, `denseP_values` and two header sentences. `DenseFiber` is the same file for both variants. **Alternative proofs if elaboration fails:**
  - `denseValid_merkleWords_zero`: replace `simp [quintOf]` by `simp only [quintOf, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftRight, Nat.mul_zero, Nat.add_zero]`, or by `decide`.
  - `dense_card_loNodeM_eq`: its text is the base's `card_loNodeM_eq` (K's `DigitsCarry.lean` line 490). If it fails, compare the `open` lines: the base proves it inside `namespace …Digits` with `open BigOperators Requests`.
  - The exact count: only the optional statements listed above.
