# Dense layer labels on the 2,871-byte base (step 1: 2,870 bytes)

This design combines the parent sources with the arithmetic study
[`../radical/d4-f5dense.md`](../radical/d4-f5dense.md), whose results were not compiled in Lean. Sections 1 to 4 of the study supply the details not specified here; the definitions below take precedence where they differ.

Base: the organizer's master `de9b7034946b` (accepted, 2,871 bytes);
`F` below is `submission/ShrincsGolfCandidate/F5_2871` in it, `M` is `F/Machine`.

## 1 · What changes, in one paragraph

Each of the four hypertree layers signs its child with a one-time signature whose digest is searched by a counter.
In the base, the digest's two words give the first `L-1` digits directly and a payload of `P = [13,14,13,11]` bits, which
the verifier splices into the low bits of that layer's sibling leaf `auth[l][0]`; those bits are not sent. The
fixed-sum test throws away most digests. Here the digest is read as one number, the valid digit tuples are ranked,
and the payload grows to **`P = [15,16,15,14]` bits at the same acceptance probability**: nine more bits are not
sent, and the signature is **2,870 bytes**. Nothing else about the scheme moves: same hash frames, same counters and
caps, same forest, same key generation, same verifier hash count (2,349).

## 2 · Decoder definitions

For a layer `l : Fin 4` write `L = htL l` (23, 22, 21, 20), `w = htW l` (36, 42, 52, 69), `s = htTargetSum l`
(419, 494, 588, 808), `C = layerCount l` (the number of tuples in `(Fin w)^L` with sum `s`;
`F/Digits.lean:224`, `card_tuples_sum_eq_layerCount` at `:485`), `P = denseP l` (15, 16, 15, 14), `T = 2^P`.

- **Flattening.** For a pair `p : Requests.Node` (two 64-bit words): `X p = p.1.toNat + 2^64 * p.2.toNat`. On an
  oracle answer the pair is `merkleWords ans` (`F/Requests.lean:149`), and then `X < 5 * 2^125`.
- **Validity.** `valid l p ⇔ 1 ≤ X p ∧ X p ≤ T * C`. The value `X = 0` is invalid on purpose (the all-zero answer
  must stay invalid: `F/SecCarryEarly.lean`).
- **Label and rank.** `label l p = (X p - 1) % T`, `rank l p = (X p - 1) / T` (so `rank < C` when valid). The
  inverse of an accepted word is `X = 1 + t + T * r`.
- **Digits.** `digit l p c = unrank l (rank l p) c` for a chain `c < L` when valid.
- **Acceptance for a target `t`** (the signer): `valid l p ∧ label l p = t`.
- **Gate that must hold for the widths** (first compile gate): for every layer `2^125 < T * C < 5 * 2^125`.

**Rank order (frozen; the machine routine and the Lean function must agree on it).** Let `a = L / 2` (rounded
down) and `b = L - a`: `(a, b)` = (11, 12), (11, 11), (10, 11), (10, 10). Tuples are sorted ascending by the key
`(d[0] + … + d[a-1], d[0], d[1], …, d[L-1])`: the left-half sum is the most significant key; inside one left-half
sum the left half is in lexicographic order with `d[0]` most significant; the right half varies fastest, also
lexicographic. Chain `c` receives `d[c]`.

**Unranking (the algorithm both sides implement).**
- `n i j` = number of tuples in `(Fin w)^i` with sum `j` (`n 0 j = [j = 0]`,
  `n (i+1) j = Σ_{d < w, d ≤ j} n i (j - d)`).
- `u₀ = max 0 (s - b*(w-1))`, `u₁ = min s (a*(w-1))`; `H u = Σ_{j = u₀}^{u} n a j * n b (s - j)` for `u₀ ≤ u ≤ u₁`,
  and `H (u₀ - 1) = 0`. `H u₁ = C`.
- Given `r < C`: take the first `u` with `r < H u`; `r' = r - H (u-1)`; `rl = r' / n b (s-u)`,
  `rr = r' % n b (s-u)`; unrank `rl` among the left halves of sum `u` and `rr` among the right halves of sum `s-u`,
  each digit by digit, trying digits in ascending order and subtracting the count of completions
  (`n (remaining - 1) (remaining sum - d)`) until the rank is below it; the last digit of a half is its remaining sum.

## 3 · Lean interface of the ranking package (new modules; exact names)

New modules live under `ShrincsGolfCandidate/F5d/` in our overlay (`f5/lean/`), namespace
`ShrincsGolfCandidate.F5d`. Definitions and theorems only; a header in each file says what it derives from.

```lean
-- F5d/DenseGate.lean
def denseP : Fin 4 → Nat            -- 15, 16, 15, 14
def denseT (l : Fin 4) : Nat := 2 ^ denseP l
theorem dense_gate (l : Fin 4) : 2 ^ 125 < denseT l * layerCount l ∧ denseT l * layerCount l < 5 * 2 ^ 125

-- F5d/DenseRank.lean   (the counts n, the split table H, unrank, rank)
def cnt (w i j : Nat) : Nat                      -- n i j above
def splitPrefix (l : Fin 4) (u : Nat) : Nat      -- H u above
def unrank (l : Fin 4) (r : Nat) : Fin (htL l) → Nat   -- total; meaningful for r < layerCount l
def rankOf (l : Fin 4) (d : Fin (htL l) → Nat) : Nat
theorem unrank_lt   (l) {r} (hr : r < layerCount l) (c) : unrank l r c < htW l
theorem unrank_sum  (l) {r} (hr : r < layerCount l) : ∑ c, unrank l r c = htTargetSum l
theorem rankOf_lt   (l) {d} (hd : ∀ c, d c < htW l) (hs : ∑ c, d c = htTargetSum l) : rankOf l d < layerCount l
theorem rankOf_unrank (l) {r} (hr : r < layerCount l) : rankOf l (unrank l r) = r
theorem unrank_rankOf (l) {d} (hd : ∀ c, d c < htW l) (hs : ∑ c, d c = htTargetSum l) : unrank l (rankOf l d) = d
-- plus the step lemmas the machine proof needs: the split search, the division, one digit step, each as an
-- equation on cnt and splitPrefix (see section 5)

-- F5d/DenseFiber.lean  (counting; needs only DenseGate and the leader's Digits/Requests)
-- for a fixed target t < denseT l: the valid pairs with that label are exactly the C words 1 + t + T*r, r < C;
-- the number of 256-bit answers whose merkleWords is valid with label t is
--   8 * (QUINT_PAIR_NZ * C + 2^(125 - P) - (if t = T - 1 then 1 else 0)),
-- which lies between the two bounds the leader's proofs use (8*q*C and 8*(q+1)*C).
```

The patched `F/DigitsCarry.lean` keeps the leader's public names with the new meaning, so downstream files change
as little as possible: `htP` (now 15, 16, 15, 14), `wotsValidC`, `payloadC`, `wotsAcceptC`, `extractDigitC`,
`wotsValidAns`, `wotsAcceptAns`, `carryTarget`, `carryClear`, `carrySplice`, and the lemma names listed in the
study's package 2. `htR`, `htQ1`, `carryPrefix` and the rectangle lemmas are retired.

## 4 · Wire (2,870 bytes)

| Region | Bytes | Content |
|---|---|---|
| Chain lows | 0 to 2039 | unchanged (136 × 120 bits) |
| Merkle lows | 2040 to 2619 | unchanged in size; the four carried slots 5, 15, 25, 34 send the 96 bits just above their omitted low `P` bits (now 15, 16, 15, 14) |
| Middle bits | 2620 to 2789 | 1,366 middle bits in all (the carried slots' middle widths become 14, 13, 14, 15); 1,360 here, 6 in the tail |
| Tail | 2790 to 2869 | little-endian integer `pack5(179 quints) + 5^179 * top`, `top` = low first `remMid:6, salt:129, ctr0:23, ctr1:24, ctr2Lo:20, ctr3:21` (223 bits); reject `tail ≥ 5^179 * 2^223` |

`SIG_BYTES = 2870`, `MID_BYTES = 170`, `REM_MID_BITS = 6`, `TOP_BITS = 223`. Canonical encoding is required in both
directions (`decode_encode` and `encode_decode`): a second accepted encoding of one signature would break strong
unforgeability. Claim: `S = 2870`, `C = 574000`, `A` = the proved sum of the three images.

## 5 · Machine

- The decoder routine keeps the leader's interface (`wots_eval_digest`: reads the answer at `HOUT`, arguments
  layer / signer flag / target, returns valid flag and label, writes the digits at `0x1500 + 8*c`), its clobber
  list and its write footprint. The signer range-checks and compares the label on every trial and unranks only the
  winner; the verifier range-checks, unranks, and splices the label at height zero.
- Tables are **shipped as image data** in the sign and verify images (no start-up construction): per layer the
  one-word counts `n i j` for `i ≤ b`, `j ≤ min(s, b*(w-1))` and the two-word split prefixes `H u` (the study's
  "Half" form, 230,264 bytes an image; the second score key only breaks ties). In Lean the data is the list of
  bytes of those functions' values, computed, not typed in; proofs look entries up through an algebraic lemma, never
  by evaluating the list.
- Proposed layout (see `asm/LAYOUT.md`): tables, padding, stack room and the parent’s 848 legacy bytes at their existing address
  `0xfffcb0`; an entry shim sets the stack pointer; existing code stays at its addresses, the new routine is
  appended and entered by a jump from the old routine's first word.
- Limits at 2,870: verifier hash blocks 2,349 against `floor(4121*2870/5024) = 2,354`; verifier cycles: the
  leader's components sum to 497,182, the new decoder adds at most 18,694 over four layers, the ceiling is 574,000.

## 6 · Invariants

1. Acceptance probability per trial and per target is within the two bounds the leader's completeness and budget
   proofs use; their numbers do not move (same caps, same moment certificate 62,105.13 of 65,536).
2. Security charges one fixed word pair per query, as in the base; no statement charges a label's mass or multiplies by
   `T`. The occupancy files (`F/Occ*`) are not touched.
3. The same rank order in the Lean function and in the routine (tests on both sides of every split boundary, the
   first and last rank, `X = 0, 1, T*C, T*C + 1`).
4. Canonical wire; every illegal tail rejected.
5. The table data is never written: every routine's write footprint is disjoint from it.

## 7 · Kept open for step 2 (the 16-bit message-gate carry, 2,868 bytes)

Slot 41 (`auth[3][7]`) is reserved for it: nothing in this step uses its low 16 bits. The tables, the rank order
and the tail's six-bit remainder do not change in step 2.
