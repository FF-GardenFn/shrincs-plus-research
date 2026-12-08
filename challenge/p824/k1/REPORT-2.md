KILL: S = none; r = 170, 176, 180, 192, 200, 224, 256; normalized §6 witness margins ≈ (−13,650,995.627160, −13,650,995.440893) for every r.

| Status | Result |
|---|---|
| Computed exactly | Rational endpoints for all 64 occupancy rows, all 17 low pair rows, the tag costs at each r and both closing coefficients. [Certificate](short-forest-2.json), 98,909 bytes. |
| Bounded rigorously | At full survival, **4.322676432 < 2¹²⁷ A E[V] < 3717.595694**. The lower bound alone kills the row. Even ideal witnesses give normalized margins **< −4.360384968, < −4.360323903** for any admissible c. |
| Estimated | None. Displayed decimals abbreviate rational witnesses. |
| Assumed | The note’s equal-fiber gate, nine-rank syndrome, two same-leaf guards and inherited coverage accounting. No implementation or Lean claim. |

**Why the raw charge already fails.** Use the extended load at all `D=209597759488` survivors. A donor’s regular word is consulted only where the two nibbles of its tree index match the target. If the GF(4) columns at the *other* rows span all four checks, its consulted ranks are exactly uniform conditional on its route. Only 48 of 1,024 relative nibble-match patterns fail that test. In an independent-rank occupancy DP, subtract an **upper** count for coverage with any such donor (sum over named donors). What remains is a **lower** count inside the real law. Disjoint loads give normalized direct contributions `ℓ > 4.037239736` at ≤17 openings and `h > 0.285436695` at 18–26. They improve the earlier 0.651682 without adding it. With `x=2¹²⁷c`, Jensen gives `2¹²⁷B ≥ x+ℓ²/(4x)+h > 5.360262867` for `0<x≤1`. For any positive x, AM–GM still gives `2¹²⁷B ≥ ℓ+h`.

**The upper witnesses.** `W=D·16⁹·4·402·212⁹·5279`, `A=W⌊2²⁵⁶/(128500W)⌋/2²⁵⁶`. The old `2⁻⁵¹` ceiling was **5.8800×10¹⁷ allowances** (its actual dyadic upper at D: `5.6461×10¹⁷`). The new physical-mean upper is `3772.292603` uniformly over the live survivor interval. The [derivation](MOMENTS-2.md) proves domination by retaining five free residues and allowing all four possible words at each dependent quotient. It sharpens the one-target bound by counting deficient donors separately. The pair DP uses the **same history** for both targets, including at the terminal. Full banks and the binomial tail above 64 are paid. Uniform witnesses, **each divided by 2²⁵⁶**, are:

| Upper witness | Numerator |
|---|---:|
| L ≥ E[V_lo²] | 3394377846843661458 |
| μ ≥ E[V_hi] | 3953881027572518358907338405272371908548035008 |
| m₂ ≥ E[V²] | 117849343986588909773967072711 |

**Both closings.** Let `s=2⁻¹²⁸`, `d=1/(136·2¹²¹)+2⁻¹⁸⁵`, `e=1/(r·2¹²¹)+2⁻¹⁸⁵`, `a=2d`, `w=123361/2¹⁴⁴`. Tag 0 charges `s+e`, `e+d` or `2d` for chains; `d+a²` or `a+a²` for binary sites; `a+32768a²` and `a+256a²` for the two unopened pad cases. Opened sites pay their output; the public PK and tags 1/2 cost `s`. Tag 4 costs `w+256a²`, `w+a²` or `w`; replays cost zero. Tag 3 enters through `A V`. The normalized first-step charge falls from `1/2+64/170+2⁻⁵⁸` to `3/4+2⁻⁵⁸`; an ordinary Merkle output keeps `x≥16/17`. All seven rows fit the same `c=1/(136·2¹²⁰)+2⁻¹⁷⁹`. Their upper witnesses give `2¹²⁷B=2¹²⁷(c+A²L/(4c)+Aμ)≈13,650,996.440832`.

`F=2·2⁻³⁶⁷+3·2⁻¹⁶⁰+2⁻¹⁴⁵+2⁻¹³⁶+2⁻¹⁵⁷`. Beyond B, the normalized charges `(theta term, m₂/(theta·Qden), F/Qden)` are respectively `(0.000122070313, 0.186206244, 2.99044×10⁻⁸)` and `(0.000061035157, 1.32114×10⁻¹⁵, 4.94002×10⁻³²)`, rounded up. Exact terms are in `closing_all_seven`. The negative verdict does not rely on these upper witnesses being sharp.

**Parameter changes and limits.** Keep the 128-bit seed split and K. First-step hash rejection is **zero**: Params:106 reduces modulo r. Fixed-carry WOTS hit rates are `KNᵢ/2¹⁴⁴`; about `(21.978,22.274,26.254,22.274)` hits per million fresh counters. The note’s sums change `Nᵢ`; r does not. Recalculated `T=(45500,44895,38089,44895)` and caps `(725385,715738,792045,2862950)` preserve the four search tail exponents. There is no passing size to price or benchmark. At r=256 the strict 129-bit radix lemma is false; individual values still fit. The guard selector, round-11 recursion and independent prefix/suffix bijection need structural changes.

Quick check: `python3 -B work/clean_mean.py 12` → `normalized direct-mean lower >= 1.465358481` using only loads through 12. Full replay: `python3 -B work/second_kill.py` → `KILL: 7/7 first-step radices; no passing size`. The six new scripts reproduce all 17 published reference pair values and 2,016 reference local cells before evaluating the candidate.
