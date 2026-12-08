# Shared50: a 2,896-byte parameter profile

**Question.** Can four WOTS searches share one budget of 50 probes and still allow public recovery?

**Approach.** A recurrence sizes each suffix of the four counter ranges. At each layer the verifier tests one counter per row and passes the remaining probe budget to the next layer.

**Result.** Two 2,896-byte wires exercised the codec with synthetic authentication data. A recovery fixture used all 50 probes in 11,217 cycles; no complete signature was generated.

**Status.** LOCAL, unfinished.

Promoted #330 uses four fixed WOTS search windows. Shared50 lets the four searches spend at most 50 probes together. It also changes the hash-to-node ranges, two WOTS digit sums, the bottom WOTS base, the message threshold and the WOTS hit multiplicity. It transmits all 180 authentication nodes. The [parameter record](parameters.json) has the exact values. This is a construction and a tested RISC-V component. No complete signature from this profile has been generated.

For four remaining signing ranges, let `M(rs,b)` be the number of wire states needed with `b` probes. The empty suffix needs one state. For a nonempty suffix of depth `d`, choose the least `M` satisfying

```
sum(M // M(rs[1:], b-k) for k in 1..b-d+1) >= rs[0].
```

Partition the first counter range into consecutive rows of these widths, truncating the last at the end. If its row is `k`, encode the offset within the row times its suffix capacity, plus the encoded suffix. The verifier tries at most one counter per row, in increasing order, until a WOTS digest passes. A skipped row issues no hash. At a successful row it keeps the remainder and passes budget `b-k` to the next layer. An honest counter was the first successful counter across the entire signing range; an admissible earlier probe therefore cannot supersede it. A later successful digest is harmless. Conversely a decoded state is determined by its selected row, counter and suffix. This reasoning requires the signer and verifier to use the same WOTS predicate.

The four ranges are 1,021,063, 1,021,063, 1,124,211 and 1,104,943. They need 5,623,737,805,098,915,840 shared states. Pack the state together with twelve base-273 high digits and 168 base-132 high digits in 1,343 bits. The other 21,825 bits hold the 97-bit salt and the low node limbs. The [code](codec.py) implements both wire directions and rejects unused ranks.

The [RISC-V component](images/manifest.json) takes four public child-root pairs as fixture inputs, and queries SHA-256 with the competition's WOTS frame. On two fixtures, Python and RISC-V agreed on every public query, counter and WOTS digit. A synthetic fixture made it consume all 50 probes and 11,217 cycles; that count covers the component on that input. The two 2,896-byte `.wire` files test the codec with synthetic authentication data. They do not authenticate a message. Reproduce the [test receipt](vectors/receipt.json) with `python3 -B shared50/replay.py` from the challenge directory.

The [kernel receipt](kernel.json) checks first-hit recovery, recoding of an accepted row, the budget composition, all 142 actual capacity entries, independent digit-count arithmetic, and the rational inequalities for the changed security prices. The [screen](screen.py) gives 2,375 modeled verifier compressions (exactly the ceiling), 392,639 keygen compressions, and a signing-moment majorant of 64,359 against 65,536. The new ideal per-query fee is at most 999,568 millionths of the allowed fee **if** #330's structural bounds apply to the changed scheme. The no-good-message arithmetic contributes at most 2⁻¹³⁷; this is not the bound on all signing failures. The signed parent's completeness argument, the full adaptive game, and actual machine time still need to be connected to these numbers.

```sh
python3 -B shared50/screen.py
python3 -B shared50/replay.py
python3 -B shared50/proof.py --receipt shared50/kernel.json
```

Promoted #338 scored 2,892 bytes. Its signer tests both the WOTS digits and a required value used to reconstruct a sibling hash. Its verifier learns that value from the digest. Substituting the first hit from Shared50 without transmitting that value would change what gets recovered. The component and proofs apply to profiles in which the tested predicate is public.
