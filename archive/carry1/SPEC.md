# Carry1: four layer digits and full counters on the 2,881-byte base

The second version uses the accepted 2,881-byte base. Port maps: [../../challenge/radical/b1-scheme.md](../../challenge/radical/b1-scheme.md), [../../challenge/radical/b2-security.md](../../challenge/radical/b2-security.md), [../../challenge/radical/b3-machine.md](../../challenge/radical/b3-machine.md) (Astra; their CONJECTURE lines are unproved), our tail design [../tail9/SPEC.md](../tail9/SPEC.md).

Trees: **`G` = the base**, the accepted 2,881 leader (organizer master `9c3a123c`): the 2,883 leader plus the message-digest carry (the low 16 bits of `auth[3][8]` ride in the message gate; `GateCarry.lean`), an upfront table of the two top halves in the signer, both top halves disclosed from the start, `HT_CANDS = 3`. `L` = the 2,883 leader; its `Codebook.lean` is identical to `G`'s. `O` = the earlier accepted family, donor of the layer-carry proofs and machine routines. The organizer's repository is under the Apache 2.0 licence; every file we derive from `O` or `G` says so in its header.

## 1. What changes on `G`

The four layer digests stop using the sparse decoder and carry four more digits of the SAME node, `auth[3][8]` (wire Merkle slot 40, the root child the signature sends):

| Carrier | In the base `G` | Becomes | Digit radix |
|---|---|---|---|
| message digest | carries node bits 0..15 (accepted) | unchanged | 65536 |
| layer 0 and 1 digests | sparse decoder, `474·N01` accepted of `2^136` | dense: on `x = ans[0:136]`, accept iff `x < 474·T·N`; word = `unrankWots l (x mod N)`; digit = `(x / N) mod T` (the form of `O/Codebook.lean:1569`) | `T0 = T1 = 58099` |
| layer 2 and 3 digests | same with `N23` | same | `T2 = T3 = 54666` |

`N01 = 3163201056764455851279095795159280`, `N23 = 3361878186677697584292042842708536`, `T = floor(2^136 / (474·N))`. The valid words stay exactly the leader's (`wotsValidX`); only the map from digest to word changes (`Carry1/WotsRank.lean`, done).

- **Node split.** `G` sends `y = node >> 16 < 69·2^105` as 105 raw bits and a radix-69 high digit. New: `y = r + 2^42·q`, `r` = 42 raw bits (node bits 16..57), `q < 69·2^63`; divide `q` successively by `[T0, T1, T2, T3]`: the remainders are the four digits, the last quotient `sq` is a mixed-radix digit of **radix 64** that replaces the radix-69 digit. The verifier recomposes and **rejects `q ≥ 69·2^63`** (without this check the codec is not a bijection onto the honest range: `64·T0·T1·T2·T3 > 69·2^63`).
- **Counters in full.** `HT_CANDS = 1`, wire radix = `htMaxCtr l` (1208151, 1208151, 1136753, 1136753; all below `2^24`, the frame's counter field). The verifier rejects a counter at or above `htMaxCtr`. With a dense decoder an earlier counter of the same residue decodes to another digit, so the first-decode rule of `G` would pick the wrong one.
- **Signer.** The top table exists in `G`. For each layer, the target digit is a function of the table and of the position through one bit (top leaf index below 256 or not). The signer takes the first counter that passes the TARGET decoder and sends it in full. Lower layers are otherwise untouched (no early sibling leaf: the spread layout of `O` costs 3,533 more signer blocks against about 2,080 of room).
- **Verifier.** One digest per layer; the digits are read, not tested; the node is spliced after the first eight levels of the layer-3 climb, before the root hash. The last layer digest takes the layer-2 tree's two children, so there is no circularity.

## 2. Recomputed parameters on `G` (arithmetic, not a certificate)

| | No tail | With seven agreed bits (seven of the 42 raw bits) |
|---|---|---|
| mixed-radix bits + raw bits | 1,189 + 21,802 | 1,189 + 21,795 |
| payload + pad → bytes | 22,991 + 1 → **2,874** | 22,984 + 0 → **2,873**, no spare bit |
| verifier blocks / limit | 2,352 / 2,357 | 2,352 / 2,356 |
| verifier cycles limit | 574,800 | 574,600 |

Estimates, not proofs: signer moment about 65,238 to 65,390 of 65,536 (b1 on `L`, a5 on `G`); key-generation exponent with the seven-bit search below 15.9852; verifier cycles about 571,300 (b3: about 3,300 spare, the tightest number). Images about 31,100 bytes.

## 3. Soundness (no break found under the conditions below)

- The root binds the node: (16 gate bits, 42 raw bits, four digits, `sq`) → node is injective, and the node is a direct input of the final root frame, where a non-canonical input needs the 128-bit root match.
- A layer digest not made by the signer must then hit one fixed (digit, word) pair: `474·2^120` answers of `2^256`, the leader's present per-target cost. This holds only if the layer binding is stated with the TARGET decoder: with the pair decoder the event "decodes to the signed word" has mass `T·474/2^136`, about `2^-111` per call, which the bound cannot pay. `G`'s own proof (splice first, then reuse the layer argument unchanged) works for the gate only because the gate digit does not change the decoded digest; it does not transfer to the layers.
- Targets are functions of start-disclosed values and one address bit. The hidden-pair term for an unsigned leaf and the inverse-shift history of the simulation stay as in `O`.

## 4. Construction constraints

- **Codec:** reject `q ≥ 69·2^63`; `sq` is a checked mixed-radix digit of radix 64; both inverses proved with digit-below-radix hypotheses; the zero pad checked; with the tail no bit may be added anywhere.
- **Signer:** the target depends only on the table and the leaf address, through the one bit; first counter passing the target decoder; counter sent in full.
- **Verifier:** one probe per layer; reject counter ≥ `htMaxCtr`; splice (and later the tail copy) after the layer-3 climb's first eight levels, before the root hash.
- **Proof:** `wotsBind` and `queryBadO` stated with `decodeTarget l (topDigit v w)`; the backward lemma derives the node equation before `wotsBind`; the verifier is the leader-shaped loop on the spliced signature, digits defined from the trace; the off-trace dummy answer is all-ones (zero now decodes: rank 0, digit 0); for the tail, disclosure by threshold on the top tree (heights 4 and up on the right spine) and every tail term weighted (the leader's cap term is `2^-138`; unweighted over 12,288 counters it would be `2^-124.4` against a slack of `2^-137`).

## 5. Components and proof obligations

| # | Package | Files (under `lean/ShrincsGolfCandidate/Carry1/` unless said) | Receipt | State |
|---|---|---|---|---|
| B2 | Executable rank bijection | `WotsRank.lean` | bijection with `wotsValidX`, all layers | **done**, rebuild exit 0 |
| B1 | Digit decoders, generic in the ranking; fixed-pair mass; shift | `HWots.lean` | `474·2^120` per pair; `decodeTarget c (shift c y) = decodeRef y` | partial |
| K | **The decisive lemma**: target-aware layer binding under root binding, on an abstract verification run | `BindTest.lean` | the leader's backward layer step with the target decoder as an interface, no probability, no machine | proof obligation |
| C | Parameters and pure codec (node split, counters, mixed-radix layout, wire length) | `Params.lean`, `NodeCodec.lean`, `SchemeCodec.lean` | both inverses, 2,874 bytes | design |
| D | Ideal programs (target search, one-probe verifier, delayed splice); honest signature verifies | `Scheme.lean` | completeness of the honest signer | uses C |
| E | Budgets: signer moment, completeness terms | `Budgets*.lean` | the moments, `< 2^-128` | uses D |
| F | Security chain: binding, relabeled simulation with the inverse history, fixed-pair site cost, cap with two rejection sets per layer | per b2's file list, restructured as section 3 says | `IdealSecure` of the new programs | uses K and D |
| M | Machine: decoder group (in `asm/`), pack and unpack, signer and verifier flows, refinement proofs | `asm/`, `Machine/*` | the 2,874-byte certificate | partial decoder group |
| H | Tail: seven agreed bits | our Tail modules re-based | the 2,873-byte certificate | tail extension |
