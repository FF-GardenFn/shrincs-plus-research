# Where SHRINCS can save bytes

Savings are signature **payload** bytes against separate draft signatures. “Worst” means *least saved*. CHECKED numbers are reproducible under the stated model. “Stock” SLH means the FIPS 205 algorithms with the draft's **custom parameters**. W = wallet or host, D = signing device, N = validating node. PQ means post-quantum; EC means elliptic curve. Each row stands alone.

| Place | Bytes saved: expected / worst | Signer cost | Who changes | What stays stock | Verdict |
|---|---|---|---|---|---|
| Output commitment; choice of script leaf | DERIVED: 0 / 0 for the same authorization. Choosing EC-only instead of stateless PQ saves `5,777 − E`, where `E` is the unspecified P-521 signature length. | None for encoding | Nobody for existing choices | Output and both schemes | The output stores no signature. Moving a field into the revealed script still costs witness bytes. Keep the PQ recovery leaf. |
| Use the existing stateful path (FXMSS) | DERIVED: mix-dependent; 5,777 minus 548–4,619 = **1,158–5,229** per eligible signature; 0 on fallback | One stateful sign; durable counter | D/W to support safe state if absent | N, output, stateless signing and recovery | **Use where state is reliable.** |
| Witness: infer the indicator from length | CHECKED: **1 / 1** on either path | None | W/N | D, both verifiers after expansion | Lossless; include if already defining the wire format. |
| Witness: fix randomizer bits or require two fields to agree | CHECKED: one extra byte on success; at 256 attempts, **0.633 / 0** B | Mean 256 full calls uncapped; no finite worst-case time to success | W/N; D only for a private prefilter or missing randomness API | Randomized SLH signer and stock verification | Poor return for a hardware signing request. |
| Witness: search for the last byte of the top sibling at verification | ESTIMATED: ≈1 / 0 with a full-form escape for ambiguous recovery | One stock sign; W checks which encoding applies | W/N | D, ordinary root check | DERIVED: up to 256 final joins instead of one, even on invalid data. Poor exchange for one byte. |
| Transaction witness: stateless, same key | CHECKED: for 2, 5, 20 signatures: **49.1 / 32; 256.0 / 192; 1,862.0 / 1,408** per batch | No extra signatures | W/N | D, keys, individual signature checks | Useful only for actual batches. |
| Transaction witness: consecutive stateful leaves | CHECKED: same batch sizes. Balanced depth 8: **128.5 / 32; 513.5 / 448; 2,437.3 / 2,368**. Unbalanced depth 31: **272 / 32; 1,088 / 224; 5,168 / 3,344** | No extra signatures or counter reuse | W/N | D and FXMSS | Larger savings; starting position matters. |
| Block sharing | DERIVED: same payload savings across transactions under the same assumptions; **0 / 0 on-chain** for relay-only compression | None | Relaying peers; consensus N/miners for block savings | D; original transactions if expanded for relay | A block dependency complicates independent transaction validation. |
| Custom stateful algorithms | Not priced, as requested | Depends on change | Tree shape alone: D selects leaves, W preserves shape on key import; N already accepts it. New chain or proof rules: D keygen/signing, W formats/state, N stateful verification and cost limits | Stateless SLH code and hardware, output, EC checks | A different stateful root changes the composite key and the stateless message binding, not the SLH algorithm. |
| Hybrid PQ leaf | DERIVED: **0 / 0** shared signature bytes | Both signatures | Nobody | Both signers and checks | The transaction digest is not sent. No rule derives a curve point or scalar from a hash-signature field. |
| Future PQ key or leaf version | DERIVED: **0 / 0** today; future size unspecified | None today | Specify dispatch now; adopting D/W/N later | Output, current keys and checks | Reserve an upgrade rule before deployment. |
| Stateful witness: short integers (separate codecs) | CHECKED: minimal index, unbalanced depth 255, uniform leaf: **6.125 / 0**. One-byte short counter: **0.980 / 0** | None | W/N | D, state handling, FXMSS after expansion | Small savings without verifier search. |

**Recommendation for the maintainer.** Put size work in the existing stateful branch. A wallet with a rollback-resistant counter can use the shallow leaves first. Persist the advance before releasing the signature; after a restore or any doubt, use the stateless path. This saves thousands of bytes on a single spend without new consensus rules or cooperation from other inputs. For a stateless-only device, the indicator is the one unconditional saving we found that needs neither extra signing nor verifier search.

**CHECKED — stock layout, in wire order.** [layout.py](layout.py) reads the [draft parameters](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#parameters) and prints every offset. WOTS is a one-time chain signature. It authenticates the FORS forest through XMSS, a tree of one-time keys. A sibling is the hash beside the branch being opened.

| Field | Bytes per occurrence | Occurrences | Total bytes |
|---|---:|---:|---:|
| SHRINCS indicator | 1 | 1 | 1 |
| Message randomizer `R` | 16 | 1 | 16 |
| FORS, per tree: secret preimage, then sibling hashes | 16 + 13 × 16 | 10 | 2,240 |
| XMSS, per layer: WOTS message-chain values, checksum-chain values, then siblings | 32 × 16 + 3 × 16 + 9 × 16 | 5 | 3,520 |
| **Bare SLH / wrapped SHRINCS** | | | **5,776 / 5,777** |

**CHECKED — calibration.** [costs.py](costs.py) reproduces 1,707,229 average SHA256 compressions to sign; verification costs 467–2,792 stateless or 255–509 stateful. It uses the draft's 32-byte message and empty context, cached hash prefixes, and skips recovery of the unused final root. The [discussion](../THREAD-NOTES.md) reports no shipping device supporting these parameters. ESTIMATED there: a spend with one input and two outputs costs about 290 virtual bytes with the shortest stateful signature, or 1,600 with a stateless one.

**CHECKED — selection.** Omit a preset zero suffix of `R`, or omit the first FORS sibling's low byte when it matches the leaf computed from the revealed preimage. Length selects short or full; reject a qualifying full form. [witness.py](witness.py) restores identical bytes and runs the draft verifier. With fresh randomness, matching *b* independent uniform bytes costs **256ᵇ signatures on average**: one byte costs about 437 million compressions through the signing API; two cost 65,536 calls. Deterministic signing repeats the signature. `R` is a keyed hash, not the supplied randomness. A device can prefilter `R` for about 765 extra compressions per one-byte saving with cached HMAC pads.

The [subtree search](../../../challenge/p831/COMMON.md) changes an unused subtree until bits of its half-root agree with the other half. Stock stateless trees have no unused leaves. Top half-roots are fixed for a key: signing retries cannot change their agreement. DERIVED: for one byte, 1/256 of independent keys qualify, hence about 256 key generations per qualifying key. Lower FORS leaves vary. The [rank decoder](../../../challenge/f5/SPEC.md) changes how signed digits are chosen. Neither it nor the [challenge's shorter nodes](../BOARD-NOTES.md) encodes stock chain values.

**CHECKED — what a batch shares.** Assume independent uniform digest routes under one key. At depth *r* from the top, two sibling addresses coincide if the first *r* route bits match: probability `2^(−r)`. Layer *j* from the top (starting at zero) shares its tree with probability `2^(−9j)`. Its entire 560-byte WOTS signature repeats with probability `2^(−9(j+1))` because it signs the same child root. The top WOTS thus repeats once in 512 pairs. FORS needs the same 45-bit key address (chance `2^(−45)`) and tree number. Conditional on those, its sibling at depth *t* coincides with probability `2^(−t)`; the secret repeats at the same leaf.

| CHECKED bytes per same-key batch (means unless indicated) | 2 | 5 | 20 |
|---|---:|---:|---:|
| Repeated hypertree siblings alone | 16.0 | 117.0 | 1,048.2 |
| Hypertree siblings saved if both opened children are also rebuilt | 48.0 | 245.0 | 1,656.2 |
| Repeated WOTS signatures, additional | 1.1 | 10.9 | 205.8 |
| FORS paths and preimages, additional | <0.000001 | <0.000001 | <0.000001 |
| Only literal copies removed, stateless total: mean / worst | 17.1 / 0 | 128.0 / 64 | 1,254.0 / 800 |
| Only literal siblings removed, balanced depth 8: mean / worst | 96.5 / 0 | 385.5 / 320 | 1,829.3 / 1,760 |
| Only literal siblings removed, unbalanced depth 31: mean / worst | 240 / 0 | 960 / 96 | 4,560 / 2,736 |

**DERIVED.** For *m* signatures, the expected number of occupied prefixes is `u[r] = 2^r × (1 − (1 − 2^(−r))^m)`. Per level, literal sharing saves `16(m − u[r])` bytes. Sending only missing children saves `16(m − 2u[r−1] + u[r])`: each occupied parent has two children. [batches.py](batches.py) sums all levels, including the forest; spreading routes early attains the minima. For balanced depth *d*, adjacent leaves share a sibling *j* levels above the leaves with probability `(2^d − 2^(d−j))/(2^d − 1)`. In the unbalanced tree a pair starting at counter *s* shares exactly *s* earlier right-hand leaves. Stateful means use uniform valid consecutive starts, without wraparound.

Group simple inputs by committed key and mode in input order. Keep each randomizer, stateful position and counter; derive stateless addresses from each input's own signed message. Send each required preimage or chain signature once and only the missing siblings, in address order. Rebuild upwards, check every input, reject surplus data and bound work by expanded checks. DERIVED: if framing adds one group byte, the stateless pair nets 49.1 − 1 = 48.1 bytes on average, 31 worst. Distinct keys get no such sharing. Relay can expand before checking original witness transaction IDs; on-chain savings require consensus rules.

**CHECKED — other redundancy.** A stateful body at depth *d* has `530 + 16d + ceil(min(d,64)/8)` bytes, strictly increasing and disjoint from bare SLH. A minimal index (at least one byte) saves up to seven in an unbalanced tree. The signer returns the first valid WOTS+C counter; the verifier only checks the supplied counter. Omitting it saves two bytes but can force 65,536 trials on a verifier. For independent uniform grind hashes it fits one byte 98.03% of the time. Addresses, digest and hash padding, chain digits and checksum bits are not transmitted. Both roots bind the message; neither is repeated in the signature.

**DERIVED:** To recover a top sibling byte, cache the computed half-root and try byte values against the public root. With a unique completion and a uniform missing byte, the mean is (1 + 256)/2 = 128.5 final joins. Use short form only for the first matching completion to recover exact bytes.

**Hybrid exception. ESTIMATED** in the [draft](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#why-not-a-hybrid-scheme): a dedicated BIP340 combiner could save 32 bytes. It changes EC signing and verification and needs further analysis; this is not a P-521 result.

**Forward hook.** The [draft, lines 3134–3152](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#shrincs_verify) says:

> Byte `b == FXMSS_HEIGHT` indicates a stateless signature, any other byte `b < FXMSS_HEIGHT` indicates a stateful signature using a WOTS+C leaf at height `b`
>
> The stateless path accepts exactly `SHRINCS_SL_SIGNATURE_SIZE` bytes.
>
> Every other length is rejected.
>
> `shrincs_pubkey`: a 48-byte SHRINCS public key.

**CHECKED:** heights 0–254 and marker 255 exhaust the byte. Key length is checked; there is no scheme registry. The [proposal](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338) says “with two different leaf versions available”; later PQ support is conditional. Reserve one upgradeable PQ leaf version now: old nodes accept it after checking the tree commitment; a later soft fork tightens its rules. Merely reserving a currently rejected number does not suffice. Discourage relay and do not fund that leaf before activation. A separately committed upgradeable key type in the PQ leaf could serve instead. Existing outputs cannot acquire new leaves.

**Security scope. CHECKED (published targets only):** the [draft](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#overview) targets category 1 and a stateless budget of 2⁴⁰ signatures; its proof is in progress. Count every full signature returned to a grinding host. DERIVED: at 256 calls per success that budget buys about 2³² one-byte savings on average. The trial and overlap figures are not forgery bounds. Private selection biases outputs. Neither it nor new stateful rules inherit a proof from FIPS 205 or the challenge's classical random-oracle accounting.
