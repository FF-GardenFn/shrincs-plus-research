# Spending a SHRINCS fallback after the ECC tripwire

CITED — `t3338.txt` post 1 proposes ECC and PQ leaf versions and a tripwire that can disable the ECC leaf. The calculations below assume that restriction and the particular sharing rule have taken effect; BIP 360 alone does not add SHRINCS or authorize signature sharing.

A holder with one coin cannot share its signature. A holder with several coins can avoid nearly all repeated signature payload **if their outputs were set up for the same authorization before the tripwire**. The certificate gives a smaller, different saving: each input still signs. A timestamp commitment addresses a different deadline; it does not make the eventual authorizations or historical proofs disappear.

**How to read the numbers.** CHECKED means a script was run; DERIVED means arithmetic on checked results; CITED identifies the supplied file and post or section; ESTIMATED identifies a choice the proposal does not specify. A table’s caption applies to every numeric cell, including its scenario labels. Conditional tables are CHECKED for the stated serialization, ESTIMATED as protocol or wallet outcomes. References below use paths relative to `inputs/`; the three BIPs are under `vnprc/sources/`, forum posts under `sources/forum/`. Monetary figures are satoshis. No plots or observations of address ownership are needed.

## Regression gates

CHECKED — `regress.py` copied the upstream archive under `out/`, ran its test suite, removed its numeric products, ran its analysis, and compared the regenerated files to the supplied copies. All 13 tests and all 8 numeric products passed. Matplotlib was absent on the recorded run; only the upstream plotting function was skipped. No fetch, Rust rebuild or new chain data was used.

CHECKED — independent wire-size checks against CITED `vnprc/docs/results.md`, “Network-wide sensitivity”; `t3446.txt` post 3; `t2749.txt` post 46; `t3338.txt` post 177:

| Gate | Result | Comparison |
| --- | --- | --- |
| All modeled legacy outputs, m=1 | 149.277473 direct; 101.039164 covenant full days | 149.3 / 101.0 |
| Depth-one PQ payment, one input, two P2MR outputs | 5,867 witness B; 6,417 WU; 1605 vB | 10.42 × 616 WU P2TR key path; 623 payments/block |
| Same shape, first stateful | 638 witness B; 1,188 WU | 3,367 payments/block |
| Marginal stateless input, mixed / draft | 5,385 / 6,031 WU = 1,346.25 / 1,507.75 marginal vB | 1,347 / 1,508 sat if rounded separately at 1 sat/vB; ≈1,300–1,500 |

DERIVED — the marginal figures exclude the output and transaction overhead; they need not equal the fee for a one-input sweep. Relative to post 177’s CITED approximate 75-sat ECC leaf, they are about 18–20×. A depth-one x-only Schnorr example with default hash type gives (164+135)/4=74.75 marginal vB; the post’s approximate comparator is not a sizing of the proposed P-521 or hybrid paths. This is a different denominator from the CHECKED two-output P2TR payment ratio. No fee-market prediction is involved.

## What a first or additional input transmits

CITED — BIP 141, “Transaction ID”, “Block size” and “Transaction size calculations”; BIP 341, “Script validation” and “Common signature message”; BIP 360, “Design”, “Script Validation” and “Transaction Size and Fees”. Write `F(x) = CompactSize(len(x)) || x`; a witness is its CompactSize item count followed by one F per item. There is no annex. The P2MR control is one version/parity byte plus a 32-byte sibling for every level; no internal key. The archived BIP 360 v0.13.0 (changelog and “Script Validation”) executes depth-zero scripts, unlike the benchmark’s earlier draft. Our ECC/PQ trees have at least two leaves regardless.

CHECKED — a stripped input is txid 32 + vout 4 + empty scriptSig length 1 + sequence 4 = **41 B / 164 WU**. A P2MR output is value 8 + length 1 + version/push/root (1+1+32) = **43 B / 172 WU**. Version and locktime are 4 B each; input/output counts each take 1 B in these sweeps. Marker/flag cost 2 WU once per transaction. Thus a sweep weighs **214 + 164m + Σwitness B** WU; the two-output regression has 137 stripped bytes, or 550 WU before the input witness. vB = ceil(WU/4) once per transaction. A witness byte is one WU, not one vB.

ESTIMATED wire convention, CHECKED against the benchmark — the signed PQ leaf is `PUSH48 <key> CHECKSIG` (50 B), in a new PQ-capable leaf version. With explicit one-byte ALL (CITED BIP 341’s non-default hash-type convention), witness = `[signature || ALL, script, control]`. At depth one and these signature lengths this is **1 + (3+S+1) + (1+50) + (1+33) = S+90**. With implicit ALL it is one byte smaller per actual signature (`hashflag=0`). Post 3 fixes the combined overhead, not the location of every byte of a future PQ encoding. The P2TR comparison instead uses the BIP 341 default 64-byte key-path signature (1+1+64). No tuning of weights, key sizes, or block capacity. The new leaves must support these stack items beyond today’s 520-byte limit; no hybrid, CPU repricing, or special PQ discount.

CITED — `sources/SHRINCS-head-b9464f9.md`, “Public key and signature sizes”, “Parameters”, `shrincs_sf_leaf_select`, `shrincs_sign` and `shrincs_verify`; `t2158.txt` post 1 (older construction) and `t3446.txt` post 3. The draft stateless signature is 5,777 B; `sources/our-proposal-README.md` §1 reports the separate 5,131 B mixed design. Stateful sizes use the current draft, not the earlier 324-byte headline. For an unbalanced tree of depth D and k previous signatures, leaf depth t=min(k+1,D) for 0≤k≤D. The last two leaves have the same depth. The exact byte count is **1+16+ceil(min(t,64)/8)+2+512+16t**. It starts at 548 B, rises by about 16 B per use (also index-width steps), and tops out at 4,619 B at D=255. A balanced tree has constant t for its usable leaves. Lost/uncertain state or exhaustion uses stateless signing; never reuse a one-time counter.

ESTIMATED wallet and tree layout — P2MR retains the disabled ECC leaf. A plain output has ordinary SHRINCS at depth one. A feature output is `(ordinary SHRINCS, (ECC, auxiliary subtree))`. Thus ordinary spends still have depth one and the auxiliary subtree starts at depth two. Unused slots in its fixed-height balanced tree are padded; an unpadded or frequency-weighted tree has leaf-specific depths. `layout=aux` puts the auxiliary subtree at depth one and ordinary signing at depth two; `layout=ecc` puts both at depth two. No tree is rewritten at the tripwire. Script/opcode bytes below are size placeholders, not deployable scripts.

**CHECKED witness and marginal input weight** under those ESTIMATED encodings. Each cell is **first witness B / follower witness B** (in parentheses: first / follower total input WU including the stripped input). The first two inputs of a five-input, fully eligible group are shown. The per-signer counter advances where a key must sign repeatedly. A singleton ordinarily uses the normal leaf; the recovery case actually exercises its recovery leaf.

| Path | Draft stateless | Mixed stateless | Stateful k=0 | Stateful k=10 |
| --- | --- | --- | --- | --- |
| One per input (distinct keys) | 5,867 / 5,867 (6,031 / 6,031) | 5,221 / 5,221 (5,385 / 5,385) | 638 / 638 (802 / 802) | 799 / 799 (963 / 963) |
| One per input (eligible group reuses key) | 5,867 / 5,867 (6,031 / 6,031) | 5,221 / 5,221 (5,385 / 5,385) | 638 / 654 (802 / 818) | 799 / 815 (963 / 979) |
| Shared certificate | 5,874 / 5,167 (6,038 / 5,331) | 5,228 / 4,567 (5,392 / 4,731) | 638 / 654 (802 / 818) | 799 / 815 (963 / 979) |
| OP_CC | 5,867 / 69 (6,031 / 233) | 5,221 / 69 (5,385 / 233) | 638 / 69 (802 / 233) | 799 / 69 (963 / 233) |
| OP_CIV | 5,867 / 270 (6,031 / 434) | 5,221 / 270 (5,385 / 434) | 638 / 270 (802 / 434) | 799 / 270 (963 / 434) |
| conduition: common public key | 6,125 / 344 (6,289 / 508) | 5,479 / 344 (5,643 / 508) | 896 / 344 (1,060 / 508) | 1,057 / 344 (1,221 / 508) |
| gmaxwell: recovery key | 5,899 / 118 (6,063 / 282) | 5,253 / 118 (5,417 / 282) | 670 / 118 (834 / 282) | 831 / 118 (995 / 282) |

The rows have different authorization conditions:

- **One signature per input.** CHECKED — each witness is the signed leaf above. Every independent key starts at its specified k; if one key signs a group, its jth signature starts at k+j−1. ESTIMATED table settings: unbalanced D=255, k=0 and k=10 (first signature 548 and 709 B respectively). “Independent” and “Repeated key” give both counterfactuals.
- **Certificate.** CITED — `sources/our-proposal-README.md` §2 reports a common 704-byte top certificate and *net* savings of 693, 2,793 and 13,293 B at g=2,5,20. DERIVED — the residual overhead matches 3+4g bytes at all three points. ESTIMATED framing: allocate seven extra bytes to the first signature item and four to each later item; total is invariant to where that metadata sits as long as item prefixes stay the same width. Witnesses are signed(S+7) and signed(S−704+4); no group framing for g<2. The unseen format is not specified; header/reference widths are parameters. Signer fixes the group in advance, chooses randomizers, reserves key budget, releases signatures together; cap 20 here. It still verifies one signature per input. Without grouped-witness consensus the on-chain saving is zero. CITED — “Both together” gives a **658 B** top for mixed layers: applying the same framing is an ESTIMATED extrapolation, not a measured or security-validated combination. No such certificate is specified for stateful signatures; those cells explicitly price the ordinary same-key fallback.
- **OP_CC.** CITED — `t2177.txt` post 1: first input for an identical scriptPubKey signs ALL; later inputs reveal just the OP_CC leaf and its control. CHECKED — `[one-byte opcode, control(d)]` costs 1+(1+1)+F-length(control); at d=2, **69 B**. At d=1 it costs **37 B**, including the stack count omitted on both sides of the post’s difference. An ordinary distinct receiving address cannot borrow this signature. Posts 2, 7, 10 and 14 object that rewarding public address reuse harms other users’ privacy too.
- **Tadge’s OP_CIV.** CITED — `sources/OP_CIV-bitcoindev-2025-11-01.txt`, Dryja’s opening message, “Deterministic key wallets” and “Address re-use and replay attacks”. At address creation a wallet commits to selected already-known outpoints. A follower reveals a leaf for an outpoint actually present in this sweep. Its input position is supplied *at spend time*: here the oldest, normally signed ALL input is at position zero, encoded as an empty Script number with a one-byte witness length. ESTIMATED — the script pushes a 32-byte nonce, a 32-byte txid and a separate four-byte LE output number, then CIV and TRUE (VERIFY semantics). That is (1+32)+(1+32)+(1+4)+1+1 = **73 B**. No extra outpoint is added to the stripped input. With L candidates, d=2+ceil(log2 L); L=10 gives d=6. CHECKED — 1 count + 1 index field + (1+73) + (1+193) = **270 B**. If uint32 is a minimal Script number, small vout and/or a TRUE-returning opcode shorten this. Empty nonce is allowed but gives up hiding against guesses; deterministic secret nonces avoid separate entropy backup. Fresh addresses can qualify; pre-generated addresses, missing link metadata, or spent anchors may prevent it. Exact outpoints preclude signature-free cycles; the signed transaction binds all inputs and outputs.
- **conduition.** CITED — same mailing-list file, his Nov 1 reply and Nov 28 cost note. Commit each address to a deterministic neighborhood of **public keys**, e.g. the nearest 100 in the account. An eligible set has a **common intersection** and the owner can sign with that key. Reveal the very same public-key leaf on **every** covered input, with an ALL-covering signature only on the first. There is no prevout, nonce or required live UTXO set, and this is not Boris’s sliding-window variant. The proof paths can differ. ESTIMATED: explicit 48-byte SHRINCS key, L=100, d=9, implicit group reference. CHECKED — first uses signed(S,9); followers use `[50-byte key script, control]`: **1+51+(3+289)=344 B**. The November estimate of about (h+1)×32 B per follower is a rough path/reference count, not a framed P2MR witness. Common ownership becomes provable when spent, rather than publicly at receipt.
- **gmaxwell.** CITED — `t2158.txt` post 15 proposes distinct SHRINCS keys sharing a single recovery key and a consensus rule for **one recovery signature for one sweep**. It does not define a witness, leaf or index. ESTIMATED — one dedicated auxiliary leaf with the full recovery key on every covered input; first uses signed(S,2), followers reveal `[50-byte recovery-key script, control(2)]`, i.e. **1+51+66=118 B**. The consensus rule must authorize each input under the same recovery key and bind the whole sweep; a mere empty CHECKSIG witness does not work. Sharing a seed is insufficient. Linking outputs in the rare recovery event costs privacy; data and authority for every covered coin must survive restoration. Stateful recovery rows are conditional on an intact, independently state-managed recovery signer. A strictly never-used recovery key has k=0; a seed-only restore normally needs the stateless row. Ordinary unshared inputs must still have a valid unilateral path.

**CHECKED sensitivity to unspecified bytes** (draft stateless, fully matching five-input wallet); all alternate encodings are ESTIMATED, not recommendations. This exposes ranges rather than treating the post drafts as wire standards.

| Option | Alternative assumption | First B | Follower B | Sweep WU |
| --- | --- | --- | --- | --- |
| OP_CC | Shallow OP_CC; deeper signer | 5899 | 37 | 7,081 |
| OP_CIV | One candidate; shallow aux; empty nonce; minimal vout; true-returning | 5899 | 73 | 7,225 |
| OP_CIV | Ten candidates; 16-byte nonce; minimal vout | 5867 | 250 | 7,901 |
| OP_CIV | 256 candidates, full nonce | 5867 | 400 | 8,501 |
| Common leaf | One candidate, shallow key subtree | 5867 | 86 | 7,245 |
| Common leaf | 256 candidates, implicit selector | 6157 | 376 | 8,695 |
| Recovery | Shallow full-key leaf | 5867 | 86 | 7,245 |
| Recovery | 32-byte key ID; first also supplies the public key | 5932 | 102 | 7,374 |
| Recovery | Full key and optional one-byte follower selector | 5899 | 120 | 7,413 |

DERIVED — every additional control sibling costs 32 B, plus a two-byte CompactSize step when depth crosses from seven to eight. The BIP limit is 128 levels. Padded candidate trees give a conservative path for their L; adjust L and layout or substitute actual depth. The helper `civ_witness(p, depth, input_position)` prices other input orders. A CIV target position j≠0 adds len(minimal positive ScriptNum(j)) bytes while the witness length prefix still fits in one byte. Further selector fields for common/recovery keys add a CompactSize length plus the selector on each referencing input; zero means the modeled rule locates it implicitly. There is no protocol-specified upper fee or one mandatory nonce, recovery encoding, or tree height.

## Holder costs and the boundary of the certificate result

ESTIMATED applicability — the owner makes **one sweep into one P2MR output**, no change. At target fraction f, at most g=floor(fm) coins form one compatible set, including its signer; the other m−g each sign independently. There are max(g−1,0) signature-free followers only for an actual one-signature rule. Several disjoint sets would each need a signer. f describes this wallet, not a measured population share. For plain-one-key, certificate and OP_CC the g keys coincide; a same-key counterfactual advances the stateful counter within that group. All other ordinary primary keys and the outside singletons are distinct and start at the stated k. Recovery uses a real recovery leaf even for one eligible coin; at g=0 only ordinary signing is available. If a unilateral key is also unavailable, a fee estimate cannot make its coin spendable.

**CHECKED applicability counts** under these ESTIMATED fractions. The group column includes the signer if present; a group of one gives no sharing. Certificate followers still sign. A certificate on a stateful group has zero beneficiaries.

| m | Target share | Compatible coins / m | Potential followers / m | Required signatures: one-sig rule / certificate |
| --- | --- | --- | --- | --- |
| 1 | 1 | 1/1 | 0/1 | 1 / 1 |
| 5 | 1 | 5/5 | 4/5 | 1 / 5 |
| 20 | 1 | 20/20 | 19/20 | 1 / 20 |
| 1 | 1/2 | 0/1 | 0/1 | 1 / 1 |
| 5 | 1/2 | 2/5 | 1/5 | 4 / 5 |
| 20 | 1/2 | 10/20 | 9/20 | 11 / 20 |

| Wallet feature | Condition for those g coins | Example that drives f to zero |
| --- | --- | --- |
| One per input | No common condition; each coin needs its own spend authority. | Key unavailable: cannot spend at all. |
| Certificate | Same stateless key, same selected top certificate and grouped witness. | Fresh uncorrelated keys or no grouped witness rule. |
| OP_CC | Exactly equal scriptPubKeys including the committed tree; first matching input signs ALL. | New unrelated address per receipt, even if one wallet owns them all. |
| OP_CIV | Each follower has a path to a co-spent committed outpoint, here the same oldest signer. | Pre-generated address pool before any of those outpoints existed. |
| Common leaf | The committed public-key sets intersect, and this wallet can sign with that key. | Separate accounts or neighborhoods with no common key. |
| Recovery | Distinct ordinary keys explicitly give the same recovery key authority. | Separate recovery domains or no recoverable authorizing key. |

**Where “~12%” sits.** CITED — `t3338.txt` post 177 points to `sources/our-proposal-README.md` §2. DERIVED from the checked sweep: 19 × 704 = 13,376 duplicate payload bytes (704/5,777 = 12.19% of each further signature before framing); subtract 83 framing bytes = **13,293 B**. Relative to 20 × 5,777 = 115,540 signature bytes, this is **11.51% net** (11.58% gross). Relative to 120,834 WU it is **11.00% of this transaction**. It is neither a single-owner entitlement nor an upper bound on skipping whole signatures. At five inputs the certificate saves 9.67% net of signature bytes; at one it saves zero. With twenty fully compatible inputs a one-signature rule removes **95% of fixed-length signature payload**; outpoints, scripts, Merkle paths, and the destination remain.

**Reading the holder tables.** CHECKED serialized WU, BIP-rounded vB, fees in satoshis, and savings under the ESTIMATED wallet assumptions. “Tx %” = (one-per-input WU − modeled WU) / one-per-input WU. “ΔWU/sig %” uses that *same net wire saving*, including replacement proofs, divided by ordinary signature bytes (one witness B = one WU). “Sig %” isolates the signature format itself: (ordinary signature payload − transmitted signature payload − new group framing) / ordinary signature payload, with no key, proof or sighash bytes in the denominator. The TSV also gives gross signature savings, signing count, framing and the exact baseline. For stateful repeated keys the comparator is the same sequence of counters, not m copies of a first signature. Rates are fixed scenarios, not estimates of future fees. A negative saving means an extra leaf proof costs more than the byte reduction.

### All inputs eligible

**CHECKED under the stated assumptions — draft stateless (SL5777).**

| Path | Inputs | WU | vB | 1 sat/vB | 10 sat/vB | 50 sat/vB | 100 sat/vB | Tx % | ΔWU/sig % | Sig % |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Independent | 1 | 6,245 | 1,562 | 1,562 | 15,620 | 78,100 | 156,200 | 0.00 | 0.00 | 0.00 |
| Independent | 5 | 30,369 | 7,593 | 7,593 | 75,930 | 379,650 | 759,300 | 0.00 | 0.00 | 0.00 |
| Independent | 20 | 120,834 | 30,209 | 30,209 | 302,090 | 1,510,450 | 3,020,900 | 0.00 | 0.00 | 0.00 |
| Certificate | 1 | 6,245 | 1,562 | 1,562 | 15,620 | 78,100 | 156,200 | 0.00 | 0.00 | 0.00 |
| Certificate | 5 | 27,576 | 6,894 | 6,894 | 68,940 | 344,700 | 689,400 | 9.20 | 9.67 | 9.67 |
| Certificate | 20 | 107,541 | 26,886 | 26,886 | 268,860 | 1,344,300 | 2,688,600 | 11.00 | 11.51 | 11.51 |
| OP_CC | 1 | 6,245 | 1,562 | 1,562 | 15,620 | 78,100 | 156,200 | 0.00 | 0.00 | 0.00 |
| OP_CC | 5 | 7,177 | 1,795 | 1,795 | 17,950 | 89,750 | 179,500 | 76.37 | 80.29 | 80.00 |
| OP_CC | 20 | 10,672 | 2,668 | 2,668 | 26,680 | 133,400 | 266,800 | 91.17 | 95.35 | 95.00 |
| OP_CIV | 1 | 6,245 | 1,562 | 1,562 | 15,620 | 78,100 | 156,200 | 0.00 | 0.00 | 0.00 |
| OP_CIV | 5 | 7,981 | 1,996 | 1,996 | 19,960 | 99,800 | 199,600 | 73.72 | 77.51 | 80.00 |
| OP_CIV | 20 | 14,491 | 3,623 | 3,623 | 36,230 | 181,150 | 362,300 | 88.01 | 92.04 | 95.00 |
| Common leaf | 1 | 6,245 | 1,562 | 1,562 | 15,620 | 78,100 | 156,200 | 0.00 | 0.00 | 0.00 |
| Common leaf | 5 | 8,535 | 2,134 | 2,134 | 21,340 | 106,700 | 213,400 | 71.90 | 75.59 | 80.00 |
| Common leaf | 20 | 16,155 | 4,039 | 4,039 | 40,390 | 201,950 | 403,900 | 86.63 | 90.60 | 95.00 |
| Recovery | 1 | 6,277 | 1,570 | 1,570 | 15,700 | 78,500 | 157,000 | -0.51 | -0.55 | 0.00 |
| Recovery | 5 | 7,405 | 1,852 | 1,852 | 18,520 | 92,600 | 185,200 | 75.62 | 79.50 | 80.00 |
| Recovery | 20 | 11,635 | 2,909 | 2,909 | 29,090 | 145,450 | 290,900 | 90.37 | 94.51 | 95.00 |

**CHECKED under the stated assumptions — mixed stateless (SL5131).**

| Path | Inputs | WU | vB | 1 sat/vB | 10 sat/vB | 50 sat/vB | 100 sat/vB | Tx % | ΔWU/sig % | Sig % |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Independent | 1 | 5,599 | 1,400 | 1,400 | 14,000 | 70,000 | 140,000 | 0.00 | 0.00 | 0.00 |
| Independent | 5 | 27,139 | 6,785 | 6,785 | 67,850 | 339,250 | 678,500 | 0.00 | 0.00 | 0.00 |
| Independent | 20 | 107,914 | 26,979 | 26,979 | 269,790 | 1,348,950 | 2,697,900 | 0.00 | 0.00 | 0.00 |
| Certificate (extrapolated) | 1 | 5,599 | 1,400 | 1,400 | 14,000 | 70,000 | 140,000 | 0.00 | 0.00 | 0.00 |
| Certificate (extrapolated) | 5 | 24,530 | 6,133 | 6,133 | 61,330 | 306,650 | 613,300 | 9.61 | 10.17 | 10.17 |
| Certificate (extrapolated) | 20 | 95,495 | 23,874 | 23,874 | 238,740 | 1,193,700 | 2,387,400 | 11.51 | 12.10 | 12.10 |
| OP_CC | 1 | 5,599 | 1,400 | 1,400 | 14,000 | 70,000 | 140,000 | 0.00 | 0.00 | 0.00 |
| OP_CC | 5 | 6,531 | 1,633 | 1,633 | 16,330 | 81,650 | 163,300 | 75.94 | 80.33 | 80.00 |
| OP_CC | 20 | 10,026 | 2,507 | 2,507 | 25,070 | 125,350 | 250,700 | 90.71 | 95.39 | 95.00 |
| OP_CIV | 1 | 5,599 | 1,400 | 1,400 | 14,000 | 70,000 | 140,000 | 0.00 | 0.00 | 0.00 |
| OP_CIV | 5 | 7,335 | 1,834 | 1,834 | 18,340 | 91,700 | 183,400 | 72.97 | 77.19 | 80.00 |
| OP_CIV | 20 | 13,845 | 3,462 | 3,462 | 34,620 | 173,100 | 346,200 | 87.17 | 91.67 | 95.00 |
| Common leaf | 1 | 5,599 | 1,400 | 1,400 | 14,000 | 70,000 | 140,000 | 0.00 | 0.00 | 0.00 |
| Common leaf | 5 | 7,889 | 1,973 | 1,973 | 19,730 | 98,650 | 197,300 | 70.93 | 75.03 | 80.00 |
| Common leaf | 20 | 15,509 | 3,878 | 3,878 | 38,780 | 193,900 | 387,800 | 85.63 | 90.05 | 95.00 |
| Recovery | 1 | 5,631 | 1,408 | 1,408 | 14,080 | 70,400 | 140,800 | -0.57 | -0.62 | 0.00 |
| Recovery | 5 | 6,759 | 1,690 | 1,690 | 16,900 | 84,500 | 169,000 | 75.09 | 79.44 | 80.00 |
| Recovery | 20 | 10,989 | 2,748 | 2,748 | 27,480 | 137,400 | 274,800 | 89.82 | 94.45 | 95.00 |

**CHECKED under the stated assumptions — stateful, unused key (SF0).**

| Path | Inputs | WU | vB | 1 sat/vB | 10 sat/vB | 50 sat/vB | 100 sat/vB | Tx % | ΔWU/sig % | Sig % |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Independent | 1 | 1,016 | 254 | 254 | 2,540 | 12,700 | 25,400 | 0.00 | 0.00 | 0.00 |
| Independent | 5 | 4,224 | 1,056 | 1,056 | 10,560 | 52,800 | 105,600 | 0.00 | 0.00 | 0.00 |
| Independent | 20 | 16,254 | 4,064 | 4,064 | 40,640 | 203,200 | 406,400 | 0.00 | 0.00 | 0.00 |
| Repeated key | 1 | 1,016 | 254 | 254 | 2,540 | 12,700 | 25,400 | 0.00 | 0.00 | 0.00 |
| Repeated key | 5 | 4,384 | 1,096 | 1,096 | 10,960 | 54,800 | 109,600 | 0.00 | 0.00 | 0.00 |
| Repeated key | 20 | 19,310 | 4,828 | 4,828 | 48,280 | 241,400 | 482,800 | 0.00 | 0.00 | 0.00 |
| Certificate (N/A; fallback) | 1 | 1,016 | 254 | 254 | 2,540 | 12,700 | 25,400 | 0.00 | 0.00 | 0.00 |
| Certificate (N/A; fallback) | 5 | 4,384 | 1,096 | 1,096 | 10,960 | 54,800 | 109,600 | 0.00 | 0.00 | 0.00 |
| Certificate (N/A; fallback) | 20 | 19,310 | 4,828 | 4,828 | 48,280 | 241,400 | 482,800 | 0.00 | 0.00 | 0.00 |
| OP_CC | 1 | 1,016 | 254 | 254 | 2,540 | 12,700 | 25,400 | 0.00 | 0.00 | 0.00 |
| OP_CC | 5 | 1,948 | 487 | 487 | 4,870 | 24,350 | 48,700 | 55.57 | 84.00 | 81.10 |
| OP_CC | 20 | 5,443 | 1,361 | 1,361 | 13,610 | 68,050 | 136,100 | 71.81 | 98.94 | 96.09 |
| OP_CIV | 1 | 1,016 | 254 | 254 | 2,540 | 12,700 | 25,400 | 0.00 | 0.00 | 0.00 |
| OP_CIV | 5 | 2,752 | 688 | 688 | 6,880 | 34,400 | 68,800 | 34.85 | 53.72 | 80.00 |
| OP_CIV | 20 | 9,262 | 2,316 | 2,316 | 23,160 | 115,800 | 231,600 | 43.02 | 63.80 | 95.00 |
| Common leaf | 1 | 1,016 | 254 | 254 | 2,540 | 12,700 | 25,400 | 0.00 | 0.00 | 0.00 |
| Common leaf | 5 | 3,306 | 827 | 827 | 8,270 | 41,350 | 82,700 | 21.73 | 33.50 | 80.00 |
| Common leaf | 20 | 10,926 | 2,732 | 2,732 | 27,320 | 136,600 | 273,200 | 32.78 | 48.61 | 95.00 |
| Recovery | 1 | 1,048 | 262 | 262 | 2,620 | 13,100 | 26,200 | -3.15 | -5.84 | 0.00 |
| Recovery | 5 | 2,176 | 544 | 544 | 5,440 | 27,200 | 54,400 | 48.48 | 74.74 | 80.00 |
| Recovery | 20 | 6,406 | 1,602 | 1,602 | 16,020 | 80,100 | 160,200 | 60.59 | 89.85 | 95.00 |

**CHECKED under the stated assumptions — stateful, ten prior uses (SFk).**

| Path | Inputs | WU | vB | 1 sat/vB | 10 sat/vB | 50 sat/vB | 100 sat/vB | Tx % | ΔWU/sig % | Sig % |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Independent | 1 | 1,177 | 295 | 295 | 2,950 | 14,750 | 29,500 | 0.00 | 0.00 | 0.00 |
| Independent | 5 | 5,029 | 1,258 | 1,258 | 12,580 | 62,900 | 125,800 | 0.00 | 0.00 | 0.00 |
| Independent | 20 | 19,474 | 4,869 | 4,869 | 48,690 | 243,450 | 486,900 | 0.00 | 0.00 | 0.00 |
| Repeated key | 1 | 1,177 | 295 | 295 | 2,950 | 14,750 | 29,500 | 0.00 | 0.00 | 0.00 |
| Repeated key | 5 | 5,189 | 1,298 | 1,298 | 12,980 | 64,900 | 129,800 | 0.00 | 0.00 | 0.00 |
| Repeated key | 20 | 22,534 | 5,634 | 5,634 | 56,340 | 281,700 | 563,400 | 0.00 | 0.00 | 0.00 |
| Certificate (N/A; fallback) | 1 | 1,177 | 295 | 295 | 2,950 | 14,750 | 29,500 | 0.00 | 0.00 | 0.00 |
| Certificate (N/A; fallback) | 5 | 5,189 | 1,298 | 1,298 | 12,980 | 64,900 | 129,800 | 0.00 | 0.00 | 0.00 |
| Certificate (N/A; fallback) | 20 | 22,534 | 5,634 | 5,634 | 56,340 | 281,700 | 563,400 | 0.00 | 0.00 | 0.00 |
| OP_CC | 1 | 1,177 | 295 | 295 | 2,950 | 14,750 | 29,500 | 0.00 | 0.00 | 0.00 |
| OP_CC | 5 | 2,109 | 528 | 528 | 5,280 | 26,400 | 52,800 | 59.36 | 83.13 | 80.86 |
| OP_CC | 20 | 5,604 | 1,401 | 1,401 | 14,010 | 70,050 | 140,100 | 75.13 | 98.20 | 95.89 |
| OP_CIV | 1 | 1,177 | 295 | 295 | 2,950 | 14,750 | 29,500 | 0.00 | 0.00 | 0.00 |
| OP_CIV | 5 | 2,913 | 729 | 729 | 7,290 | 36,450 | 72,900 | 42.08 | 59.69 | 80.00 |
| OP_CIV | 20 | 9,423 | 2,356 | 2,356 | 23,560 | 117,800 | 235,600 | 51.61 | 70.88 | 95.00 |
| Common leaf | 1 | 1,177 | 295 | 295 | 2,950 | 14,750 | 29,500 | 0.00 | 0.00 | 0.00 |
| Common leaf | 5 | 3,467 | 867 | 867 | 8,670 | 43,350 | 86,700 | 31.06 | 44.06 | 80.00 |
| Common leaf | 20 | 11,087 | 2,772 | 2,772 | 27,720 | 138,600 | 277,200 | 43.07 | 59.15 | 95.00 |
| Recovery | 1 | 1,209 | 303 | 303 | 3,030 | 15,150 | 30,300 | -2.72 | -4.51 | 0.00 |
| Recovery | 5 | 2,337 | 585 | 585 | 5,850 | 29,250 | 58,500 | 53.53 | 75.94 | 80.00 |
| Recovery | 20 | 6,567 | 1,642 | 1,642 | 16,420 | 82,100 | 164,200 | 66.28 | 91.02 | 95.00 |

### Half targeted, rounded down

**CHECKED under the stated assumptions — draft stateless (SL5777).**

| Path | Inputs | WU | vB | 1 sat/vB | 10 sat/vB | 50 sat/vB | 100 sat/vB | Tx % | ΔWU/sig % | Sig % |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Independent | 1 | 6,245 | 1,562 | 1,562 | 15,620 | 78,100 | 156,200 | 0.00 | 0.00 | 0.00 |
| Independent | 5 | 30,369 | 7,593 | 7,593 | 75,930 | 379,650 | 759,300 | 0.00 | 0.00 | 0.00 |
| Independent | 20 | 120,834 | 30,209 | 30,209 | 302,090 | 1,510,450 | 3,020,900 | 0.00 | 0.00 | 0.00 |
| Certificate | 1 | 6,245 | 1,562 | 1,562 | 15,620 | 78,100 | 156,200 | 0.00 | 0.00 | 0.00 |
| Certificate | 5 | 29,676 | 7,419 | 7,419 | 74,190 | 370,950 | 741,900 | 2.28 | 2.40 | 2.40 |
| Certificate | 20 | 114,541 | 28,636 | 28,636 | 286,360 | 1,431,800 | 2,863,600 | 5.21 | 5.45 | 5.45 |
| OP_CC | 1 | 6,245 | 1,562 | 1,562 | 15,620 | 78,100 | 156,200 | 0.00 | 0.00 | 0.00 |
| OP_CC | 5 | 24,571 | 6,143 | 6,143 | 61,430 | 307,150 | 614,300 | 19.09 | 20.07 | 20.00 |
| OP_CC | 20 | 68,652 | 17,163 | 17,163 | 171,630 | 858,150 | 1,716,300 | 43.18 | 45.16 | 45.00 |
| OP_CIV | 1 | 6,245 | 1,562 | 1,562 | 15,620 | 78,100 | 156,200 | 0.00 | 0.00 | 0.00 |
| OP_CIV | 5 | 24,772 | 6,193 | 6,193 | 61,930 | 309,650 | 619,300 | 18.43 | 19.38 | 20.00 |
| OP_CIV | 20 | 70,461 | 17,616 | 17,616 | 176,160 | 880,800 | 1,761,600 | 41.69 | 43.60 | 45.00 |
| Common leaf | 1 | 6,245 | 1,562 | 1,562 | 15,620 | 78,100 | 156,200 | 0.00 | 0.00 | 0.00 |
| Common leaf | 5 | 25,104 | 6,276 | 6,276 | 62,760 | 313,800 | 627,600 | 17.34 | 18.23 | 20.00 |
| Common leaf | 20 | 71,385 | 17,847 | 17,847 | 178,470 | 892,350 | 1,784,700 | 40.92 | 42.80 | 45.00 |
| Recovery | 1 | 6,245 | 1,562 | 1,562 | 15,620 | 78,100 | 156,200 | 0.00 | 0.00 | 0.00 |
| Recovery | 5 | 24,652 | 6,163 | 6,163 | 61,630 | 308,150 | 616,300 | 18.83 | 19.79 | 20.00 |
| Recovery | 20 | 69,125 | 17,282 | 17,282 | 172,820 | 864,100 | 1,728,200 | 42.79 | 44.75 | 45.00 |

**CHECKED under the stated assumptions — mixed stateless (SL5131).**

| Path | Inputs | WU | vB | 1 sat/vB | 10 sat/vB | 50 sat/vB | 100 sat/vB | Tx % | ΔWU/sig % | Sig % |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Independent | 1 | 5,599 | 1,400 | 1,400 | 14,000 | 70,000 | 140,000 | 0.00 | 0.00 | 0.00 |
| Independent | 5 | 27,139 | 6,785 | 6,785 | 67,850 | 339,250 | 678,500 | 0.00 | 0.00 | 0.00 |
| Independent | 20 | 107,914 | 26,979 | 26,979 | 269,790 | 1,348,950 | 2,697,900 | 0.00 | 0.00 | 0.00 |
| Certificate (extrapolated) | 1 | 5,599 | 1,400 | 1,400 | 14,000 | 70,000 | 140,000 | 0.00 | 0.00 | 0.00 |
| Certificate (extrapolated) | 5 | 26,492 | 6,623 | 6,623 | 66,230 | 331,150 | 662,300 | 2.38 | 2.52 | 2.52 |
| Certificate (extrapolated) | 20 | 102,035 | 25,509 | 25,509 | 255,090 | 1,275,450 | 2,550,900 | 5.45 | 5.73 | 5.73 |
| OP_CC | 1 | 5,599 | 1,400 | 1,400 | 14,000 | 70,000 | 140,000 | 0.00 | 0.00 | 0.00 |
| OP_CC | 5 | 21,987 | 5,497 | 5,497 | 54,970 | 274,850 | 549,700 | 18.98 | 20.08 | 20.00 |
| OP_CC | 20 | 61,546 | 15,387 | 15,387 | 153,870 | 769,350 | 1,538,700 | 42.97 | 45.18 | 45.00 |
| OP_CIV | 1 | 5,599 | 1,400 | 1,400 | 14,000 | 70,000 | 140,000 | 0.00 | 0.00 | 0.00 |
| OP_CIV | 5 | 22,188 | 5,547 | 5,547 | 55,470 | 277,350 | 554,700 | 18.24 | 19.30 | 20.00 |
| OP_CIV | 20 | 63,355 | 15,839 | 15,839 | 158,390 | 791,950 | 1,583,900 | 41.29 | 43.42 | 45.00 |
| Common leaf | 1 | 5,599 | 1,400 | 1,400 | 14,000 | 70,000 | 140,000 | 0.00 | 0.00 | 0.00 |
| Common leaf | 5 | 22,520 | 5,630 | 5,630 | 56,300 | 281,500 | 563,000 | 17.02 | 18.00 | 20.00 |
| Common leaf | 20 | 64,279 | 16,070 | 16,070 | 160,700 | 803,500 | 1,607,000 | 40.43 | 42.52 | 45.00 |
| Recovery | 1 | 5,599 | 1,400 | 1,400 | 14,000 | 70,000 | 140,000 | 0.00 | 0.00 | 0.00 |
| Recovery | 5 | 22,068 | 5,517 | 5,517 | 55,170 | 275,850 | 551,700 | 18.69 | 19.77 | 20.00 |
| Recovery | 20 | 62,019 | 15,505 | 15,505 | 155,050 | 775,250 | 1,550,500 | 42.53 | 44.72 | 45.00 |

**CHECKED under the stated assumptions — stateful, unused key (SF0).**

| Path | Inputs | WU | vB | 1 sat/vB | 10 sat/vB | 50 sat/vB | 100 sat/vB | Tx % | ΔWU/sig % | Sig % |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Independent | 1 | 1,016 | 254 | 254 | 2,540 | 12,700 | 25,400 | 0.00 | 0.00 | 0.00 |
| Independent | 5 | 4,224 | 1,056 | 1,056 | 10,560 | 52,800 | 105,600 | 0.00 | 0.00 | 0.00 |
| Independent | 20 | 16,254 | 4,064 | 4,064 | 40,640 | 203,200 | 406,400 | 0.00 | 0.00 | 0.00 |
| Repeated key | 1 | 1,016 | 254 | 254 | 2,540 | 12,700 | 25,400 | 0.00 | 0.00 | 0.00 |
| Repeated key | 5 | 4,240 | 1,060 | 1,060 | 10,600 | 53,000 | 106,000 | 0.00 | 0.00 | 0.00 |
| Repeated key | 20 | 16,976 | 4,244 | 4,244 | 42,440 | 212,200 | 424,400 | 0.00 | 0.00 | 0.00 |
| Certificate (N/A; fallback) | 1 | 1,016 | 254 | 254 | 2,540 | 12,700 | 25,400 | 0.00 | 0.00 | 0.00 |
| Certificate (N/A; fallback) | 5 | 4,240 | 1,060 | 1,060 | 10,600 | 53,000 | 106,000 | 0.00 | 0.00 | 0.00 |
| Certificate (N/A; fallback) | 20 | 16,976 | 4,244 | 4,244 | 42,440 | 212,200 | 424,400 | 0.00 | 0.00 | 0.00 |
| OP_CC | 1 | 1,016 | 254 | 254 | 2,540 | 12,700 | 25,400 | 0.00 | 0.00 | 0.00 |
| OP_CC | 5 | 3,655 | 914 | 914 | 9,140 | 45,700 | 91,400 | 13.80 | 21.23 | 20.46 |
| OP_CC | 20 | 11,133 | 2,784 | 2,784 | 27,840 | 139,200 | 278,400 | 34.42 | 50.02 | 48.40 |
| OP_CIV | 1 | 1,016 | 254 | 254 | 2,540 | 12,700 | 25,400 | 0.00 | 0.00 | 0.00 |
| OP_CIV | 5 | 3,856 | 964 | 964 | 9,640 | 48,200 | 96,400 | 8.71 | 13.43 | 20.00 |
| OP_CIV | 20 | 12,942 | 3,236 | 3,236 | 32,360 | 161,800 | 323,600 | 20.38 | 30.22 | 45.00 |
| Common leaf | 1 | 1,016 | 254 | 254 | 2,540 | 12,700 | 25,400 | 0.00 | 0.00 | 0.00 |
| Common leaf | 5 | 4,188 | 1,047 | 1,047 | 10,470 | 52,350 | 104,700 | 0.85 | 1.31 | 20.00 |
| Common leaf | 20 | 13,866 | 3,467 | 3,467 | 34,670 | 173,350 | 346,700 | 14.69 | 21.79 | 45.00 |
| Recovery | 1 | 1,016 | 254 | 254 | 2,540 | 12,700 | 25,400 | 0.00 | 0.00 | 0.00 |
| Recovery | 5 | 3,736 | 934 | 934 | 9,340 | 46,700 | 93,400 | 11.55 | 17.81 | 20.00 |
| Recovery | 20 | 11,606 | 2,902 | 2,902 | 29,020 | 145,100 | 290,200 | 28.60 | 42.41 | 45.00 |

**CHECKED under the stated assumptions — stateful, ten prior uses (SFk).**

| Path | Inputs | WU | vB | 1 sat/vB | 10 sat/vB | 50 sat/vB | 100 sat/vB | Tx % | ΔWU/sig % | Sig % |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Independent | 1 | 1,177 | 295 | 295 | 2,950 | 14,750 | 29,500 | 0.00 | 0.00 | 0.00 |
| Independent | 5 | 5,029 | 1,258 | 1,258 | 12,580 | 62,900 | 125,800 | 0.00 | 0.00 | 0.00 |
| Independent | 20 | 19,474 | 4,869 | 4,869 | 48,690 | 243,450 | 486,900 | 0.00 | 0.00 | 0.00 |
| Repeated key | 1 | 1,177 | 295 | 295 | 2,950 | 14,750 | 29,500 | 0.00 | 0.00 | 0.00 |
| Repeated key | 5 | 5,045 | 1,262 | 1,262 | 12,620 | 63,100 | 126,200 | 0.00 | 0.00 | 0.00 |
| Repeated key | 20 | 20,198 | 5,050 | 5,050 | 50,500 | 252,500 | 505,000 | 0.00 | 0.00 | 0.00 |
| Certificate (N/A; fallback) | 1 | 1,177 | 295 | 295 | 2,950 | 14,750 | 29,500 | 0.00 | 0.00 | 0.00 |
| Certificate (N/A; fallback) | 5 | 5,045 | 1,262 | 1,262 | 12,620 | 63,100 | 126,200 | 0.00 | 0.00 | 0.00 |
| Certificate (N/A; fallback) | 20 | 20,198 | 5,050 | 5,050 | 50,500 | 252,500 | 505,000 | 0.00 | 0.00 | 0.00 |
| OP_CC | 1 | 1,177 | 295 | 295 | 2,950 | 14,750 | 29,500 | 0.00 | 0.00 | 0.00 |
| OP_CC | 5 | 4,299 | 1,075 | 1,075 | 10,750 | 53,750 | 107,500 | 14.79 | 20.95 | 20.36 |
| OP_CC | 20 | 12,904 | 3,226 | 3,226 | 32,260 | 161,300 | 322,600 | 36.11 | 48.94 | 47.67 |
| OP_CIV | 1 | 1,177 | 295 | 295 | 2,950 | 14,750 | 29,500 | 0.00 | 0.00 | 0.00 |
| OP_CIV | 5 | 4,500 | 1,125 | 1,125 | 11,250 | 56,250 | 112,500 | 10.52 | 14.92 | 20.00 |
| OP_CIV | 20 | 14,713 | 3,679 | 3,679 | 36,790 | 183,950 | 367,900 | 24.45 | 33.58 | 45.00 |
| Common leaf | 1 | 1,177 | 295 | 295 | 2,950 | 14,750 | 29,500 | 0.00 | 0.00 | 0.00 |
| Common leaf | 5 | 4,832 | 1,208 | 1,208 | 12,080 | 60,400 | 120,800 | 3.92 | 5.56 | 20.00 |
| Common leaf | 20 | 15,637 | 3,910 | 3,910 | 39,100 | 195,500 | 391,000 | 19.70 | 27.06 | 45.00 |
| Recovery | 1 | 1,177 | 295 | 295 | 2,950 | 14,750 | 29,500 | 0.00 | 0.00 | 0.00 |
| Recovery | 5 | 4,380 | 1,095 | 1,095 | 10,950 | 54,750 | 109,500 | 12.91 | 18.31 | 20.00 |
| Recovery | 20 | 13,377 | 3,345 | 3,345 | 33,450 | 167,250 | 334,500 | 31.31 | 43.00 | 45.00 |

## How long for the network to spend those outputs?

ESTIMATED premise — every modeled snapshot coin has first reached a P2MR output with a functioning SHRINCS fallback and, where applicable, the precommitted sharing paths. We retain original types **only** to select cohorts and partition holders. Every coin is moved exactly once into its owner’s one new output. This counts independent holder sweeps; there is no cross-wallet batching, and no later re-spending of a sweep output. It is not vnprc’s collaborative legacy-input migration, nor a prediction of who moves. Capacity is weight alone: no other bottleneck, block packing loss, block header, coinbase, fee bidding, orphan, or downtime allowance. Fractional full-block equivalents use unrounded WU, not sums of billed vB or a floor-payments-per-block calculation.

CITED — `vnprc/docs/assumptions.md` §§3–5 and `t3489.txt` post 1: 4,000,000 WU per block, 400,000 WU standard transaction ceiling (all modeled sweeps fit by weight), 144 blocks/day, original snapshot at block 978,959. Nonstandard, unknown-witness and anchor outputs excluded. “Visible” = P2PK + P2TR + bare multisig; address reuse can expose others. “All” includes lost, uneconomic and inactive coins. Coin counts do not identify owners. Within each source type independently, divide by m, make full m-input sweeps plus **one actual-size remainder** if needed, then sum across types. Full days = total WU / 576,000,000; at quarter capacity elapsed days = 4 × full days.

**CHECKED cohort sizes and participants** from the raw snapshot; participants are modeled, not counted wallets.

| Cohort | UTXOs | Participants m=1 | m=5 | m=20 |
| --- | --- | --- | --- | --- |
| all | 161,657,794 | 161,657,794 | 32,331,562 | 8,082,894 |
| visible | 54,744,340 | 54,744,340 | 10,948,870 | 2,737,219 |

**CHECKED days, m=1, all eligible** (ESTIMATED ownership and adoption). Each cell is **full capacity / 25% capacity**. Both eligibility levels are in `network.tsv`.

| Authorization | Signature | All: full / quarter days | Visible: full / quarter days |
| --- | --- | --- | --- |
| Independent | SL5777 | 1,752.70 / 7,010.78 | 593.54 / 2,374.16 |
| Independent | SL5131 | 1,571.39 / 6,285.57 | 532.14 / 2,128.57 |
| Independent | SF0 | 285.15 / 1,140.59 | 96.56 / 386.25 |
| Independent | SFk | 330.33 / 1,321.33 | 111.86 / 447.46 |
| Repeated key | SF0 | 285.15 / 1,140.59 | 96.56 / 386.25 |
| Repeated key | SFk | 330.33 / 1,321.33 | 111.86 / 447.46 |
| Certificate | SL5777 | 1,752.70 / 7,010.78 | 593.54 / 2,374.16 |
| Certificate | SL5131 | 1,571.39 / 6,285.57 | 532.14 / 2,128.57 |
| Certificate (N/A; fallback) | SF0 | 285.15 / 1,140.59 | 96.56 / 386.25 |
| Certificate (N/A; fallback) | SFk | 330.33 / 1,321.33 | 111.86 / 447.46 |
| OP_CC | SL5777 | 1,752.70 / 7,010.78 | 593.54 / 2,374.16 |
| OP_CC | SL5131 | 1,571.39 / 6,285.57 | 532.14 / 2,128.57 |
| OP_CC | SF0 | 285.15 / 1,140.59 | 96.56 / 386.25 |
| OP_CC | SFk | 330.33 / 1,321.33 | 111.86 / 447.46 |
| OP_CIV | SL5777 | 1,752.70 / 7,010.78 | 593.54 / 2,374.16 |
| OP_CIV | SL5131 | 1,571.39 / 6,285.57 | 532.14 / 2,128.57 |
| OP_CIV | SF0 | 285.15 / 1,140.59 | 96.56 / 386.25 |
| OP_CIV | SFk | 330.33 / 1,321.33 | 111.86 / 447.46 |
| Common leaf | SL5777 | 1,752.70 / 7,010.78 | 593.54 / 2,374.16 |
| Common leaf | SL5131 | 1,571.39 / 6,285.57 | 532.14 / 2,128.57 |
| Common leaf | SF0 | 285.15 / 1,140.59 | 96.56 / 386.25 |
| Common leaf | SFk | 330.33 / 1,321.33 | 111.86 / 447.46 |
| Recovery | SL5777 | 1,761.68 / 7,046.71 | 596.58 / 2,386.32 |
| Recovery | SL5131 | 1,580.37 / 6,321.49 | 535.18 / 2,140.73 |
| Recovery | SF0 | 294.13 / 1,176.51 | 99.60 / 398.42 |
| Recovery | SFk | 339.31 / 1,357.25 | 114.91 / 459.62 |

**CHECKED days, m=5, all eligible** (ESTIMATED ownership and adoption). Each cell is **full capacity / 25% capacity**. Both eligibility levels are in `network.tsv`.

| Authorization | Signature | All: full / quarter days | Visible: full / quarter days |
| --- | --- | --- | --- |
| Independent | SL5777 | 1,704.65 / 6,818.59 | 577.27 / 2,309.07 |
| Independent | SL5131 | 1,523.34 / 6,093.38 | 515.87 / 2,063.48 |
| Independent | SF0 | 237.10 / 948.39 | 80.29 / 321.17 |
| Independent | SFk | 282.28 / 1,129.13 | 95.59 / 382.37 |
| Repeated key | SF0 | 246.08 / 984.32 | 83.33 / 333.33 |
| Repeated key | SFk | 291.26 / 1,165.06 | 98.63 / 394.54 |
| Certificate | SL5777 | 1,547.87 / 6,191.49 | 524.18 / 2,096.71 |
| Certificate | SL5131 | 1,376.90 / 5,507.59 | 466.28 / 1,865.11 |
| Certificate (N/A; fallback) | SF0 | 246.08 / 984.32 | 83.33 / 333.33 |
| Certificate (N/A; fallback) | SFk | 291.26 / 1,165.06 | 98.63 / 394.54 |
| OP_CC | SL5777 | 402.85 / 1,611.41 | 136.42 / 545.69 |
| OP_CC | SL5131 | 366.59 / 1,466.37 | 124.14 / 496.58 |
| OP_CC | SF0 | 109.34 / 437.37 | 37.03 / 148.11 |
| OP_CC | SFk | 118.38 / 473.52 | 40.09 / 160.36 |
| OP_CIV | SL5777 | 447.98 / 1,791.93 | 151.71 / 606.83 |
| OP_CIV | SL5131 | 411.72 / 1,646.89 | 139.43 / 557.71 |
| OP_CIV | SF0 | 154.47 / 617.89 | 52.31 / 209.25 |
| OP_CIV | SFk | 163.51 / 654.04 | 55.37 / 221.49 |
| Common leaf | SL5777 | 479.08 / 1,916.32 | 162.24 / 648.95 |
| Common leaf | SL5131 | 442.82 / 1,771.28 | 149.96 / 599.83 |
| Common leaf | SF0 | 185.57 / 742.28 | 62.84 / 251.37 |
| Common leaf | SFk | 194.61 / 778.43 | 65.90 / 263.61 |
| Recovery | SL5777 | 415.65 / 1,662.61 | 140.76 / 563.03 |
| Recovery | SL5131 | 379.39 / 1,517.56 | 128.48 / 513.91 |
| Recovery | SF0 | 122.14 / 488.57 | 41.36 / 165.45 |
| Recovery | SFk | 131.18 / 524.71 | 44.42 / 177.69 |

**CHECKED days, m=20, all eligible** (ESTIMATED ownership and adoption). Each cell is **full capacity / 25% capacity**. Both eligibility levels are in `network.tsv`.

| Authorization | Signature | All: full / quarter days | Visible: full / quarter days |
| --- | --- | --- | --- |
| Independent | SL5777 | 1,695.64 / 6,782.55 | 574.22 / 2,296.87 |
| Independent | SL5131 | 1,514.34 / 6,057.34 | 512.82 / 2,051.28 |
| Independent | SF0 | 228.09 / 912.36 | 77.24 / 308.96 |
| Independent | SFk | 273.27 / 1,093.10 | 92.54 / 370.17 |
| Repeated key | SF0 | 270.97 / 1,083.89 | 91.76 / 367.05 |
| Repeated key | SFk | 316.21 / 1,264.86 | 107.08 / 428.34 |
| Certificate | SL5777 | 1,509.10 / 6,036.40 | 511.05 / 2,044.19 |
| Certificate | SL5131 | 1,340.06 / 5,360.25 | 453.80 / 1,815.21 |
| Certificate (N/A; fallback) | SF0 | 270.97 / 1,083.89 | 91.76 / 367.05 |
| Certificate (N/A; fallback) | SFk | 316.21 / 1,264.86 | 107.08 / 428.34 |
| OP_CC | SL5777 | 149.76 / 599.03 | 50.71 / 202.86 |
| OP_CC | SL5131 | 140.69 / 562.77 | 47.64 / 190.58 |
| OP_CC | SF0 | 76.38 / 305.52 | 25.87 / 103.46 |
| OP_CC | SFk | 78.64 / 314.56 | 26.63 / 106.52 |
| OP_CIV | SL5777 | 203.35 / 813.40 | 68.86 / 275.45 |
| OP_CIV | SL5131 | 194.28 / 777.14 | 65.79 / 263.17 |
| OP_CIV | SF0 | 129.97 / 519.89 | 44.01 / 176.06 |
| OP_CIV | SFk | 132.23 / 528.92 | 44.78 / 179.12 |
| Common leaf | SL5777 | 226.70 / 906.80 | 76.77 / 307.08 |
| Common leaf | SL5131 | 217.63 / 870.54 | 73.70 / 294.80 |
| Common leaf | SF0 | 153.32 / 613.29 | 51.92 / 207.69 |
| Common leaf | SFk | 155.58 / 622.33 | 52.69 / 210.75 |
| Recovery | SL5777 | 163.27 / 653.09 | 55.29 / 221.16 |
| Recovery | SL5131 | 154.21 / 616.83 | 52.22 / 208.88 |
| Recovery | SF0 | 89.89 / 359.58 | 30.44 / 121.77 |
| Recovery | SFk | 92.15 / 368.61 | 31.21 / 124.83 |

## The deadline if commitments can precede spending

The network tables above start **after** the tripwire. Vnprc instead counts what has to confirm **before** a deadline while old keys still work: the direct collaborative batch spends every legacy input into one destination per participant; a covenant batch spends the same inputs into one shared root and postpones a fanout. Commit–reveal can defer the inputs themselves. Do not add the two phases as if all three mechanisms execute in sequence; for example PQOP can recover an original legacy UTXO directly. Nor does publishing a hash establish control in a design that never committed an authorization.

CITED — `t2419.txt` post 1 allows a multi-year window, an opening to PQ public key/signature material, and potentially redundant commitments; post 2 asks how to prove age. `t2467.txt` post 1 instead proposes an unrelated QR-funded OP_RETURN assertion, a HASH160 lookup prefix plus SIGHASH_ALL digest, an earliest-valid rule, a suggested 100-block wait and about a month’s expiry. It is voluntary if there is no anchor, **not an indefinite right to reveal after a global deadline**. `t3306.txt` post 1 §§2–6 uses a salted, historically **signed** per-outpoint delegation, suggests an OpenTimestamps-like aggregate, permits an illustrative 180-day campaign, requires a confirmed anchor on the recognized chain by the cutoff and allows indefinite recovery. Its current legacy authorization, historical evidence and current PQ authorization are distinct. Post 3 reiterates outpoint binding. One proof for a wallet must never accidentally authorize an unregistered coin.

ESTIMATED common accounting experiment — one opaque 32-byte root per active aggregator per occupied block, one aggregator, 180 × 144 block slots, balanced load. For C submitted leaves, R=min(C, A × blocks) anchors, h=ceil(log2 ceil(C/R)) for a padded outer path. Normally C=P (participants): each wallet commits its complete migration or a local Merkle root. For PQOP that local root must bind **one signed record per outpoint**; alternatively submit U individual leaves. For Rubin, allow q×P independent alternatives, q=1 here. A local subroot or aggregation is a modeled extension where the thread did not specify it. Opaque aggregate inclusion alone cannot enforce jsalser’s searchable earliest-claim rule; data availability, an index or other consensus mechanism would be needed. The literal individually searchable anchors are costed separately.

CHECKED pricing: just the 32 root bytes are 128 WU; a marginal tagged-by-opcode-only OP_RETURN output is 8+1+(1+1+32)=43 stripped B or 172 WU. No app tag or input fee overhead is included in that piggyback column. A separate funded transaction with one modeled draft SHRINCS input and one P2MR change output costs 6,417 WU with that OP_RETURN. The literal assertion example assumes eight packed hex digits of HASH160 in addition to its 32-byte digest (parameter `prefix_hex`); it is a 47 B output. For per-input SIGHASH_ALL semantics one digest per signature may be needed: the TSV prices both a wallet/transaction hash and one digest per outpoint. The alternative QR funding input is unrelated to the protected coin. Neither collaborator batching of legacy spends nor piggybacked roots guarantee free funding.

**CHECKED emergency-window block use**; main columns are equivalent full days, using vnprc’s re-run representative shape for direct and covenant. For the other columns entries are **marginal OP_RETURN / separate funded transaction**. Multiply by four for days at 25% capacity; `phase1.tsv` also gives WU, number of records, raw payload, funded totals and share of the window. These are three different carrier budgets, not three costs to sum.

| Cohort | m | Direct days | Covenant days | Aggregated | Unaggregated 32 B/wallet | Literal wallet assertion |
| --- | --- | --- | --- | --- | --- | --- |
| all | 1 | 149.28 | 101.04 | 0.00774 / 0.28876 | 48.27281 / 1,800.96886 | 52.76331 / 1,805.45936 |
| all | 5 | 110.65 | 101.04 | 0.00774 / 0.28876 | 9.65456 / 360.19381 | 10.55266 / 361.09191 |
| all | 20 | 103.41 | 101.04 | 0.00774 / 0.28876 | 2.41364 / 90.04849 | 2.63817 / 90.27302 |
| visible | 1 | 40.43 | 24.09 | 0.00774 / 0.28876 | 16.34727 / 609.88616 | 17.86794 / 611.40684 |
| visible | 5 | 27.35 | 24.09 | 0.00774 / 0.28876 | 3.26945 / 121.97725 | 3.57359 / 122.28139 |
| visible | 20 | 24.89 | 24.09 | 0.00774 / 0.28876 | 0.81736 / 30.49433 | 0.89340 / 30.57036 |

**CHECKED aggregator sensitivity, all-set m=5**; ESTIMATED even arrivals, candidate windows. Equivalent days measure space, not how quickly users obtain an anchor in a fixed-length campaign.

| Schedule | On-chain roots | Root payload B | Marginal WU | Marginal days | Funded days | Outer height |
| --- | --- | --- | --- | --- | --- | --- |
| Wallet roots; A=1, days=180 | 25,920 | 829,440 | 4,458,240 | 0.007740 | 0.288765 | 11 |
| Wallet roots; A=10, days=180 | 259,200 | 8,294,400 | 44,582,400 | 0.077400 | 2.887650 | 7 |
| Per-outpoint PQOP leaves; A=1, days=180 | 25,920 | 829,440 | 4,458,240 | 0.007740 | 0.288765 | 13 |
| Wallet roots, rolling month; A=1, days=30 | 4,320 | 138,240 | 743,040 | 0.001290 | 0.048128 | 13 |

DERIVED — the reference schedule has 25,920 roots. Counting *only* their payload would give 3,317,760 WU = 0.005760 days, versus 0.007740 including the outputs. Ten active aggregators per block multiply the on-chain cost by ten while shortening each proof. With no aggregation, putting one 32-byte record per **outpoint** on chain costs 48.27 full days marginal (1,800.97 funded); one per participant scales with P instead. For jsalser, an example 100-block maturity in a 30-day rolling life leaves roughly 4,220 blocks from maturity to expiry; commitments meant to be mature *at* a deadline must be placed early. A single 180-day registration campaign does not override that expiry.

### What the later reveal adds

**ESTIMATED per input**, not consensus sizes. The following separations matter: (a) the authorization already present in the ordinary transaction of that design, (b) extra delegation/opening material, and (c) proof of historical inclusion. `reveals.tsv` gives all components, for both cohorts, all holder sizes, individual/aggregated records, and alternative signatures. “Extra” below is B in one hypothetical length-prefixed witness extension; if nonempty add CompactSize(payload) bytes once, no stack-count-width change. A legacy input would need an agreed proof carrier (and possibly a 2-WU transaction marker/flag if it becomes SegWit); legacy scriptSig bytes are not automatically discounted. Payload lengths are not vbytes.

- **Age, with a recognized-chain root index.** ESTIMATED packed format: three u32s (height, tx index, output number) = 12 B, plus a binary outer path of 32h sibling bytes and ceil(h/8) direction bytes. For an individual PQOP record folded into its wallet root, add the same formula at w=ceil(log2 m); on a flat per-outpoint tree w=0 but h is larger. The ordered-path/locator encoding is ours; CITED `t3306.txt` post 1 §§3–4 specifies aggregate inclusion before the cutoff, not a proof format. A direct indexed assertion can have no explicit age bytes if validators already find its earliest anchor by digest, as in `t2467.txt` post 1. An opaque root alone does not supply a path.
- **Age, without a separate root index.** ESTIMATED example: add the stripped anchoring transaction (137 B with a root output and change) to recompute its txid, plus a txid-to-block Merkle branch (11 siblings × 32 B, illustrative 2,048-leaf block; directions from the locator’s transaction index). The node already knows the header and verifies active-chain membership/height. An optional 80-byte header does not by itself prove best-chain ancestry. Actual anchors, tree shape, OTS operation records, header availability and pruning can change this cost. Block lookup from full history is another data/CPU trade. There is **no finite protocol-specified upper proof size** here.
- **Rubin.** CITED `t2419.txt` posts 1–2. The revealed PQ key and signature plus the transaction open the commitment in the minimal reading. If they already authorize the spending transaction, do not count them twice. ESTIMATED SHRINCS authorization payload is 48+S+1 B, before script/witness wrapping; an additional detached opening/delegation has an unspecified size D (default zero), not a mandated legacy signature. One uncompressed textbook Lamport-256 illustration uses 2×256×32 public-key bytes and 256×32 signature bytes; the post offers Lamport only as an example. Both openings still need age evidence. Redundant commitments need not all be opened. Neither an unsigned registration nor a timestamp alone establishes historical control; the authorization and binding rule remain design work.
- **jsalser.** CITED `t2467.txt` post 1: expose the migration preimage, old ECDSA pubkey and signature; lock the destination/fee with ALL. ESTIMATED representative P2PKH uses a 33-byte compressed pubkey + 72-byte signature including its flag (CITED `vnprc/docs/assumptions.md` §5). The revealed transaction itself supplies the preimage and ordinary unlocking script. Additional detached delegation: zero on this reading. A node that already indexes the direct assertion can check maturity/expiry with zero additional input payload; the aggregate adaptation instead needs the opening path. A QR **destination** does not require a fresh PQ spending signature in this legacy move. This does not rescue an exposed key already compromised before anchoring.
- **PQOP.** CITED `t3306.txt` post 1 §§2, 5, 6, 8: the old key historically signs an outpoint, original conditions and amount, PQ policy, domain/chain and salt; the signed record is committed. Recovery needs legacy authorization *now*, the historical signature and a current PQ authorization binding this spend. ESTIMATED P2PKH example above the ordinary **legacy** transaction: historic signature 72 B, salt 32 B (source’s 256 bits), current recovery policy = one 48-byte SHRINCS key, fresh signature S+1 B. Recover version, genesis, outpoint, prior script/value and legacy pubkey from context; reuse the historical policy as the current key, not two copies. A literal explicit-record variant adds version 1 + genesis 32 + outpoint 36 + length-prefixed 25-byte P2PKH script 26 + amount 8 + legacy pubkey 33 = 136 B. Fixed-width/context parsers are illustrative, not a PQOP wire standard. The existing current P2PKH authorization is additional to the historical signature; if comparing with an **already doubly authorized** transaction, only historical record, salt, age and framing are extra. Original scripts, thresholds or other policies can be larger. The legacy signature, key and original-script lengths are parameters (CITED vnprc §5 observes 70–72 B signatures; ESTIMATED changing 72 to 70 subtracts two bytes from the historical opening). Per-outpoint history must hold even if a wallet subroot is used. Optional PQ-secure zero knowledge has no specified proof size: the TSV leaves it unpriced by default. With `zk_bytes=Z`, an example replacing historical and age evidence costs F(12+48+S+1+Z) extra above the current legacy spend, conditional on the proof verifying the same predicates and binding authenticated public inputs. The threads do not establish such a verifier.

**ESTIMATED reveal budgets, CHECKED arithmetic** — full five-input wallet, all-set, draft stateless when relevant. The indexed and transaction-proof columns use the common aggregator schedule. These are *extra bytes above the specified ordinary spend*; the ordinary key/signature payload is shown separately and excludes script wrapping.

| Design / signature | Ordinary auth B | Extra before age/framing B | Age B indexed / tx proof | Extra B/input indexed / tx proof | Direct index extra B/input |
| --- | --- | --- | --- | --- | --- |
| Rubin-SHRINCS SL5777 | 5,826 | 0 | 366 / 855 | 369 / 858 | 13 |
| Rubin-Lamport Lamport256 | 24,576 | 0 | 366 / 855 | 369 / 858 | 13 |
| jsalser legacy | 105 | 0 | 366 / 855 | 369 / 858 | 0 |
| PQOP SL5777 | 105 | 5,930 | 463 / 952 | 6,396 / 6,885 | 6,042 |
| PQOP-explicit SL5777 | 105 | 6,066 | 463 / 952 | 6,532 / 7,021 | 6,178 |
| PQOP SF0 | 105 | 701 | 463 / 952 | 1,167 / 1,656 | 813 |

DERIVED — on an **already authorized** PQOP recovery transaction, the historical delegation alone contributes 104 unframed bytes (historic signature and salt). Delegation **plus age**, sent as its own framed witness item, adds **570 / 1,059 B/input** with the root index / tx proof. This isolates the two costs even when a different baseline already pays the current PQ and legacy signatures. Neither signature by itself dates the delegation.

DERIVED — with m=5 the wallet root path in this cohort is 11 levels; an individual historical record adds 3 wallet levels. A flat PQOP aggregate instead has 13 outer levels, no inner path, and 6,363 extra B/input in the indexed example. If one *wallet-wide* proof can be referenced once per transaction, the 369-byte indexed packet amortizes to 73.8 B/input before any reference bytes. Otherwise repeat the packet. Never divide the per-outpoint historical authorization by m. An index, aggregators, retained openings, timely publication/reorg margin and a future enforcing rule are substantive assumptions. These space estimates say nothing about theft resistance of an unspecified commitment scheme.

## Reproduction and scope

`model.py` exposes the parameter choices; `parameters.json` records this run. `results.tsv` includes both eligibility levels and all feerates; `network.tsv` sums unrounded WU. `phase1.tsv` separates raw payload, marginal outputs and fully funded anchors; `reveals.tsv` separates current authorization, opening and age. See `RUNS.md` for commands and `verify.py` for the independent byte comparisons. This is size accounting for proposed rules, not signing software, a consensus implementation, a fee forecast, or evidence that a particular holder is economically able to move.
