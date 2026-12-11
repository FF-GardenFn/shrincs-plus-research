# Stateless signature size at shorter key lifetimes

**Question.** Could a budget of 2^20 signatures per key halve the block space needed for the stateless
fallback, with a 2^40 option for keys that need it? That was the suggestion in
[a reply in the forum topic (Delving Bitcoin topic 3454, post 3)](https://delvingbitcoin.org/t/3454/3).

**Result (PAPER).** Half the draft's 5,777 signature bytes, rounded down, is **2,888 bytes**. At
2^20 signatures per key, neither searched family reaches that size at either reuse floor, even
with eight times the work allowance and unconstrained verification. At the draft's costs, mixed
layers reach **3,527 bytes** at the 128-bit reuse floor, or **3,607** at the
draft's floor. Allowing twice the signing work and stateless key generation gives **3,397 bytes** at
either floor, 41.2% below the draft. With verification held to the draft's limits, the best mixed
reuse exponents at or below 2,888 bytes are 93.6 and 106.2 bits at those two work allowances.

## Smallest signatures

Stock keeps the draft's checksummed one-time signatures, one radix across layers and ordinary FORS,
but allows the layer heights to vary. The [mixed family](../../mixed-layers/) also allows different
chain formats at each layer, fixed-sum chains and a message filter.

Rule (i) holds five costs to the 2^40 draft's limits: average and maximum verification, mean and
99th-percentile signing, and stateless key generation. Rule (ii) doubles the last three allowances.
Each cell gives signature bytes at two floors for the FORS reuse exponent: **128 bits / the draft's
130.237718 bits** (rounded here). Both also require the probability of exhausting a counter or
filter over the key's lifetime to be at most 2^-128.

| Signatures per key | Stock (i) | Mixed (i) | Stock (ii) | Mixed (ii) |
|---|---:|---:|---:|---:|
| 2^20 | 3,937 / 4,001 | 3,527 / 3,607 | 3,793 / 3,793 | 3,397 / 3,397 |
| 2^25 | 4,241 / 4,401 | 3,847 / 3,911 | 4,097 / 4,113 | 3,671 / 3,703 |
| 2^30 | 4,993 / 5,057 | 4,249 / 4,313 | 4,465 / 4,545 | 4,039 / 4,071 |
| 2^35 | 5,297 / 5,345 | 4,697 / 4,745 | 5,137 / 5,137 | 4,313 / 4,393 |
| 2^40 | 5,777 / 5,777 | 5,115 / 5,131 | 5,521 / 5,537 | 4,777 / 4,809 |

## What halving would take

The [follow-up](halving/REPORT.md) compares four verification rules at 2^20 signatures per key.
Each column caps mean signing work, its 99th percentile and stateless key generation at that
multiple of the draft's costs. Each cell gives the smallest mixed signature in bytes at the
**128-bit reuse floor / draft reuse floor**.

| Verification rule | 1× | 2× | 4× | 8× |
|---|---:|---:|---:|---:|
| V0: draft limits | 3,527 / 3,607 | 3,397 / 3,397 | 3,205 / 3,221 | 3,061 / 3,077 |
| V1: block parity | 3,591 / 3,671 | 3,397 / 3,397 | 3,205 / 3,253 | 3,061 / 3,141 |
| V2: witness-paid | 3,431 / 3,495 | 3,287 / 3,333 | 3,189 / 3,205 | 3,029 / 3,077 |
| VU: unconstrained | 3,431 / 3,495 | 3,287 / 3,333 | 3,153 / 3,187 | 3,029 / 3,077 |

No cell reaches 2,888 bytes. With eight times the work allowance, witness-paid and unconstrained
verification both reach **3,029 bytes** at the 128-bit floor and **3,077 bytes** with the draft's
margin. At or below 2,888 bytes, the best [reuse exponent](halving/constraints.tsv) is **120.67 bits**,
even with unconstrained verification and eight times the work allowance.

The 3,029-byte design averages **9,458,576 SHA-256 compressions** to sign, **5.54 times** the
draft's mean. Scaling the [1.93 s draft measurement](../signing-frontier/README.md) linearly by
that ratio gives an estimated **10.7 s** per signature on a Raspberry Pi Zero 2 W. Verification
takes **2,123 compressions**. The search covers families with 16-byte nodes and FORS. It does not
cover constructions outside them, such as other few-time schemes or designs with shorter nodes.

## If a 2^20 key keeps signing

Each row keeps the parameters selected at 2^20 and changes only the number of signatures made.
Entries are reuse exponents in bits, rounded to three decimals; higher is better. At twice the
budget every row falls below its chosen floor. One still clears 128 bits; at four times the budget
none do. Every use of the key counts, including signatures never broadcast and those made by
concurrent or restored copies.

| Family | Rule | Floor | At 2^20 | 2× budget | 4× | 32× | 1,024× | At 2^40 |
|---|---|---|---:|---:|---:|---:|---:|---:|
| Stock | (i) | 128 | 129.476 | 127.396 | 125.058 | 115.784 | 87.469 | 5.954 |
| Stock | (i) | Draft | 130.238 | 127.709 | 124.830 | 113.181 | 78.295 | 0.267 |
| Stock | (ii) | 128 | 133.178 | 127.928 | 121.819 | 98.268 | 50.164 | 0.000 |
| Stock | (ii) | Draft | 133.178 | 127.928 | 121.819 | 98.268 | 50.164 | 0.000 |
| Mixed | (i) | 128 | 128.424 | 126.284 | 123.849 | 113.986 | 84.897 | 15.678 |
| Mixed | (i) | Draft | 131.058 | 128.400 | 125.340 | 112.786 | 77.303 | 15.004 |
| Mixed | (ii) | 128 | 128.782 | 123.147 | 116.693 | 93.261 | 49.380 | 13.000 |
| Mixed | (ii) | Draft | 130.782 | 125.147 | 118.693 | 95.261 | 51.380 | 15.000 |

## What fits in a Bitcoin block

For the [signing study's](../signing-frontier/) one-input, two-output payment through a depth-one
P2MR script path, add 90 witness bytes and 550 other weight units (WU) to the signature size. A
P2TR key-path payment of the same shape weighs 616 WU. The last column counts whole payments in
4,000,000 WU, with no reserve for coinbase or other overhead.

| Key and cost rule | Signature bytes | Payment WU | × P2TR | Payments per block |
|---|---:|---:|---:|---:|
| Draft, 2^40 | 5,777 | 6,417 | 10.42 | 623 |
| Mixed, 2^40 (i), 128 floor | 5,115 | 5,755 | 9.34 | 695 |
| Mixed, 2^40 (i), draft floor | 5,131 | 5,771 | 9.37 | 693 |
| Stock, 2^20 (i), 128 floor | 3,937 | 4,577 | 7.43 | 873 |
| Stock, 2^20 (i), draft floor | 4,001 | 4,641 | 7.53 | 861 |
| Stock, 2^20 (ii), both floors | 3,793 | 4,433 | 7.20 | 902 |
| Mixed, 2^20 (i), 128 floor | 3,527 | 4,167 | 6.76 | 959 |
| Mixed, 2^20 (i), draft floor | 3,607 | 4,247 | 6.89 | 941 |
| Mixed, 2^20 (ii), both floors | 3,397 | 4,037 | 6.55 | 990 |

Halving the whole draft payment would require a signature of at most 2,568 bytes.
[results.tsv](results.tsv) gives the conversions and verification work for all 40 main rows.

## How it was checked

At 2^40, [the regression](checks.py) reproduces the draft and both published mixed rows on every
cost and margin. At each mixed floor the search finds the published size and rules out one byte
less. [verify.py](verify.py) regenerates eight files in memory and compares their bytes. It checks
the reuse values against the independent [closed form](../../shared-certificate/adaptive-grouping/closed-form/check.py)
and checks the signing percentile on both sides of the integer cutoff. A separate calculation with
the [published cost model](../../mixed-layers/model.py) also matches the eight mixed rows at 2^20 and
2^30. [RUNS.md](RUNS.md) gives the repository-root commands, interpreter and expected hashes.

## What is not established

These are minima of the searched families, with total tree heights 1 to 79 and 1 to 22 layers.
The primary comparisons hold verification to the draft's limits throughout. Work is counted in
SHA-256 compressions. Reuse is one term of a classical accounting with independent uniform routes.
Neither the search nor the cost checks prove security, establish a universal size bound, measure
device time or make a claim about quantum security. The shorter rows in [sensitivity.tsv](sensitivity.tsv)
are examples after a limit is relaxed, not minima under that change. [REPORT.md](REPORT.md) gives
the search bounds, the checksummed controls and the [half-size results](half-wire.tsv).

## Below 2^20

[`small-budgets/`](small-budgets/) runs the same solver down to 2^11 signatures per key, after
[a later reply (post 5)](https://delvingbitcoin.org/t/3454/5). With twice the signing work, half of the draft's
size is reached at about 2^11 to 2^12 signatures per key (2,885 bytes); at the draft's own costs the smallest is
2,901 bytes at 2^11. The folder also states what the stateful part costs the stateless path in the draft: one
tag byte in the signature and 16 bytes in the public key.
