# Keys and scripts already published at block 978,959

**Question.** [seed-cat](https://delvingbitcoin.org/t/676-byte-knowledge-asymmetry-utxo-rescue-and-stateless-lattice-pq-mpc-for-legacy-supply-migration/3116/2) asked how much predates BIP 32.
[duncan0k](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2) had counted how much was already public, without a split by age.
We measured the year a script was first paid, the year each unspent output was created and the first
block that showed a matching key or script. Those dates can occur in different orders.

**Result.** At block **978,959**, 7,189,753.43 BTC (35.73% of unspent value) had a visible key by
type or a matching publication on Bitcoin under the rules below. The scale agrees with the
[earlier counts](../earlier-measurements/). The two splits we add are the order of payment and
publication across the unspent set, and first payment year for both matched and unmatched scripts.

Of the 5,285,389.29 BTC in matched hash outputs, **4,591,335.08 BTC** arrived in a later block than the first
publication. Scripts first paid through 2011 account for **115,447.48 BTC** of this matched value.
P2PK outputs created through 2011 add **1,690,600.40 BTC**. These are dates on the chain.
They do not identify a derivation, a backup, a person or a decision to migrate.

[Publication rule](#the-publication-rule) | [Payment order](#payment-before-or-after-publication) |
[Script age](#the-age-of-the-script-and-of-the-coin) | [P2PK](#p2pk) |
[Coins per script](#coins-per-script) | [Comparison](#comparison-with-earlier-measurements) |
[Commands](#repeating-the-pass) | [Files](#checks-and-files)

**Check the figures.** From this folder the following commands need only the files here.

```sh
python3 -I -B crosscheck.py
python3 -I -B extra_totals.py
python3 -I -B verify_readme.py
python3 -I -B check/offline.py
python3 -I -B check/queries.py
python3 -I -B check/check.py census/census.py --constructed
```

The [full pass](#repeating-the-pass) needs an unpruned archive and a snapshot.
[RUNS.md](RUNS.md) records the order, elapsed times and printed counts.

## What we counted

A coin is one unspent transaction output at the base block. Value means the sum of these outputs,
including coinbase outputs. The denominator throughout the first table is **2,012,151,984,183,232 satoshis**.
We round each BTC amount independently to two decimals unless the source gives less precision. We count each
coin once even when several publications match.

| Unspent at the base block | Outputs | Satoshis | BTC | Share of BTC |
|---|---|---|---|---|
| Visible by type | 54,744,340 | 190,436,413,351,524 | 1,904,364.13 | 9.46% |
| Hashed, match | 43,967,636 | 528,538,929,162,493 | 5,285,389.29 | 26.27% |
| Hashed, no match | 62,945,818 | 1,292,913,907,218,918 | 12,929,139.07 | 64.26% |
| Other | 246,663 | 262,734,450,297 | 2,627.34 | 0.01% |
| All | 161,904,457 | 2,012,151,984,183,232 | 20,121,519.84 | 100.00% |
| Of which exposed | 98,711,976 | 718,975,342,514,017 | 7,189,753.43 | 35.73% |

The first check compares [our type table](tables/by-type.csv) with
[Written in Bitcoin](https://github.com/SpdVpr/written-in-bitcoin-data) at the same block.
All rows agree in both integer columns. The public exposure column uses type only.

| Class | Outputs | Satoshis | BTC |
|---|---|---|---|
| P2WPKH | 49,694,066 | 835,181,225,829,863 | 8,351,812.26 |
| P2PKH | 43,009,533 | 446,040,918,713,349 | 4,460,409.19 |
| P2SH | 11,382,430 | 364,677,038,950,002 | 3,646,770.39 |
| P2WSH | 2,827,425 | 175,553,652,888,197 | 1,755,536.53 |
| P2PK | 44,331 | 170,286,879,102,067 | 1,702,868.79 |
| P2TR | 52,258,901 | 20,143,705,107,750 | 201,437.05 |
| NONSTANDARD | 148,493 | 262,680,015,440 | 2,626.80 |
| MULTISIG | 2,441,108 | 5,829,141,707 | 58.29 |
| WITNESS_UNKNOWN | 98,170 | 54,434,857 | 0.54 |
| P2A | 0 | 0 | 0.00 |

Excluding nonstandard, unknown witness and anchor (P2A) removes 246,663 outputs. This gives
**161,657,794** outputs, of which **54,744,340** are visible by type, reproducing the rounded counts in
[vnprc's study](https://delvingbitcoin.org/t/covenants-can-smooth-a-pq-migration-but-cannot-make-it-cheap/3489/1).

## The publication rule

- **Visible in the output.** Count P2PK, P2TR and bare multisig by type. In Taproot the output point is
  visible regardless of how the internal key was obtained. Other unclassified outputs stay separate.
- **Targets.** For P2PKH and P2WPKH the target is HASH160 of a serialized key. For P2SH it is HASH160 of
  a redeem script and for P2WSH it is SHA-256 of a witness script. HASH160 applies RIPEMD-160 to SHA-256.
  The script class and the full 20 or 32 bytes must agree. A prefix hit only saves work.
- **History.** Follow the base hash back to genesis. Include the base block. Count each selected block
  once, including outputs later spent. Record the lowest payment height and the lowest publication height
  for each target. A publication can precede the first payment. A later payment to the same script shares
  that history. Repeated payments alone do not publish a key.
- **Keys.** Read each complete push in a non-coinbase scriptSig, every witness item, bare P2PK and
  each key in bare multisig. Accept 33 bytes starting with 02 or 03, or 65 starting with 04, 06 or 07
  (hex). Try the bytes as given. For a 65-byte string also try compressed, uncompressed and hybrid
  encodings of those coordinates with the parity of y. We do not expand compressed keys or try the
  opposite point. For each encoding test both key-hash classes and the P2SH hash of the corresponding
  version-zero key-hash program.
- **Scripts.** Test the final push of scriptSig for P2SH and the last witness item for P2WSH, also
  testing the P2SH wrapper of that witness program. With at least two witness items and a last one
  starting with hex 50, use the preceding item as the script candidate. Check complete key pushes
  inside either candidate, including nonstandard scripts. A malformed final push cannot supply a
  redeem script. Earlier complete key pushes still count.
- **Kind and time.** Label a matched key by the encoding that matched. Label a script as a wrapped
  witness program, a recognized multisig with threshold, key count and compression, or other.
  On a tie at the first height use the lowest kind number in [state.py](census/btcensus/state.py).
  Compare heights for order, leaving equal heights separate. Read calendar years in UTC from the block
  headers at those heights. Header times need not increase.

**Where the publication occurred.** The scan infers a spend from the same script from input shape.
The following rules choose at most one such candidate per input.

| What the input contains | Own candidate |
|---|---|
| Last scriptSig push is a key, no witness | P2PKH of exactly that serialization |
| Other final scriptSig push | P2SH of the pushed bytes, including a pushed witness program |
| Empty scriptSig, two witness items ending in a key | P2WPKH of that serialization |
| Empty scriptSig, other nonempty witness | P2WSH of the script candidate above |

Other matches include keys in scripts, bare outputs, re-encodings and matches through another class.
The scan retains both flags. Any own match takes precedence in the CSV route column, even if it came
later. The route is an inference because we did not look up each previous output. An input spending a
different script can have the same shape. The coin in the snapshot is still unspent.

**Limits.** These rules check byte shapes. They do not validate every point, execute a script or establish
that a spend is possible. A script can conceal keys or require several signatures. We do not interpret
Taproot x-only keys, control blocks or leaves to find further matches. The generic witness rules still
run. A key can be constructed by a program or published in an unchecked position. Mempool transactions,
stale blocks, disclosures outside the chain and [other chains](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/1) are outside this measurement.
A missing match means only that this search found none at the positions checked. It cannot be mapped to the negative level of
[duncan0k's draft](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/1). A break of the elliptic-curve signatures would not by itself supply
every other condition of a script.

## Matched hash outputs

Of 51,990,655 funded scripts, 8,976,102 (17.26%) have a match. They account for 43,967,636 of
106,913,454 coins (41.12%) and 29.02% of 18,214,528.36 BTC. The last two columns
partition matched value. The share in each row is of all value in that class.

| Class | Matched scripts | Matched coins | Matched BTC | Share of class BTC | Own BTC | Elsewhere only BTC |
|---|---|---|---|---|---|---|
| P2WPKH | 3,954,557 | 21,502,474 | 2,148,766.68 | 25.73% | 2,148,268.66 | 498.03 |
| P2SH | 1,050,918 | 5,138,431 | 1,202,287.00 | 32.97% | 1,201,703.17 | 583.83 |
| P2PKH | 3,874,102 | 16,886,320 | 1,160,050.12 | 26.01% | 1,158,519.20 | 1,530.92 |
| P2WSH | 96,525 | 440,411 | 774,285.49 | 44.11% | 774,282.60 | 2.89 |
| All | 8,976,102 | 43,967,636 | 5,285,389.29 | 29.02% | 5,282,773.63 | 2,615.66 |

| Evidence over the whole history | Scripts | BTC |
|---|---|---|
| Own only | 8,086,478 | 4,181,291.12 |
| Elsewhere only | 57,333 | 2,615.66 |
| Both | 832,291 | 1,101,482.51 |
| Any own shape | 8,918,769 | 5,282,773.63 |

An own match occurs for 43,722,549 coins on 8,918,769 scripts. The remaining 245,087 coins on
57,333 scripts match only elsewhere on Bitcoin. The two amounts are 528,277,363,136,899 and 261,566,025,594
satoshis respectively. The separate flag balances in the query are rounded.

### What was shown

| First kind matched | Coins | BTC | Share of matched BTC |
|---|---|---|---|
| P2WPKH | 21,502,474 | 2,148,766.68 | 40.65% |
| P2PKH, compressed | 13,756,927 | 909,463.43 | 17.21% |
| P2PKH, uncompressed | 3,129,393 | 250,586.68 | 4.74% |
| P2SH wrapping P2WPKH | 3,934,938 | 878,051.07 | 16.61% |
| Single-key forms | 42,323,732 | 4,186,867.87 | 79.22% |
| Other script matches | 1,643,904 | 1,098,521.43 | 20.78% |
| Of which recognized multisig | 1,320,714 | 864,609.34 | 16.36% |
| Of which P2WSH 3-of-5 | 13,146 | 453,198.65 | 8.57% |
| P2SH wrapping P2WSH | 264,591 | 147,749.98 | 2.80% |

The first four rows make up the single-key forms (79.22% of matched value). A wrapped
key-hash program can be revealed without showing its inner key. For 1,098,521.43 BTC the first match
was another script form. We recognize multisig for 78.71% of that remainder. The largest
recognized multisig kind by value is P2WSH 3-of-5. The wrapped P2WSH row is in the remainder.
We do not infer its inner threshold from the wrapper.

### Concentration

We sum the coins of each script and sort balances from largest to smallest within each group.
The entry is the smallest number of scripts reaching the stated share.

| Share reached | Matched scripts | Unmatched scripts |
|---|---|---|
| 50% | 125 | 7,073 |
| 90% | 7,081 | 778,412 |
| 99% | 276,009 | 6,672,886 |

| BTC per matched script | Scripts | BTC | Share of matched BTC |
|---|---|---|---|
| under 0.001 | 6,487,046 | 935.49 | 0.02% |
| 0.001 to 0.01 | 1,352,964 | 4,767.20 | 0.09% |
| 0.01 to 0.1 | 704,340 | 24,358.67 | 0.46% |
| 0.1 to 1 | 329,014 | 103,221.04 | 1.95% |
| 1 to 10 | 86,204 | 228,015.05 | 4.31% |
| 10 to 100 | 12,390 | 339,172.91 | 6.42% |
| 100 to 1,000 | 3,531 | 1,062,838.81 | 20.11% |
| 1,000 to 10,000 | 551 | 1,274,799.09 | 24.12% |
| 10,000 and more | 62 | 2,247,281.02 | 42.52% |

These bands give the share of the matched balance in each band. To compare with a share of all
hashed value within a band, we also use the unmatched balances in the
[concentration query](tables/extra/extra-concentration.txt). Matched value accounts for 16.15%
below 1,000 BTC, 48.28% from 1,000 BTC and 71.80% from 10,000 BTC, using the printed cents.

Each lower endpoint is included. The upper endpoint is excluded. The last two bands together give
613 scripts and about 3,522,080.11 BTC, adding balances printed to cents.
[shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48) had already measured concentration on spent-from addresses.

## Payment before or after publication

[shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48) measured reuse in a window of new P2WPKH outputs.
[LearnBitcoin.com](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/10) gave a later example of a large payment after a small spend.
[sorukumar](https://delvingbitcoin.org/t/practical-quantum-safe-bitcoin/3228/4) counted later receipts on used one-time locks.
Here we compare the creation height of every matched unspent hash output with the first matching
height anywhere in the selected chain.

| Creation relative to publication | Coins | Share of coins | Satoshis | BTC | Share of BTC |
|---|---|---|---|---|---|
| Before | 6,916,390 | 15.73% | 45,126,499,107,058 | 451,264.99 | 8.54% |
| Same block | 3,227,209 | 7.34% | 24,278,922,018,033 | 242,789.22 | 4.59% |
| After | 33,824,037 | 76.93% | 459,133,508,037,402 | 4,591,335.08 | 86.87% |

The later payments account for **87% of value and 77% of coins** after rounding.
By class the later shares of matched value are P2WPKH 84.8%, P2SH 88.9%, P2PKH 81.4%, P2WSH 97.7%. A coin in the first row need not be
change left by a spend. A match elsewhere also puts it in that row. A later payment does not show
who selected the address or whether anyone can still spend it.

## The age of the script and of the coin

The first table assigns every coin to the first payment to its script, even when that payment has
since been spent. The last column divides matched BTC by all hashed BTC in the row.

| First paid | Matched scripts | Matched coins | Matched BTC | Unmatched BTC | Matched share |
|---|---|---|---|---|---|
| 2009 to 2011 | 15,898 | 293,099 | 115,447.48 | 440,632.27 | 20.76% |
| 2012 to 2013 | 541,277 | 2,053,598 | 126,940.35 | 548,856.83 | 18.78% |
| 2014 to 2016 | 1,153,725 | 4,614,830 | 135,298.05 | 602,827.10 | 18.33% |
| 2017 to 2019 | 1,467,017 | 8,329,902 | 1,020,757.02 | 1,443,148.71 | 41.43% |
| 2020 to 2022 | 1,950,593 | 5,787,488 | 939,658.22 | 1,823,163.91 | 34.01% |
| 2023 to 2026 | 3,847,592 | 22,888,719 | 2,947,288.18 | 8,070,510.24 | 26.75% |
| All | 8,976,102 | 43,967,636 | 5,285,389.29 | 12,929,139.07 | 29.02% |

Since 2020 the first-payment rows account for 3,886,946.39 BTC (73.5% of matched value)
and 9,893,674.16 BTC (76.5% of unmatched value). Scripts first paid before 2012
account for 556,079.75 BTC, of which 115,447.48 BTC matched and 440,632.27 BTC did not.

In the next table the first three numerical columns group by the creation of the coin instead.
The last column regroups the matched value by the first publication. It can include payments made
in a different period. The full joint breakdown by first payment, creation, class, route and kind
is in [exposed-hashed.csv](tables/exposed-hashed.csv).

| Period | Created, hashed BTC | Of which matched | Matched share | First published, matched BTC |
|---|---|---|---|---|
| 2009 to 2011 | 529,208.06 | 94,650.86 | 17.89% | 98,658.04 |
| 2012 to 2013 | 657,580.06 | 109,318.79 | 16.62% | 104,832.69 |
| 2014 to 2016 | 722,424.72 | 125,016.14 | 17.31% | 122,279.62 |
| 2017 to 2019 | 1,680,968.20 | 241,849.78 | 14.39% | 754,149.74 |
| 2020 to 2022 | 2,480,256.04 | 701,075.40 | 28.27% | 1,070,320.48 |
| 2023 to 2026 | 12,144,091.28 | 4,013,478.33 | 33.05% | 3,135,148.73 |
| All | 18,214,528.36 | 5,285,389.29 | 29.02% | 5,285,389.29 |

## P2PK

| Created | Outputs | Our BTC | Our share | Public BTC | Ours less public, satoshis |
|---|---|---|---|---|---|
| 2009 | 21,371 | 1,071,215.53 | 62.91% | 1,065,265.53 | 595,000,000,000 |
| 2010 | 11,450 | 575,718.64 | 33.81% | 580,718.63 | -499,999,425,433 |
| 2011 | 898 | 43,666.23 | 2.56% | 44,616.24 | -95,000,574,567 |
| 2012 | 202 | 9,443.31 | 0.55% | 9,543.48 | -10,017,215,001 |
| 2013 and later | 10,410 | 2,825.09 | 0.17% | 2,724.91 | 10,017,215,001 |
| All | 44,331 | 1,702,868.79 | 100.00% | 1,702,868.79 | 0 |

The run notes describe [Written in Bitcoin's year table](tables/public/quantum-by-year-2026-12-06.csv)
as grouping by 1,000-block intervals. The CSV gives years only. With header times the 2009 row is 5,950.00 BTC larger. Our 2010 and 2011 rows are
4,999.99 and 950.01 BTC smaller. Both methods give **169,060,039,916,359 satoshis** for 2009 through
2011 and **170,286,879,102,067 satoshis** in all. Each difference above uses unrounded inputs.

The origin and key encoding rows partition P2PK separately.

| P2PK split | Category | Outputs | Satoshis | BTC |
|---|---|---|---|---|
| Origin | Coinbase | 33,916 | 169,107,258,097,442 | 1,691,072.58 |
| Origin | Other | 10,415 | 1,179,621,004,625 | 11,796.21 |
| Key encoding | Uncompressed | 34,152 | 169,723,295,363,903 | 1,697,232.95 |
| Key encoding | Compressed | 10,174 | 563,583,735,343 | 5,635.84 |
| Key encoding | Hybrid | 5 | 2,821 | 0.00 |

Creation through 2011 accounts for 1,690,600.40 BTC (99.28%). Across all years, 33,916
coinbase outputs account for 1,691,072.58 BTC (99.31%). Of these, 32,712 outputs worth
1,635,499.91 BTC date from 2009 and 2010. We count distinct serialized P2PK keys in another pass
over the snapshot. There are 37,399.

| Outputs per key | Keys | Outputs | BTC | Share of BTC |
|---|---|---|---|---|
| One output | 37,030 | 37,030 | 1,702,390.93 | 99.97% |
| Two to ten | 318 | 1,239 | 471.07 | 0.03% |
| More than ten | 51 | 6,062 | 6.79 | 0.00% |

Exactly 50 BTC occurs on 33,398 keys with 1,669,900.00 BTC in all. There are 33,407 individual
outputs of that size. A key can have more than one output. The largest balance is 3,233.17 BTC,
all in one output.

**Before BIP 32.** Add 1,690,600.40 BTC in P2PK created through 2011 to 115,447.48 BTC on matched hash
scripts first paid through 2011. That gives **1,806,047.88 BTC** (180,604,787,719,531 satoshis), 93.6%
in P2PK. The first payment dates the script. A coin currently paying it can be much younger.
The sum measures two specified groups. Other visible types are outside this sum. It gives no count
of recoverable coins.

## Coins per script

All four hash types enter, including those with no match. The saved query gives whole BTC by band.

| Coins per script | Scripts | Coins | BTC, whole | Share of coins | Share of BTC |
|---|---|---|---|---|---|
| 1 coin | 45,597,010 | 45,597,010 | 5,544,516 | 42.6% | 30.4% |
| 2 to 9 | 5,548,124 | 17,207,107 | 6,634,102 | 16.1% | 36.4% |
| 10 to 99 | 791,283 | 18,625,723 | 4,011,123 | 17.4% | 22.0% |
| 100 to 999 | 51,732 | 12,086,769 | 1,500,191 | 11.3% | 8.2% |
| 1,000 or more | 2,506 | 13,396,845 | 524,597 | 12.5% | 2.9% |
| All | 51,990,655 | 106,913,454 | 18,214,528 | 100% | 100% |

The 6,393,645 scripts with several coins (12.3%) account for 61,316,444 outputs (57.4%)
and about 12,670,012 BTC (69.6%). This estimate subtracts the rounded single-coin band from the
rounded total. Adding the independently rounded bands gives 18,214,529 BTC. The exact total is
1,821,452,836,381,411 satoshis. The saved output cannot recover band amounts to cents. A later run of [the same query printing integers](queries/coins_per_script_exact.py) gives
[the exact bands](tables/extra/extra-coins-per-script.csv): the scripts with several coins hold
1,267,001,255,783,103 satoshis, 12,670,012.56 BTC.

If one signature could cover every output paying the same script in one transaction, the count
would fall from 106,913,454 to 51,990,655, saving 54,922,799 signatures (51.4%). This arithmetic
ignores transaction limits and multisig requirements. [billymcbip's OP_CC](https://delvingbitcoin.org/t/op-cc-a-simple-introspection-opcode-to-enable-cheaper-consolidations/2177/1) needs a
suitable spending path. An existing output cannot acquire a new leaf retroactively.

## Comparison with earlier measurements

The relative change uses the earlier value as denominator. These are comparisons across blocks,
apart from the type check above.

| Earlier block | Measure | Earlier BTC | Here BTC | Change in BTC | Change |
|---|---|---|---|---|---|
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | All exposed | 7,164,754.12 | 7,189,753.43 | +24,999.31 | +0.35% |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Visible | 1,937,232.46 | 1,904,364.13 | -32,868.33 | -1.70% |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Matched | 5,227,521.66 | 5,285,389.29 | +57,867.63 | +1.11% |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2WPKH | 2,137,831.72 | 2,148,766.68 | +10,934.96 | +0.51% |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2SH | 1,177,704.69 | 1,202,287.00 | +24,582.31 | +2.09% |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2PKH | 1,162,510.91 | 1,160,050.12 | -2,460.79 | -0.21% |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2WSH | 749,474.34 | 774,285.49 | +24,811.15 | +3.31% |
| [sorukumar](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/5), 978,760 | Spent from | 5,361,749.00 | 5,282,773.63 | -78,975.37 | -1.47% |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1), 978,760 | P2PK | 1,709,518.79 | 1,702,868.79 | -6,650.00 | -0.39% |

[duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1) counted 3,940 blocks earlier. His key tables cover six encodings. Our matched
total is 1.1% higher. [shridlock's revised count](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/1), with the value also reported
by [sorukumar](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/5), is 199 blocks earlier. We find 25,252 more funded scripts,
1,904 fewer with an own match and 1.5% less value on them. These comparisons confirm
the scale. Individual classes differ by more than the aggregate. Neither the spent-from gap nor the
difference between 37,856 and 57,333 elsewhere-only matches has been reconciled.

Against [shridlock's P2PK count](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1), we find 108 fewer outputs and 118
fewer keys. The value difference to cents equals 133 rewards of 50 BTC. This does not count
spends. The [earlier reconciliation](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/4) ends at his snapshot and his
[reward follow-up](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/8) extends past ours.

The table keeps each earlier rule and height. A different height can change a balance even when
the rules agree. Unless a row reports an equality or an explained difference, the amount of the
gap is **not reconciled**. [Earlier measurements](../earlier-measurements/) gives the classification
history, the same-height comparisons and the separate counts of spending activity.

| Post and block or date | Measure | Earlier | Here | Scope of the comparison |
|---|---|---|---|---|
| [ClaraShk](https://delvingbitcoin.org/t/bitcoin-and-quantum-computing/1730/1), 2025-05-28 | Potential share and BTC | 20-50%, 4-10 million | 35.73% / 7,189,753.43 | Range for circulation. Our denominator is unspent value. |
| [cryptoquick](https://delvingbitcoin.org/t/changes-to-bip-360-pay-to-quantum-resistant-hash-p2qrh/1811/26), 2025-07-24 | P2TR versus P2PK or reuse, BTC | 150K vs. 1.7M | 201,437.05 / 1,702,868.79 | We give P2PK alone in the second position. Earlier split and block unspecified. |
| [ahmedraza](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4), 2026-06-27 | Initial and revised shares | 25.30 and 35.30 percent | 35.73% | Script hashes added after use. Our match can come from another script. |
| [ahmedraza](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4), 2026-06-27 | P2SH and P2WSH added, BTC | 1.3 million and 685,000 | 1,201,703.17 / 774,282.60 | Same-address comparison by input shape. The datasets differ. |
| [ahmedraza](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4), 2026-06-27 | P2SH, single key share | 26.6 percent | 73.03% | Our numerator is the wrapped key program. The proxy is different. |
| [ahmedraza](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4), 2026-06-27 | Both script hashes, multisig or other | 82.4 percent | 55.58% | Our remainder includes unopened wrappers. Different proxy, not reconciled. |
| [ahmedraza](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4), 2026-06-27 | P2TR only after spend, BTC and share | 6,854,421, 34.57 percent | No counterpart | We do not count spends from Taproot for this purpose. |
| [duncan0k](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/1), 2026-09-03 | Published range | 25% to over 34% | 35.73% | Multiple rules and dates, not reconciled. |
| [laudzakusuma](https://delvingbitcoin.org/t/676-byte-knowledge-asymmetry-utxo-rescue-and-stateless-lattice-pq-mpc-for-legacy-supply-migration/3116/1), 2026-11-24 | Exposed or facing a freeze | 34% | 35.73% | No freeze assumption here. |
| [DeepakGhengat](https://delvingbitcoin.org/t/making-bitcoin-and-elliptic-curve-assets-quantum-safe-a-comprehensive-migration-roadmap/3266/1), 2026-12-06 | On chain, BTC and share | 7.16 million, 35.6% | 7,189,753.43 / 35.73% | No earlier block or detailed rule, not reconciled. |
| [burmese](https://delvingbitcoin.org/t/discussion-a-pre-announced-opt-in-chain-split-as-the-endgame-for-quantum-vulnerable-legacy-outputs/3265/1), 2026-12-06 | P2PK, BTC | 1.7M | 1,702,868.79 | Same rounded order of magnitude. No height given. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Unspent BTC | 20,109,207.36 | 20,121,519.84 | Different heights. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Exposed BTC and share | 7,164,754.12, 35.6% | 7,189,753.43 / 35.73% | Same broad split. Change not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Visible by type, BTC | 1,937,232.46 | 1,904,364.13 | Net balance change across three types. Flows not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Matched hashes, BTC | 5,227,521.66 | 5,285,389.29 | Different heights, encodings and script tests. Not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2PKH, matched / total BTC | 1,162,510.91 / 4,502,293.81 | 1,160,050.12 / 4,460,409.19 | Six encodings there. We do not expand compressed keys. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2WPKH, matched / total BTC | 2,137,831.72 / 8,310,066.71 | 2,148,766.68 / 8,351,812.26 | Same encoding difference. Not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2SH, matched / total BTC | 1,177,704.69 / 3,678,167.10 | 1,202,287.00 / 3,646,770.39 | Wrapper and script matches. Not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2WSH, matched / total BTC | 749,474.34 / 1,678,829.15 | 774,285.49 / 1,755,536.53 | Different treatment of witness tails. Not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2TR / P2PK / bare multisig, BTC | 222,545.28 / 1,714,618.81 / 68.36 | 201,437.05 / 1,702,868.79 / 58.29 | By type. Only part of the P2PK interval is reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Other BTC | 2,618.15 | 2,627.34 | Outside both exposed totals. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Keys reused across forms or encodings | 40,385 / 189,857 / 5,011 | No counterpart | Our counts are per funded script. No historical key pairs. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Live shared hashes and BTC | 6,927 / 93,972.89 | No counterpart | We keep the two classes separate. |
| [duncan0k](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2), 975,019 | Exposed except P2TR, outputs / BTC | 47,351,492 / 6,942,209 | 46,453,075 / 6,988,316.37 | Same subtraction, no recovery inference. |
| [duncan0k](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2), 975,019 | Matched / unmatched hashed outputs | 44,688,046 / 63,173,680 | 43,967,636 / 62,945,818 | Different extraction rules and height. |
| [duncan0k](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2), 975,019 | Unmatched BTC and share of all | 12,941,835 / 64.4% | 12,929,139.07 / 64.26% | An undiscovered publication can move value out of this row. |
| [duncan0k](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2), 975,019 | P2SH excluding key wrappers, BTC | 371,870 | 324,235.94 | We classify the earliest match. Not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2), 975,019 | P2PK / P2TR / bare multisig outputs | 44,972 / 53,016,095 / 2,618,474 | 44,331 / 52,258,901 / 2,441,108 | Different heights. |
| [duncan0k](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2), 975,019 | Other / all outputs | 117,480 / 163,658,747 | 246,663 / 161,904,457 | Remainder and snapshot size. |
| [sorukumar](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/5), 975,019 | Exposed BTC | 7,164,124.05 | 7,189,753.43 | The earlier comparison isolates extraction differences at one height. Our gap is not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2), 978,760 | Unspent BTC | 20,120,897.97 | 20,121,519.84 | Different heights. |
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2), 978,760 | Initial public BTC and share | 7,273,447 / 36.1% | 7,187,137.76 / 35.72% | Visible plus own spend shape here. Earlier history incomplete. |
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2), 978,760 | Spent from, P2PKH / P2WPKH BTC | 1,160,338 / 2,245,781 | 1,158,519.20 / 2,148,268.66 | Initial rows only. Not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2), 978,760 | Spent from, P2SH / P2WSH BTC | 1,153,754 / 798,011 | 1,201,703.17 / 774,282.60 | Initial rows only. Not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2), 978,760 | P2TR / bare multisig / other BTC | 205,975.95 / 67.48 / 2,618.15 | 201,437.05 / 58.29 / 2,627.34 | By type. Later flows not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/2), 978,760 | Initial spent-from range, BTC | 5.36M to 6.13M | 5,282,773.63 | Gap in history later filled. Our balance is lower. |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/1), 978,760 | Funded / spent-from hash addresses | 51,965,403 / 8,920,673 | 51,990,655 / 8,918,769 | We count scripts and infer the spend. Not reconciled. |
| [sorukumar](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/5), 978,760 | Spent-from addresses and BTC | 8,920,673 / 5,361,749 | 8,918,769 / 5,282,773.63 | Same earlier count as shridlock. Our difference is not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/1), 978,760 | Shown elsewhere only on Bitcoin | 37,856 | 57,333 | We test additional positions and forms. Not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/1), 978,760 | All entries including other chains | 9,062,350 | No counterpart | Mixed coverage. The last group is outside our scan. |
| [conduition](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/38), 2026-09-30 | Supply behind a hash | 2/3 | 64.26% | Our share requires no matching publication in the positions tested. |
| [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48), 978,760 | Never spent from, BTC and share | 12.84M / 64% | 12,931,754.73 / 64.27% | Our balance includes elsewhere-only matches. |
| [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48), 978,760 | Spent from by output age | 47% / 20% / 20% | No counterpart | Rolling years. We have calendar years and first payment dates. |
| [shridlock](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/2), 978,760 | Recent P2WPKH, spent from / total BTC | 1.66M / 3.35M | No counterpart | The trailing year cannot be recovered from calendar years. |
| [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48), 978,760 | At least 1,000 BTC, addresses and BTC | 624 / 3.55M | 613 / 3,522,080.11 | We include all matched scripts. Not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/2), 978,760 | Larger subset, addresses and BTC | 62 / 2.24M | 62 / 2,247,281.02 | We use at least 10,000 BTC. Earlier cutoff for this subset is implicit. |
| [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48), 978,760 | Share below 1,000 BTC | 17% | 16.15% | Spent from there and all matches here. Threshold applies to script balance. |
| [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48), 978,760 | Share from 1,000 BTC / from 10,000 BTC | 49% / 72% | 48.28% / 71.80% | Our shares use matched and unmatched balances in the same bands. |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1), 978,760 | P2PK, outputs / keys / BTC | 44,439 / 37,517 / 1,709,518.79 | 44,331 / 37,399 / 1,702,868.79 | Net decrease. Spends and additions not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1), 978,760 | Largest P2PK output, BTC | 3,233 | 3,233.17 | The largest key balance here consists of one output. |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/8), 978,760 | Early rewards, outputs and BTC | 32,845 / 1,642,150 | 32,712 / 1,635,499.91 | First two years by header time here. Not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/8), 978,760 | Next two years of rewards, outputs | 1,087 | 1,087 | Equal count. Membership not tested. |
| [shridlock](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/32), 978,760 | Key-hash BTC, spent-from share | 27 to 30% | 25.81% | Our spend route is inferred. Not reconciled. |
| [LearnBitcoin.com](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/11), 978,978 | Funded hash addresses | 52,005,813 | 51,990,655 | Different heights. The reported intersection is a separate quantity. |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/8), 979,107 | Bitcoin list, scripts and BTC | 8,953,061 / 4,989,525 | 8,976,102 / 5,285,389.29 | Before the form expansion. Later balances and history gaps, not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/8), 979,107 | P2PKH / P2SH / P2WPKH / P2WSH scripts | 3,865,678 / 1,042,848 / 3,948,349 / 96,186 | 3,874,102 / 1,050,918 / 3,954,557 / 96,525 | Same four classes. Rules and height differ. |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/8), 979,107 | Added by extending matches, addresses and BTC | 7,869 / 3,818 | No counterpart | An increment at one height, not a new balance. We did not run the narrower rule. |
| [sorukumar](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/13), 979,107 | Full history, addresses and BTC | 8,971,692 / 4,994,094.21 | 8,976,102 / 5,285,389.29 | Includes x-only matches. Different height and encodings, not reconciled. |
| [zkchesterton](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/50), 2026-12-08 | Outputs used for migration timing | 170M | 161,904,457 | Approximate input to a capacity estimate. No height specified. |
| [vnprc](https://delvingbitcoin.org/t/covenants-can-smooth-a-pq-migration-but-cannot-make-it-cheap/3489/1), 978,959 | Modeled / visible outputs | 161.66 million / 54.74 million | 161,657,794 / 54,744,340 | Both agree after rounding. Our exact counts come from the type table. |

The age bands of [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48) are rolling years. We cannot reconstruct those dates from
calendar years. We also cannot turn a [repeat signing rate](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/32), a [flow of P2PK spends](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/3),
a [two-list intersection](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/11) or [disclosures on other chains](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/8) into a comparable balance
with these files. The two later Bitcoin lists differ over [encodings and coverage](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/13).
The same-height difference between [sorukumar](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/5) and duncan0k has a separate explanation
in the key extraction and witness filters. Our run cannot settle their remaining differences.

## Repeating the pass

Run from this folder with Python 3.11 or later on a POSIX system with SQLite and RIPEMD-160 in
the standard library. Use a fresh work directory. The node and release verification commands below
describe the original prerequisites. The analysis itself runs offline.

### Release and snapshot

We used [Bitcoin Core 32.1](https://bitcoincore.org/bin/bitcoin-core-32.1/),
`bitcoin-32.1-x86_64-linux-gnu.tar.gz`. Before unpacking we required the archive and the exact
entry in `SHA256SUMS` to agree with this SHA-256.

```
61545c17c3120fb7412f896d248b11993af04ec8817aad3649c55b2afb044963
```

We pinned the hash after checking the checksum file under 8 builders' signatures. At installation
we required valid signatures by at least 3 distinct pinned primary keys and rejected
any bad signature. Expired and revoked signatures or keys did not count. The fingerprints are in
[run.json](tables/run.json). For the repeat check put the archive, checksum file and detached
`SHA256SUMS.asc` in `release/` and a clean checkout of the
[builder keys](https://github.com/bitcoin-core/guix.sigs/tree/c06e763de7e56e8f29da028376199683a0ffe666/builder-keys)
in `guix.sigs/` at the pinned revision. Use a fresh keyring. Some signatures can be from unknown keys.
Only status lines from a fresh verification are input to [release.py](check/release.py).

```sh
set -e
test "$(git -C guix.sigs rev-parse HEAD)" = "c06e763de7e56e8f29da028376199683a0ffe666"
test -z "$(git -C guix.sigs status --porcelain)"
mkdir -m 700 release/keyring
export GNUPGHOME="$PWD/release/keyring"
for key in guix.sigs/builder-keys/*.gpg
do
    gpg --batch --import "$key" || echo "Key not imported"
done
gpg --batch --status-fd 1 --verify release/SHA256SUMS.asc release/SHA256SUMS > release/status.txt || true
python3 -I -B check/release.py release
```

Use the verified binaries for an unpruned mainnet sync. For a fresh sync the first command requests a
stop at the base. Wait for that process to exit. The run reached 978,962 on shutdown. Restart offline
and use rollback so the file describes exactly the requested block. For an existing validated archive,
start with the offline restart if the node has sufficient rollback history.

```sh
mkdir node archive
bitcoind -datadir="$PWD/node" -blocksdir="$PWD/archive" -dbcache=20000 -listen=0 -server=1 -stopatheight=978959
bitcoind -datadir="$PWD/node" -blocksdir="$PWD/archive" -dbcache=20000 -listen=0 -server=1 -connect=0 -dnsseed=0 -stopatheight=0 -daemonwait
bitcoin-cli -datadir="$PWD/node" dumptxoutset "$PWD/utxo.dat" rollback '{"rollback":978959}'
bitcoin-cli -datadir="$PWD/node" stop
```

Check the returned base hash and UTXO set hash, in that order. The latter is the node's commitment
to the set. The snapshot has 161,904,457 coins and occupied 9,230,283,426 bytes here.

```
00000000000000000001dc98737b29c470810baf809b94123bbd4e647efa52e8
efd726d9d937f982b883a9284be4c96c0a4b840d17bab66a028420bb235b4759
```

Wait for shutdown. Keep the files unchanged, including `xor.dat`. The program follows parent hashes
back to mainnet genesis and checks transaction Merkle roots. It relies on the node for consensus,
proof of work, signatures, witness commitments and snapshot validity. Transaction IDs do not
authenticate witness bytes.

### Snapshot, pilot, scan and tables

The snapshot step groups version-2 coins by class, digest and creation height.
The first check reads the database before any scan. The pilot selects evenly spaced files and saves
complete checkpoints for reuse. Both scans index the headers. We process the selected transactions
once across the two scans. Keep the same archive and work directory for both invocations.

```sh
python3 -I -B census/census.py snapshot --snapshot utxo.dat --work work --bitmap-bits 34
python3 -I -B queries/first_check.py work/snapshot/coins.db work/snapshot/meta.json tables/public/quantum-by-type-2026-12-06.csv
python3 -I -B census/census.py scan --blocks archive/blocks --work work --workers 8 --pilot 16
python3 -I -B census/census.py scan --blocks archive/blocks --work work --workers 8
python3 -I -B census/census.py tables --work work --out repeat
```

The bitmap filters candidate observations. Workers reduce them to one record per tagged digest per
file. The join checks full hashes in sorted order and keeps the minimum heights and both route flags.
An interrupted scan can reuse completed files. The join removes checkpoints after success.
The archived input supplied 5,904 block files, 978,960 selected blocks and 6 discarded
frames. The selected blocks contain **1,491,979,652 transactions**, **3,589,661,340 inputs** including
coinbase, and **4,046,371,424 outputs**. Coinbase inputs contribute no publication.

| Observation | Tested | Passed bitmap | Full matches |
|---|---|---|---|
| Payments | 3,360,221,712 | 580,151,925 | 569,431,527 |
| Publications | 18,161,983,296 | 537,376,953 | 483,879,244 |
| All | 21,522,205,008 | 1,117,528,878 | 1,053,310,771 |

The full scan reused 16 pilot files and processed the remaining 5,888. A match in this
diagnostic table is an observation. Repeated observations do not multiply the value.

### Read-only queries

Keep the databases and the original snapshot until the queries finish. The first query needs only
the snapshot database and ran during the scan. The next three walk both databases. The last reads
the snapshot itself. The comparison checks the four CSVs, the invariant fields in the summary and
the five saved query reports. A different archive layout can change record counts and timings.

```sh
mkdir repeat/extra
python3 -I -B queries/coins_per_script.py work/snapshot/coins.db > repeat/extra/coins-per-script-978959.txt
python3 -I -B queries/exposed_concentration.py work > repeat/extra/extra-concentration.txt
python3 -I -B queries/first_paid_all.py work > repeat/extra/extra-first-paid.csv
python3 -I -B queries/before_or_after.py work > repeat/extra/extra-before-after.csv
PYTHONPATH=census python3 -B queries/p2pk_keys.py utxo.dat > repeat/extra/extra-p2pk-keys.txt
python3 -I -B check/replay.py repeat
```

### Size and elapsed time

The run used 8 processes for block files, 24 threads for the header index
and a node cache setting of 20,000 MiB during sync. The snapshot step peaked at 171 MB.
The pilot recorded up to 830 MB for one worker including its mapping of the shared bitmap.
The run record does not give total installed memory or processor count.

| Step | Time measured |
|---|---|
| Node snapshot | About 12 minutes |
| Snapshot database and bitmap | 1,142.851 seconds |
| Pilot header index | 821 seconds |
| Full header index and remaining files | 22,887.946 seconds |
| Join | 535.953 seconds |
| Write tables | About 3 minutes |

The full pass from 05:40 through 12:13 Eastern excludes sync, dump and pilot.
Worker time sums to 181,199.411 seconds elapsed and 156,380.556 CPU seconds
across workers including the pilot files. These times overlap.

**Disk.** In addition to the node's archive, undo data, chain state and snapshot, allow space for
the work files. The sizing study assumed roughly 790 GB of block data and free space of
80 GB on the fast disk and 150 GB on the other volume. These are planning
figures. The sort writes 45 bytes per coin (7.29 GB) plus temporary merge space and a growing
database. The snapshot database was about 3.5 GB. Sort runs are gone before the scan.
The pilot projected 9.5 GB for checkpoints. We actually wrote 227,545,884 records,
**8,958,439,620 bytes** (8.96 GB). With up to 0.47 GB for the shared bitmap and an
estimated 2.41 GB for the result database, this gives roughly 15.33 GB at join before
overhead. Budget 20 GB of free work space for this density, in addition to the snapshot and node data. [RUNS.md](RUNS.md) gives the estimate and
the distinction between the measured and budgeted space. For another archive, check the pilot's
byte estimate before continuing. Use the same `--parts-dir` on both scans to move checkpoints
to a separate volume.

## Checks and files

**Without the archive.** The commands at the top rerun the class and year checks, query totals,
page computation, local tests, a small query check and the constructed comparison. The following commands reconstruct the
first comparison from the type table and exercise the comparison program on the saved files.

```sh
python3 -I -B queries/first_check.py --tables
python3 -I -B check/replay.py tables
```

The reconstruction is marked as such. The original pre-scan check requires the database.
Passing `tables` to the replay program is only a test of the command. Use `repeat` to compare a new pass.
The page check independently reads the saved measurements. It sums coins and integer satoshis by
class, route, first payment, creation year and order where the tables overlap. It reads ranks and
rounded balances at their saved precision. Recomputing the ranks from individual scripts requires
the query. Run settings and earlier observations are transcribed inputs, separate from the chain
totals. The [source check](../earlier-measurements/check_links.py) uses the forum export.
With both pages beside each other and the forum export rebuilt by
[the map's fetch script](../forum-map/fetch_forum.py), run the following command.

```sh
python3 -I -B ../earlier-measurements/check_links.py ../forum-map/forum-export
```

**Tests.** The [offline run](check/offline.out) passed 21 tests. It lists the remaining
tests by name. The [query test](check/queries.py) runs a small linked example through the pilot,
scan and table writer, then checks all six query programs against the constructed history
([output](check/queries.out)). The [separate reader](check/check.py) writes its own snapshot and computes expected
cells without importing the scan. The [offline comparison](check/constructed.out) used 18
constructed outputs and found 16 matches, with every cell in agreement. It supplies
a fixed public point and one publication in place of the real input. The original test used the
public blocks as well. Its 1,338 test coins included 560 matches.

With access to the public sample, use the following commands. Only the first fetches data. It checks
the raw files against the [pinned manifest](check/fixtures-MANIFEST.json). Use an unused work name.

```sh
python3 -I -B check/fetch_fixtures.py fixtures
export CENSUS_INPUTS="$PWD/fixtures"
(cd census && python3 -I -B -m unittest)
(cd census && python3 -I -B tests/mutants.py)
python3 -I -B check/check.py census/census.py fixtures full-check
```

| Folder or file | What it contains |
|---|---|
| [RUNS.md](RUNS.md) | Run record, test requirements and changes to the publication copy |
| [census/](census/) and [tests](census/tests/) | Snapshot reader, scan, join, reporting and tests |
| [check/](check/) | Independent comparison, test manifest, fetch and offline drivers, release and replay checks |
| [queries/](queries/) | The six read-only queries, including the first check |
| [tables/](tables/) | Four CSVs, [summary.json](tables/summary.json), [query results](tables/extra/), [run settings](tables/run.json) and [comparison inputs](tables/earlier.csv) |
| [crosscheck.py](crosscheck.py) and [output](crosscheck.out) | Exact reconciliations, yearly figures and comparisons across heights |
| [extra_totals.py](extra_totals.py) and [output](extra_totals.out) | Check of the first-payment and order queries against the pass |
| [verify_readme.py](verify_readme.py), [page text](check/study.in) and [output](verify_readme.out) | Recompute the tables and prose figures and compare the entire page. Use `--print` to print the expected page. |
| [Earlier measurements](../earlier-measurements/) | Original posts, definitions, revisions and differences |

**Public data.** The [type](tables/public/quantum-by-type-2026-12-06.csv) and
[year](tables/public/quantum-by-year-2026-12-06.csv) tables are unchanged copies from
[Written in Bitcoin](https://github.com/SpdVpr/written-in-bitcoin-data), dated 2026-12-06,
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We used the project's MIT-licensed
snapshot reader as format documentation. Our reader is separate. The comparisons and the other
tables here are our calculations.
