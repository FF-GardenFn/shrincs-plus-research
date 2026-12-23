# How small does a Bitcoin signature need to be?

At 1,500 signature bytes and a 1% fee cap, the wallet test on at least 54 of 60 days covers **23.92–28.68% of outputs** and **99.948–99.985% of their value**.

The 100,000-sat example allows 1,000 sats.

## What the snapshot tells us

Block 978,959 · 2026-12-06 02:50:32 UTC · 15 bands · 161,904,457 outputs · 20,121,519.84183232 BTC.

**Table 1 in the note** · Amount thresholds at block 978,959

| Minimum | Outputs | Share by count | Share by BTC |
| --- | ---: | ---: | ---: |
| 1,000 sats | 87,284,608 | 53.91% | 99.9982% |
| 10,000 sats | 63,777,009 | 39.39% | 99.9937% |
| 100,000 sats | 38,726,478 | 23.92% | 99.9484% |
| 1,000,000 sats | 17,127,195 | 10.58% | 99.5790% |

Below 100,000 sats, 123,177,979 outputs hold 10,378.66921557 BTC. That is more than three quarters of the outputs. The count includes 15,417 outputs worth zero.

## The spend we priced

The model spends one input to one P2MR destination. It uses a depth-one path, a default sighash, one signature, no change and no annex. Signature sizes are scenarios. The quoted stateful range is 548–4,615 B and the stateless example uses 5,777 B.

Stripped bytes = 4 + 1 + 41 + 1 + 43 + 4 = 94. The 48-byte key and prefix occupy 49 bytes. Two instructions bring the script to 51 bytes. One header byte and a 32-byte sibling give 33 control bytes.

**Table 2 in the note** · Weight of a sweep with an S-byte signature

| Field | WU |
| --- | ---: |
| Stripped transaction (94 × 4) | 376 |
| Witness marker and flag | 2 |
| Item counter | 1 |
| Signature length prefix | 3 |
| Script with length | 52 |
| Control block with length | 34 |
| Signature | S |
| **Total** | **468 + S** |

The three-byte prefix covers 253–65,535 B inclusive. Reserve 4,000 of 4,000,000 WU, leaving 3,996,000 WU.

**Table 3 in the note** · Size and capacity rules

| Measure | Calculation |
| --- | ---: |
| Weight (WU) | W = 468 + S |
| Virtual size (vB) | ceil(W / 4) |
| Sweeps per block | floor(3,996,000 / W) |

## Two different prices for the same transaction

2026-10-20 through 2026-12-18 · 60 UTC dates. Wallet fee = ceil(vB × daily rate). Equal fee = ceil(daily sats per block / sweeps).

**Table 4 in the note** · Days within 1,000 sats out of 60

| Signature | Size (vB) / sweeps per block | Wallet days | Equal-revenue days |
| --- | ---: | ---: | ---: |
| 5,777 B (stateless) | 1,562 / 639 | 4 | 0 |
| 5,131 B (mixed layers) | 1,400 / 713 | 7 | 0 |
| 3,000 B (illustration) | 867 / 1,152 | 24 | 0 |
| 2,000 B (illustration) | 617 / 1,619 | 45 | 13 |
| 1,500 B (illustration) | 492 / 2,030 | 54 | 25 |
| 1,471 B (first estimate) | 485 / 2,060 | 54 | 26 |
| 548 B (stateful minimum) | 254 / 3,933 | 58 | 57 |

From 1,500 to 1,471 B, removing 29 bytes adds 0 wallet days and 1 equal-revenue day.

Across 54 overlapping seven-day windows, the smallest mean fee per block is 0.0151 BTC and the largest is 0.0422 BTC. At 1,000 sats per sweep, the unrounded means give exact signature limits of 2,178 B and 479 B, respectively.

Weighting each date equally gives 0.0233 BTC per block. With a 3.125 BTC subsidy, fees account for 0.74% of total reward.

The 8,495 blocks give matching fees per block on 60 dates at four decimals. The rebuilt counts use exact daily means. Equal-revenue counts agree in 7 rows.

Rebuilt wallet / equal-revenue days · 5,777 B → 4 / 0 · 5,131 B → 9 / 0 · 3,000 B → 25 / 0 · 2,000 B → 48 / 13 · 1,500 B → 54 / 25 · 1,471 B → 54 / 26 · 548 B → 58 / 57.

## How much of the output set passes?

The displayed median rate is below 1 sat/vB on 18 of 60 dates.

The 90% requirement selects rank 54. At that rank the median-rate series gives 1.94 sat/vB and the block-fee series gives 0.0302 BTC.

**Table 5 in the note** · Worked example for 1,500 B at rank 54

| Calculation | Result |
| --- | ---: |
| Weight (468 + 1,500) | 1,968 WU |
| Virtual size (ceil(1,968 / 4)) | 492 vB |
| Wallet fee (ceil(492 × 1.94)) | 955 sats |
| Gross input at 1%, wallet | 95,500 sats |
| Capacity (floor(3,996,000 / 1,968)) | 2,030 |
| Equal fee (ceil(3,020,000 / 2,030)) | 1,488 sats |
| Gross input at 1%, equal revenue | 148,800 sats |

The wallet threshold splits the 10,000–99,999 sat band. The intervals allow every distribution of integer amounts consistent with the totals.

**Table 6 in the note** · Wallet coverage at 1% on at least 54 dates

| Signature | Minimum sats | Output share | BTC share |
| --- | ---: | ---: | ---: |
| 5,777 B | 303,100 | 11.37–23.92% | 99.642–99.948% |
| 5,131 B | 271,600 | 11.91–23.92% | 99.686–99.948% |
| 3,000 B | 168,200 | 13.40–23.92% | 99.806–99.948% |
| 1,500 B | 95,500 | 23.92–28.68% | 99.948–99.985% |
| 548 B | 49,300 | 23.92–34.29% | 99.948–99.990% |

At 1,500 B, equal revenue gives 13.64–23.92% by count and 99.825–99.948% by value.

Using each day's 10th percentile gives 1.25 sat/vB at rank 54 and 23.92–31.83% by count. The lower count equals the count at 100,000 sats.

The lower count at 1,500 B minus the upper count at 5,777 B is 0 outputs.

At the same 1% cap and rank 54, a Taproot key-path spend with a single 64-byte witness item weighs 444 WU (111 vB) and covers 26.83–39.39% of outputs. Keeping the script and control block but using a zero-byte signature with a one-byte length gives 466 WU (117 vB) and covers 26.65–39.39% of outputs.

From 281 through 1,592 B, the guaranteed count equals the count at 100,000 sats, or 23.92% of all outputs.

## What would it take to cover a quarter of outputs?

A quarter requires 40,476,115 outputs. With 38,726,478 at or above 100,000 sats, another 1,749,637 must fall in 95,500–99,999 sats at 1,500 B. The band permits both outcomes.

At 515 vB the wallet pays 1,000 sats. At 514 vB it pays 998 sats. The largest possible signature is 1,588 B.

The guaranteed threshold is 31,551 sats. Its budget of 315 sats buys 162 vB. The smallest sweep scanned occupies 181 vB.

**Table 7 in the note** · Wallet size limits at 1% and 90% of days

| Target output share | Guaranteed vB | Possible vB |
| --- | ---: | ---: |
| 20% | 515 | 2,297 |
| 25% | 162 | 514 |
| 30% | 51 | 396 |
| 50% | 5 | 25 |

### Why the median output changes the argument

The median lies in 1,000–9,999 sats. There are 63,777,009 outputs at or above 10,000 sats. Reaching half requires 17,175,220 more from the band's 23,507,599 outputs worth 90,547,800,196 sats.

Maximum median = 1,000 + floor((90,547,800,196 − 23,507,599 × 1,000) / 17,175,220) = **4,903 sats**.

The 1% budget is at most 49 sats, enough for 25 vB. At 2% the limit is 50 vB. Both are below the 94 stripped bytes. At 5% the limit is 126 vB.

Even at the maximum median, the 955-sat fee for 1,500 B costs more than 19.47% of the balance. The 548 B spend costs more than 10.05%.

## How dependent is the answer on our preferences?

**Table 8 in the note** · Fee allowances for 1,500 B on 54 of 60 dates

| Fee cap | Minimum sats | Output share |
| --- | ---: | ---: |
| 0.5% | 191,000 | 13.10–23.92% |
| 1% | 95,500 | 23.92–28.68% |
| 2% | 47,750 | 23.92–34.71% |
| 5% | 19,100 | 27.22–39.39% |
| 10% | 9,550 | 39.39–44.23% |

**Table 9 in the note** · Signature ceilings for 1,000 sats by required days

| Days | Rate (sat/vB) | Wallet (B) | Equal revenue (B) |
| --- | ---: | ---: | ---: |
| 30 of 60 | 1.23 | 2,784 | 1,399 |
| 45 of 60 | 1.59 | 2,044 | 1,111 |
| 54 of 60 | 1.94 | 1,592 | 855 |
| 57 of 60 | 2.56 | 1,092 | 648 |
| 60 of 60 | 4.54 | 412 | None in range |

At rank 54, a budget of 515 vB allows 1,592 B. Equal revenue needs 3,020 sweeps and allows 855 B. A limit below 253 B falls outside the range.

Both fees fit on 54 dates at the joint ceiling of 855 B. At 856 B, 53 dates pass.

Using the block sums gives 1,596 B for the wallet and 853 B for equal revenue.

### A different window

At the two half-step rates, 1.935 sat/vB gives 1,596 B and 1.945 sat/vB gives 1,588 B.

November · rank 27 of 30 · 1.80 sat/vB · 1,752 B.

Last 31 days · rank 28 at 90% · 2.56 sat/vB · 1,092 B. At 1,500 B the wallet pays at most 1,000 sats on 27 dates, 1 day short.

The annual rates are inputs from the note. Only the amounts and ceiling derived from them are checked.

**Table 10 in the note** · Annual reference rates applied to 492 vB with a 1% cap

| Period | Rate (sat/vB) | Fee (sats) | Minimum sats |
| --- | ---: | ---: | ---: |
| 2024 | 10.50 | 5,166 | 516,600 |
| 2025 | 2.03 | 999 | 99,900 |
| 2026 through 21 December | 1.10 | 542 | 54,200 |

The 2025 rate permits 1,500 B under the 1,000-sat limit.

## What should we optimize?

The 1,500 B example uses 492 vB and meets the 1,000-sat wallet budget on 54 of 60 days and 27 of the last 31. Its guaranteed output count holds throughout 281–1,592 B. The missing count covers 95,500–99,999 sats inclusive.

## Technical appendix

### A. Bounds from an amount band

At 95,500 sats, the 10,000–99,999 sat band has 25,050,531 outputs and 910,121,865,265 sats.

Passing counts in that band range from 0 to 7,714,813. Adding 38,726,478 higher outputs gives **38,726,478–46,441,291**. Different thresholds can attain their extremes with different allocations.

### B. Reproducing the historical comparison

Inputs cover 15 bands and 60 daily pairs. The scan covers 253–6,000 B inclusive. For each target share, binary search finds the last passing threshold for each count bound.

Use the displayed decimals as exact fractions. Give each UTC date one vote. For the block check, divide each sum by that day's block count without rounding.

Sort each price series separately. Use the one-based rank obtained by rounding the required fraction of dates up. For a joint test, pair prices by date first.

Round weight divided by four up to vB. Divide available weight by the original weight and round down for block capacity. Round each fee up to a satoshi. Equality passes.

Round required counts, sweeps and gross inputs up. For b basis points the input is ceil(10,000 × fee / b). Round a spending allowance down to sats, then affordable vB down. For a weight ceiling, round down before subtracting fixed weight.

Band endpoints are inclusive. Round the minimum passing count up and the maximum down, limiting both to the band population. Use integer sums at those counts. Round the median band's surplus per required output down.

For fees as a share of the median, round down to 0.01 percentage point and check for a positive remainder before reporting a strict lower bound. Round other displayed decimals to the nearest unit shown, with ties up. For coverage ranges use 0.01 percentage point by count and 0.001 by value. Use unrounded totals and means in all later calculations. Test the two half-step rates separately.

Compare the two approximate seven-day ceilings with the exact integer limits using a tolerance of 5 bytes in either direction.

## Sources and version

Displayed increments are 0.01 sat/vB and 0.0001 BTC. The README gives the data sources and scope of the checks.

10 tables and 269 figures.
