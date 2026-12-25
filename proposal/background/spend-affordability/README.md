# How much of the unspent output set could pay for its own SHRINCS spend?

Version of 22 December 2026. Level: PAPER (an analysis with a script that reproduces its figures; no Lean).

**Question.** Once a coin sits in an output that requires a SHRINCS signature, what does one later spend cost
against the amount of the output that pays for it, and how many of today's unspent outputs could bear that cost?

**Approach.** One hypothetical transaction: one input, one 43-byte P2MR output, a depth-one leaf, a 48-byte key
with its type byte, no change. Its weight is 468 + S weight units for a signature of S bytes. It is priced at the
daily fee rate of each of the 60 days from 20 October to 18 December 2026 and set against the amounts of all
161,904,457 outputs unspent at block 978,959, which are public in 15 bands. An output passes if the fee is at most
1% of its amount on at least 54 of the 60 days. The amounts come in bands, so each share is a range: it holds for
every distribution of amounts that the bands allow.

**Result.**

| Signature | Sweep | Smallest input that passes | Outputs passing | Value passing |
|---|---:|---:|---:|---:|
| Draft stateless, 5,777 B | 1,562 vB | 303,100 sats | 11.37–23.92% | 99.642–99.948% |
| Mixed layers, 5,131 B | 1,400 vB | 271,600 sats | 11.91–23.92% | 99.686–99.948% |
| Hypothetical, 1,500 B | 492 vB | 95,500 sats | 23.92–28.68% | 99.948–99.985% |
| Shortest stateful, 548 B | 254 vB | 49,300 sats | 23.92–34.29% | 99.948–99.990% |

- **Outputs and value part ways.** At every size, the outputs that pass hold nearly all of the value and are a
  minority of the outputs.
- **The rule is hard on today's signatures too.** A Taproot key-path spend of the same shape, 111 vB, passes for
  26.83–39.39% of outputs. Most of the gap is the fee rule meeting small outputs, and it exists today.
- **The median output cannot pay for any signature.** It holds at most 4,903 sats, so 1% of it buys at most 25 vB,
  and the transaction without its witness is already 94 bytes.
- **One count would settle the 1,500-byte row.** A quarter of the set is 40,476,115 outputs; 38,726,478 hold at
  least 100,000 sats. The row reaches a quarter if at least 1,749,637 outputs held 95,500 to 99,999 sats at that
  block. The bands allow either answer.
- **Sizes cannot be told apart on the guaranteed side.** Every signature size from 281 to 1,592 bytes guarantees
  the same 23.92%.

[RESULTS.md](RESULTS.md) holds every table: the two prices of the same transaction (a wallet's fee, and the equal
fee at which sweeps alone would match a day's fee revenue), the sensitivity to the fee limit and to the number of
days, the bounds for a fifth, a quarter, 30% and half of the set, and the spend repriced at three yearly median
rates.

## What is not established

- **Owners.** These are outputs. An exchange can hold millions and a family can share one; the chain does not say.
- **The amounts inside a band.** Every share is a bound, shown to the last digit printed. No distribution is
  assumed or fitted.
- **Confirmation and future fees.** The spend is repriced at historical daily rates. A day within the limit is not
  a prediction that the spend confirms, and the 60 days were a cheap period by the standard of earlier years.
- **The 1% limit and the 54 days.** Both are assumptions, varied in RESULTS.md.
- **The sizes.** 5,777 and 548 bytes are the proposal's, as its first post read on 22 December 2026. 5,131 bytes is
  the [mixed-layers](../../mixed-layers/) design of this repository, whose security analysis is open. 1,500 bytes
  is a size with no construction behind it.
- **The fee data.** The daily series are those displayed by one aggregator, which names its source. Rebuilt from
  that source's own per-block figures, the fees per block agree on all 60 days. The daily rate cannot be rebuilt
  day by day, because the source reports each block's median rate in whole sat/vB; the rebuilt series gives the
  same 54 days at 1,500 bytes and a different count at three other sizes (RESULTS.md says which).
- **Outside checks.** The figures were recomputed by other programs written separately from this one, and none
  differs. No reader outside the project has checked them.

## Run it

Python 3.7 or newer, standard library only, from this folder. Each command exits with code 0.

| Command | Last line |
|---|---|
| `python3 reproduce.py` | `10 tables and 269 figures.` |
| `python3 reproduce.py --verify` | `269 of 269 figures match.` |
| `python3 reproduce.py --bounds-check` | `All four bounds agree in 4,980 cases.` |
| `python3 reproduce.py --scan` | `Wrote scan.csv for 5,748 sizes × 60 dates = 344,880 combinations.` |

RESULTS.md is a saved copy of the first command's output. "The note" in that output is the longer write-up of
this study, whose tables it prints; the forum topic on this study
([Delving Bitcoin, topic 3977](https://delvingbitcoin.org/t/how-much-of-the-utxo-set-could-pay-for-its-own-shrincs-spend/3977),
22 December 2026) quotes a part of them. `--verify` compares each computed figure with the figure printed in that
write-up.
`--bounds-check` tests the four band bounds against every small case by enumeration. `--scan` rewrites `scan.csv`,
one row for each signature size from 253 to 6,000 bytes.

The stateful range of 548 to 4,615 bytes in that output is quoted from the proposal's post; the
[implementation page](../../mixed-layers/impl/README.md) of this repository gives 4,619 for the greatest stateful
length. No table of RESULTS.md has a row at either figure.

## Data and reuse

- `data/bands.json`: the 15 amount bands at block 978,959, both ends inclusive. Data by
  [Bitview](https://bitview.space/), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), as archived by Hex
  Pax in [Rechecking Bitcoin’s four-day migration estimate](https://gist.github.com/anlan666/711de4b0dc6e3a93bcb83ff3dc5cd5c3).
  The bands were extracted and reformatted; the bounds are derived here. That archive also prices the same later
  spend at 548 and 5,777 bytes and bounds counts from band totals, for another question (how fast value could
  move).
- `data/daily.csv`: the median and 10th-percentile fee rates in sat/vB and the fees per block in BTC for the 60
  days, as displayed by Flash Finance US ([rates](https://flashfinanceusa.com/data/crypto/bitcoin-fee-rate/),
  [fees](https://flashfinanceusa.com/data/crypto/bitcoin-transaction-fees/)) on 19 December 2026. Both pages name
  mempool.space as the source of their data.
- `data/blocks_daily.csv`: for the same days, the number of blocks and the sums of their median rates and fees,
  from the public interface of [mempool.space](https://mempool.space/), read on 19 December 2026.

## Corrections

Open an issue in this repository. A correction is made by a new commit that says what changed.
