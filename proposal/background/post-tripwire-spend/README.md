# What does it cost to spend after the tripwire?

At 1 sat/vB, [erickcestari](https://delvingbitcoin.org/t/3338/177) puts a stateless SHRINCS input at about
1,300 to 1,500 sats and says batching saves only about 12%. A holder spending one coin really does have nothing
to share. For a holder spending several coins, the answer depends on what each coin's script lets one signature do.

There are two phases in [the upgrade proposed by AntoineP and collaborators](https://delvingbitcoin.org/t/3338/1).
Before the tripwire, a holder can move a legacy coin with its elliptic-curve key. A covenant root can defer creating
individual outputs; a dated commitment can establish a claim before the coin moves. After the tripwire, suppose the
ECC leaf has been disabled. Coins already in the new output type can stay there, but spending them now requires the
post-quantum leaf. [BIP 360](https://gitlab.com/vnprc/covenant-pq-migration-analysis/-/blob/1bc1cbe686e7fc013e05f7640c7cc977e8e237e9/sources/bip-0360.mediawiki)
defines Pay-to-Merkle-Root (P2MR); it does not itself activate SHRINCS or any of the sharing rules below.

## One holder, one output

One owner sweeps all inputs into one P2MR output, with no change. The signature is the draft's 5,777-byte stateless
signature. Every input is eligible for the rule in its row. Sizes are virtual bytes, rounded once per transaction;
savings are a share of transaction weight. The arithmetic is checked. The witness encodings and eligibility are estimates.

| Spending rule and source | 1 input, vB | 20 inputs, vB | Weight saved at 20 |
|---|---:|---:|---:|
| One signature per input ([Mikhail Kudinov and Jonas Nick](https://delvingbitcoin.org/t/2158/1); [draft](https://github.com/SHRINCS/shrincs-bip/blob/b9464f9a06e7ffbf706b47fe8f33b23eb8b3c235/SHRINCS.md)) | 1,562 | 30,209 | 0% |
| [The shared certificate (this repository)](../../shared-certificate/): one key, grouped witness | 1,562 | 26,886 | 11.0% |
| OP_CC ([billymcbip](https://delvingbitcoin.org/t/2177/1)): identical scriptPubKeys | 1,562 | 2,668 | 91.2% |
| One recovery signature for a sweep ([gmaxwell](https://delvingbitcoin.org/t/2158/15)): common recovery key | 1,570 | 2,909 | 90.4% |
| OP_CIV ([Tadge Dryja, 1 Nov 2025](https://groups.google.com/g/bitcoindev/c/oFbEQb_DB3I)): addresses commit to earlier outpoints | 1,562 | 3,623 | 88.0% |
| Common-key leaves ([conduition, 1 Nov 2025](https://groups.google.com/g/bitcoindev/c/oFbEQb_DB3I)): 100 candidate keys | 1,562 | 4,039 | 86.6% |

OP_CC makes address reuse visible as soon as a payment arrives. The recovery key, outpoint links and common-key leaves
disclose the exercised relationship when the coins are spent. Each of those four rules needs a consensus change to
let one signature authorize the group. When only ten of twenty inputs qualify, they save about 41% to 43% of the weight.
For a single ordinary input the [5,131-byte design](../../mixed-layers/) gives 1,400 vB. With safe state, the draft
gives 254 vB on first use of an unbalanced tree and 295 vB after ten prior signatures.

**Where the 12% stands.** The shared certificate leaves all twenty signatures in place. Nineteen copies of 704 bytes,
less 83 bytes of framing, save 13,293 of 115,540 signature bytes: 11.5%, or 11.0% of this sweep's weight. Without a
grouped consensus witness the on-chain saving is zero. The larger savings in the table come from omitting whole
signatures. A group reduced to one signature has no second certificate to share.

## Network capacity

In [vnprc's snapshot and model](https://gitlab.com/vnprc/covenant-pq-migration-analysis/-/tree/1bc1cbe686e7fc013e05f7640c7cc977e8e237e9)
there are 161,657,794 modeled outputs at block 978,959. Suppose each has reached P2MR and now moves **once**, with
five inputs per owner and 144 full blocks of 4,000,000 weight units per day. A stateless signature per input takes
**1,704.6 full-block days**. The four rules that accept one signature per eligible sweep take **402.9 to 479.1 days**
at full eligibility. With a first-use stateful signature per input the figure is **237.1 days**, or **109.3** with
OP_CC. At half eligibility OP_CC's stateless figure rises from 402.9 to **1,379.2**: only two inputs in a five-input
sweep then share, and one of the two still signs.

These are capacity figures for every modeled coin moving once, not a deadline. A coin already protected by the new
leaf need not move when ECC is disabled. At one quarter of block capacity the times multiply by four.

## What must fit before the tripwire

At five inputs per owner, [vnprc's direct migration and covenant root](https://delvingbitcoin.org/t/3489/1) take
110.65 and 101.04 full-block days respectively. Both spend all the legacy inputs; the root defers the fanout.
[Jeremy Rubin](https://delvingbitcoin.org/t/2419/1) proposes committing to a future migration;
[jsalser](https://delvingbitcoin.org/t/2467/1) anchors a specific transaction; [besiktaspokemon's PQOP](https://delvingbitcoin.org/t/3306/1)
commits to a signed record for each outpoint. Their eligibility and reveal rules differ.

As an estimate, one 32-byte aggregate root per block for 180 days costs **0.008 full-block days** if the commitment
is an extra output on a transaction already being made (0.289 days with separately funded transactions). No coin
has moved. The modeled later proof adds 369 bytes per input for an indexed wallet opening, or up to 1,059 for PQOP
history and a transaction inclusion proof **above an already authorized spend**. A PQOP spend that must also add a
fresh PQ signature costs more; [the report](model/REPORT.md) and [reveal table](model/reveals.tsv) give both baselines.

## Assumptions and evidence

The estimated witnesses for each additional eligible input are 69 bytes for OP_CC, 118 for the recovery key, 270
for OP_CIV and 344 for common-key leaves. Different tree depths, paths or encodings change them. Eligibility is a
fraction of one holder's inputs; the snapshot does not identify owners or their wallet policies. Stateful examples
use an unbalanced depth-255 tree. The capacity calculation allows no packing loss or competing traffic. The
[parameters](model/parameters.json) and [report](model/REPORT.md) spell out the assumptions. This is cost accounting,
not a security analysis or a fee forecast.

The [ledger](LEDGER.md) records each proposal, its author, the consensus and wallet changes, who learns which links
and when, state requirements, objections and open decisions. For example, [shinobi's common SHRINCS backup key](https://delvingbitcoin.org/t/3338/120)
could support gmaxwell's sweep, but a common key alone does not authorize a group. Of the sharing and migration
mechanisms compared here, only the shared certificate is this repository's work.

From the repository root, with Python 3:

```sh
python3 -B proposal/fetch_sources.py --only vnprc
python3 -B proposal/background/post-tripwire-spend/model/model.py
python3 -B proposal/background/post-tripwire-spend/model/runbook.py render
python3 -B proposal/background/post-tripwire-spend/model/verify.py
```

For the offline replay we used `--only vnprc --from DIR` with the supplied source tree. It placed the 107 files in
the ignored `proposal/spec/vnprc/` cache and checked each against the [lock](../../../sources.lock.json).
The upstream code remains under [its MIT license](https://gitlab.com/vnprc/covenant-pq-migration-analysis/-/blob/1bc1cbe686e7fc013e05f7640c7cc977e8e237e9/LICENSE);
vnprc's original documentation and figures have [separate terms](https://gitlab.com/vnprc/covenant-pq-migration-analysis/-/blob/1bc1cbe686e7fc013e05f7640c7cc977e8e237e9/LICENSE-DOCS).
The model runs its 13 tests in a temporary copy and regenerates eight upstream numeric products byte for byte.
For one legacy input per participant it reproduces 149.2775 direct and 101.0392 covenant full-block days.

For the [one-input, two-output payment](https://delvingbitcoin.org/t/3446/3) it reproduces a 5,867-byte witness:
6,417 against 616 weight units for P2TR, 10.42 times the weight and 623 payments per block. A separate serializer
checks twelve transaction round trips. All four TSVs, the parameter snapshot and the analytical report match the
original study byte for byte. [RUNS.md](model/RUNS.md) retains the original observations and timings; its reproduction
paths have been adapted. The public replay always skips the optional upstream plots. The public checksum manifest
covers the fetcher and lock, model scripts, run records and outputs; the lock covers every upstream file.
In historical commands `out/` means the model directory and `inputs/vnprc/` means the pinned cache.
In the unchanged report, `tNNNN.txt` identifies Delving Bitcoin topic NNNN. The [ledger](LEDGER.md) links the
sources, including the dated mail and the draft; the two wire-size discussions are [3446/3](https://delvingbitcoin.org/t/3446/3)
and [2749/46](https://delvingbitcoin.org/t/2749/46).
