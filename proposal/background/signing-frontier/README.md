# Bytes against signing work

**Question.** For the draft's stateless path, how many signature bytes can be saved for each step of extra signing
work, when verification is judged by Bitcoin's own measures instead of the draft's verification limits? In the
benchmark thread (Delving Bitcoin topic 3446) it was argued that a stateless signature's witness already pays for its
verification under tapscript's validation budget, so that bytes, not verification, bind.

**Status.** PAPER: the scripts here reproduce every figure; no implementation of the designs found.

## Three verification rules

- **V0, the draft's limits:** average and maximum verification no worse than the draft's, as in the
  [mixed-layer study](../../mixed-layers/).
- **V1, block parity:** a block filled with the payment verifies in no more Schnorr-equivalents than a block of P2TR
  payments, at 197 compressions per Schnorr verification. Per signature: maximum verification compressions times
  payments per block at most 6,493 × 197.
- **V2, witness-paid:** each input's maximum verification fits the budget its witness buys, at 127 compressions per
  Schnorr-equivalent: 50 × maximum verification compressions at most 127 × (50 + 90 + signature bytes).

Under each rule, signing mean, signing 99th percentile and stateless key generation are each allowed at 1, 1.25, 1.5,
2, 3 and 4 times the draft's (1,707,229, 1,707,286 and 292,351 compressions). The reuse margin is held at least at the
draft's (+2.237718 bits) or at least at 0. Every other term of the studies' security accounting is unchanged.

The payment and verification figures are from the benchmark thread (Delving Bitcoin topic 3446), used as given and not
recomputed: a one-input, two-output depth-1 P2MR spend whose witness carries 90 bytes beyond the signature and whose
remainder weighs 550 weight units; a P2TR key-path payment of the same shape at 616 weight units, 6,493 of them in a
4,000,000-unit block; a validation budget of 50 plus the witness size per input and 50 per signature check; one
Schnorr verification as about 599 SHA-256 compressions with SHA-NI, 197 without and 127 by the draft's own figure; a
worst-case block today of about 80,000 Schnorr verifications.

## Result

Signature bytes at the draft's reuse floor; every row, with its parameters and costs, is in [frontier.tsv](frontier.tsv).

| Signing work allowed | V0, the draft's limits | V1, block parity | V2, witness-paid |
|---|---:|---:|---:|
| 1× (the draft's) | 5,131 | 5,099 | 4,925 |
| 1.25× | 5,035 | 4,987 | 4,749 |
| 1.5× | 5,019 | 4,939 | 4,685 |
| 2× | 4,809 | 4,809 | 4,539 |
| 3× | 4,585 | 4,585 | 4,363 |
| 4× | 4,505 | 4,505 | 4,265 |

The draft is 5,777 bytes. At the zero reuse floor every cell is equal or smaller (V2 at 1×: 4,879). The V0 column at
1× is the mixed-layer study's 5,131-byte design; the search recovers it, and the study's 5,115 bytes at the zero floor,
before anything else.

**What binds.** Found by searching for a shorter signature with caps removed ([sensitivity.tsv](sensitivity.tsv)), not
by how close a winner sits to its cap. Removing the signing 99th percentile alone admits a shorter signature in every
cell; removing only the signing mean or only key generation never does. Under V0 and V1 the verification cap also
binds at every budget. Under V2 it does not, except for one family (PORS) at three budgets (1.5×, 3× and 4×). None of
the rules stops buying bytes by 4×.

**What the witness-paid rule costs nodes.** V2 is generous to the signer and costly to nodes. Its 1× winner at the
draft floor verifies in 4,981 compressions every time (the draft: 1,578 on average, 2,792 at most); a block filled with
it costs 18,154 Schnorr-equivalents at 197, 2.8 times a block of P2TR payments (6,493). Its 4× winner costs 39,281, six
times. Both stay under the roughly 80,000 that a block can already demand in the worst case. V1 is the rule that keeps a
full block no slower to check than today's.

**Device time, an estimate.** kdmukai's measured stateless signing times at the draft's parameters, fastest build on
one core (Delving Bitcoin topic 3338, post 119): 1.93 s on a Raspberry Pi Zero 2 W, 3.91 s on a Pi Zero, 4.89 s on an
ESP32-P4, 5.79 s on an ESP32-S3, 7.71 s on an RP2350. Each is scaled linearly by mean signing compressions. On most
steps in the middle of the range, one extra second of signing on a Pi Zero 2 W buys about 140 to 150 bytes, and on an
RP2350 about 35 to 40 (every step in [REPORT.md](REPORT.md), per device in [marginals.tsv](marginals.tsv)). Hash work
dominates signing, but tree traversal, counter loops and caching are not scaled; real hardware can differ.

## How it was checked

- Before the wider search, the search reproduces the mixed-layer study's published rows at V0 and 1× (5,115 bytes with
  the 13-bit filter at the zero floor; 5,131 with the 11-bit filter at the draft floor) on verification, signing mean
  and 99th percentile, key generation and reuse, and every winner passes that study's independent audit.
- `verify_replay.py` regenerates all four outputs in a fresh interpreter and compares them byte for byte with the files
  here; `frontier.tsv` has SHA-256 `97c8e44a3279700d4f3cb7e5e4c8d654bdfddf74884d3e4fa09abd8a66934eb3`.
- Four rows (V1 at 1× at both floors, 5,099 bytes each; V2 at 1×, 4,879 and 4,925 bytes) were recomputed with
  `score` of the mixed-layer study's [model.py](../../mixed-layers/model.py), not with this folder's code: size,
  average and maximum verification, signing mean and 99th percentile, key generation and reuse margin agree exactly
  with `frontier.tsv`.

## Scope

Checksummed WOTS-TW and fixed-sum WOTS+C one-time signatures, homogeneous and mixed layers, padded digits, chain widths
of 1 to 8 bits, 3 to 17 layers of height 1 to 13, ordinary and filtered FORS; the
[stateless cost study](../stateless-costs/)'s PORS, direct-rank and dense grids screened in their original pairings.
Excluded because their security transfer is not established: linked rounds, the unused-subtree search, shortened nodes,
the challenge's board entries. No shared certificate, no cached tree, no new construction.

## What is not established

- **Security.** The figures are one classical accounting under the studies' model (ideal addressed hashes, independent
  uniform routes, 2^40 signatures per key), not a proof for any of these designs, and say nothing about a quantum
  attacker. The designs found here carry the same conjecture as the mixed-layer design
  ([the proposal note](../../README.md#what-is-not-established)).
- **Minimality.** The sizes are minima of the searched grids, not lower bounds for hash-based signatures.
- **Device time.** Scaled from measurements of the draft, not measured on these designs.
- **The thread's figures.** The payment shape, weights and verification rates are used as given.

## Files

| File | What |
|---|---|
| [REPORT.md](REPORT.md) | the full report, generated by the scripts: tables per rule and floor, marginal rates per device, assumptions |
| [frontier.tsv](frontier.tsv) | one row per rule, signing multiple and reuse floor: parameters, every cost, weight and block conversions |
| [marginals.tsv](marginals.tsv) | bytes saved per extra second of signing, per device and step |
| [sensitivity.tsv](sensitivity.tsv) | one shorter witness per minimal set of removed caps |
| [RUNS.md](RUNS.md) | how to reproduce, expected hashes, the search's coverage and the first run's command ledger |
| `check.py`, `solve.py`, `controls.py`, `diagnostics.py`, `render.py`, `reproduce.py`, `verify_replay.py` | the search, the comparator screens, the report and the replay |

From the repository root, after `python3 proposal/fetch_sources.py`:

```
python3 -B proposal/background/signing-frontier/reproduce.py
python3 -B proposal/background/signing-frontier/verify_replay.py
```

Each takes about 6 seconds. Python 3, standard library only.
