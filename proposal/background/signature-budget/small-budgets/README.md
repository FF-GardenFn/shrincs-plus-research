# Budgets below 2^20

**Question.** [A later reply in the forum topic (Delving Bitcoin topic 3454, post 5)](https://delvingbitcoin.org/t/3454/5)
by moonsettler points out that most people will not sign a hundred times in their lives, and asks for the best
case of the stateless construction on its own at 2^20. This folder runs [the budget study's](../) solver below
its published range, down to 2^11 signatures per key.

**Result (PAPER).** Smallest signature in bytes for the [mixed family](../../../mixed-layers/), at the 128-bit
reuse floor / the draft's reuse margin. Rule (i) holds every cost to the 2^40 draft's limits; rule (ii) allows
twice the signing work and stateless key generation.

| Signatures per key | Rule (i) | Rule (ii) |
|---|---:|---:|
| 2^20 | 3,527 / 3,607 | 3,397 / 3,397 |
| 2^18 | 3,429 / 3,461 | 3,205 / 3,253 |
| 2^16 | 3,221 / 3,285 | 3,061 / 3,125 |
| 2^14 | 3,093 / 3,125 | 2,933 / 3,029 |
| 2^12 | 2,981 / 3,013 | 2,885 / 2,901 |
| 2^11 | 2,901 / 2,981 | 2,869 / 2,885 |

Half of the draft's 5,777 bytes is 2,888. With twice the signing work it is reached at 2^12 signatures per key
at the 128-bit floor and at 2^11 with the draft's margin (2,885 bytes in both). At the draft's own costs the
smallest is 2,901 bytes at 2^11 and the 128-bit floor, 49.8% below the draft, and 2,981 bytes with the draft's
margin, 48.4% below. The draft's own construction re-tuned (the stock family) gives 3,281 to 4,001 bytes over
the same budgets; every cell is in [`results.tsv`](results.tsv).

## Signing past a small budget

A budget is a promise by the signer. The reuse term of three rule (ii) designs with the draft's margin, when the
key signs more than its budget:

| Budget | Bytes | At the budget | 2 times | 8 times | 32 times | 1,024 times |
|---|---:|---:|---:|---:|---:|---:|
| 2^11 | 2,885 | 130.3 bits | 128.4 | 123.6 | 117.2 | 91.2 |
| 2^16 | 3,125 | 131.0 bits | 127.8 | 119.5 | 108.5 | 71.9 |
| 2^20 | 3,397 | 130.8 bits | 125.1 | 111.5 | 95.3 | 51.4 |

Every signature made with the key counts, including those never broadcast and those made from a restored
backup.

## What the stateful part costs the stateless path

In the draft's reference code ([SHRINCS/shrincs-bip](https://github.com/SHRINCS/shrincs-bip), revision
`b9464f9`, `impl/shrincs.py`) the public key is the public seed, the stateless root and the stateful root, 16
bytes each, and a stateless signature is one tag byte followed by the hash-based signature; the stateful root
is also part of the message that the stateless path signs. A stateless key on its own would therefore have a
public key 16 bytes shorter and a signature 1 byte shorter. The sizes in this study include the tag byte, so
they already are the stateless construction.

## Method and limits

- The same solver, families, cost model, caps and checks as the study. `python3 -B small_budgets.py` recomputes
  the 48 cells (two families, two rules, two floors, six budgets) and compares them with `results.tsv`; the
  2^20 cells must equal the study's published ones. Each cell passes the closed-form reuse term, the lifetime
  bound on exhausting a counter or the filter, and the cost caps of its rule. It needs the pinned draft under
  `proposal/spec/` (see [`fetch_sources.py`](../../../fetch_sources.py)).
- Budgets under 2^11 are not reported. One of the solver's checks that its search grid omits nothing (a bound
  tied to the two-byte counters, in `checks.py`) no longer holds there.
- These are minima of the searched families under one classical accounting of one term, not a security proof.
  Other few-time schemes and shorter hash nodes are outside the search.
