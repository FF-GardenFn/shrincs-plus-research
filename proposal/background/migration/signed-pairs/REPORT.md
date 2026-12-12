# Delivery after the signing window

**Restriction.** From the cutoff, the simulation requires prior enrollment for every native P2WPKH spend.
It blocks even an unenrolled output whose key has stayed hidden. We study exposed single-key inputs only.
The point of the comparison is how many instructions survive and what it costs to use them.

**Combined case, 1,000 starting coins.** 11 were spent normally. The first archive was forced down. 2 other copies were available. The orphaned tip covered 104 original inputs and was re-enrolled. Direct moves confirmed on time. Helpers delivered after cutoff. Costs are stateless / first-stateful.

| Approach | Protected at cutoff | Without owner, by cutoff / eventual | All moves, by cutoff / eventual | Lifetime vB, cohort | vB / starting coin |
| --- | --- | --- | --- | --- | --- |
| direct | 989 | 0 / 0 | 989 / 989 | 1,641,766 / 349,143 | 1,641.766 / 349.143 |
| fixed-one | 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0.000 / 0.000 |
| pairs-root | 989 | 0 / 989 | 0 / 989 | 1,886,283 / 593,660 | 1,886.283 / 593.660 |
| pairs-record | 989 | 0 / 989 | 0 / 989 | 1,835,228 / 542,605 | 1,835.228 / 542.605 |

**Simulation.** With exactly one designated withdrawal out of 128, direct and pairs each move 127. The fixed transaction moves 0. At N=1,000, forgoing repair in the combined case leaves 886 protected. Losing the sole archive leaves 886 protected and 0 delivered. With repair and the stated independent failure law, expected pair protection is 988.9704 and expected eventual delivery without another owner signature is 980.1. Protection is not conditional on having a broadcaster. The fixed row’s zero vB bought no completed move.

**Simulation.** In the baseline with 1,000 inputs, using a shared root costs 1,454 vB more than direct for the cohort with either later signature. In the late combined run the root openings alone use 242,305 vB. A public record costs more at enrollment but can cost less over the lifetime when every surviving pair opens late.

**Where the combined-case lifetime vB go.** Sponsor and proof columns are already inside assembly. Orphaned bytes are outside the active bill. Add them once for gross work on both branches.

| Approach | Active enrollment | Orphaned enrollment | Re-enrollment (in active) | Assembly incl. sponsor/proofs | Sponsor input+change, marginal vB | Root proofs, vB | Later spends, stateless / stateful |
| --- | --- | --- | --- | --- | --- | --- | --- |
| direct | 0 | 0 | 0 | 109,805 | 0 | 0 | 1,531,961 / 239,338 |
| fixed-one | 0 | 0 | 0 | 0 | 0 | 0 | 0 / 0 |
| pairs-root | 1,256 | 157 | 157 | 353,066 | 925 | 242,305 | 1,531,961 / 239,338 |
| pairs-record | 193,000 | 20,072 | 20,072 | 110,267 | 462.5 | 0 | 1,531,961 / 239,338 |

## Population, clock and accounting

- We take prefixes of 128, 1,000 and 10,000 simulated owners. Each has one input and a separate destination
  with only a post-quantum spending path. Values range uniformly over whole satoshis from 1,000,000 through
  10,000,000. Counts give each input equal weight. The [table](results.tsv) also records face values and net payouts.
- The seed is `migration-pairs/v1`. SHA-256 counter streams with separate labels and rejection sampling give
  integers from 0 through 3,199 for spends and 0 through 9 for site failures. We reuse the draws across methods,
  populations and stress levels. The probability law assumes independent withdrawals and independent sites.
  Each site has a copy of the **whole** archive, including the signed instructions and paths. Its availability
  is common to all inputs. A forced failure persists. No other copies are assumed.
- The first restricted height is C = 1,000,000. A timely move confirms below C. An enrollment must confirm
  no later than C minus 6. The last initial enrollment group is at C minus 8. Earlier groups occupy consecutive
  blocks, with up to 128 inputs per group in index order. A reorganization disconnects the final group before
  withdrawals. With repair enabled and an archive available, the helper replaces the entire group at C minus 7.
  These are synthetic heights. We do not roll back withdrawals or migrations.
- Direct signers can check the surviving inputs and sign fresh batches before C. There is no further signing
  round for fixed transactions or pairs. A helper can monitor enrollments before C even when delivery starts
  at C. We allow enough blocks for all batches that meet the weight and fee assumptions. There is no fee
  decline, competing package, private inclusion, partial fill or later rescue in the runs.
- Enrollment, including replacement, and presigning use 2 sat/vB. The execution floor of 2 or 20 sat/vB also
  applies to later spending. The direct and fixed bills divide among outputs with any remainder charged from
  the start in satoshi increments. Each funded carrier or pair assembly has a fresh 5,000,000 sat input with
  change. The no-sponsor case removes assembly funding only.
- Each completed migration incurs a separate later spend, one input to one P2MR output without change.
  Lifetime vB count confirmed enrollment, delivery and that later spend on the active chain. Gross totals
  also count the disconnected enrollment. We exclude funding the original inputs, acquiring payer liquidity,
  unrelated withdrawals, archive storage, traffic and further spending. The stateless and first stateful
  totals are alternatives.

**Counts.** P counts the union of timely moves and surviving inputs with qualifying active history.
H<sub>D</sub> counts moves without another owner signature by the deadline. H<sub>∞</sub> includes late
delivery. M<sub>D</sub> and M<sub>∞</sub> include direct moves too. `live_with_anchor` counts live inputs
with qualifying history just before execution. Early delivery can succeed even after the history disappears.
An enrollment can survive even when delivery fails.

## What validators would have to enforce

1. Reconstruct the pair at the current input index. Check the unspent outpoint, native program, scriptCode,
   amount, sequence, version, locktime, signature type, actual signature and compressed public key. Require
   the matching output at that index with its exact full amount and script. Check the old signature and reject
   duplicate spends. The [leaf](pairs.py) commits these fields with a domain, version, chain, cutoff, depth
   margin and fixed timing, destination and fee terms. The legacy signature does not authenticate arbitrary
   extra terms chosen later.
2. Require an active entry for each such input from C, including one presented as an ordinary spend. Index
   public records by outpoint and commitment, or require a branch to a recognized root at an eligible height.
   Remove spent entries with undo data. A concealed set of outpoints under a root cannot identify exceptions
   to an otherwise unrestricted spend rule. Selective enrollment needs a separate authenticated index or
   another mandatory proof.
3. Version 2, locktime 0 and sequence `0xfffffffe` permit early execution here. A private request to wait
   supplies no delay. An enforced delay could use a signed height locktime L and nonfinal sequence, with
   height greater than L for confirmation. Ordinary withdrawals before C invalidate the spent pair.
   In a fixed transaction a single stale input invalidates the entire group.
4. We use one authorized destination per input. Identical duplicate records add no authority. Under this
   rule different qualifying signed alternatives could compete until one spends the input. A concealed
   registration cannot establish priority over other concealed entries. We impose no recovery expiry.
   Disconnects undo history and spends. Recompute on connection. A replacement needs the new location
   and branch while time remains. A deeper rollback can leave no timely replacement.
5. Keep every input aligned with its full-value payout. The sponsor signs the final transaction including
   its own input and change and any proof outputs. A fixed ALL transaction cannot add this input or reduce
   an output without fresh signatures. Prearranged fee variants and child transactions are outside the comparison.

The [rule check](rulecheck.py) assumes a legacy-valid input and checks the additional lookup. It exercises a
new, valid signature paying a different script as well as altered fields, missing history and a disconnected
root. The [digest check](offline_migration_bip143_check.py) uses the [BIP 143](https://bips.dev/143/) P2WSH
example for type `0x83`. Its synthetic P2WPKH-style scriptCode uses the same digest rule. Two zero hashes
replace the other outpoints and sequences. The matching output hash remains, with no separate index.
ALL instead commits to complete input references, sequences and outputs. See the [design and prior work](README.md).

## What we price

We follow [vnprc’s comparison](https://delvingbitcoin.org/t/3489/1), including the
[assumptions](https://gitlab.com/vnprc/covenant-pq-migration-analysis/-/blob/main/docs/assumptions.md),
[results](https://gitlab.com/vnprc/covenant-pq-migration-analysis/-/blob/main/docs/results.md) and
[serialization conventions](https://gitlab.com/vnprc/covenant-pq-migration-analysis/-/blob/main/src/covenant_migration.py).
The [local serializer](wire.py) covers only these fixtures. [BIP 141](https://bips.dev/141/) gives four
weight units per stripped byte and one per witness byte, including marker and flag. Round up to whole vB
per transaction. CompactSize takes one byte below 253 and three through 65,535. We use the
[standard weight limit](https://github.com/bitcoin/bitcoin/blob/master/src/policy/policy.h) as a policy assumption.
Weights use the same representative signature length for every old input. The fixture signature lengths appear below.

| Item | Serialization | Charge |
|---|---|---|
| Native P2WPKH input | 36 byte outpoint, empty script length, 4 byte sequence. Stack count and two length prefixes with a 72 byte signature including type and 33 byte key | 41 stripped and 108 witness bytes, 272 WU |
| P2MR output | Value, length, version, push and 32 byte root | 43 vB |
| Owner input and output | Before transaction framing | 444 WU or 111 vB |
| Early sponsor | Same input with 31 byte change | 99 vB |
| Late sponsor | 41 stripped and 589 witness bytes plus 43 byte change | 925 WU or 231.25 vB |
| Shared framing | Version, counts and locktime plus marker and flag | 10.5 vB with short counts |
| Later witness | Stack count, signature with 3 byte length, 34 byte leaf with length, 1 byte control with length | Signature plus 41 bytes |
| Later transaction | 94 stripped bytes and marker and flag plus that witness | 6,196 or 967 WU, billed at 1,549 or 242 vB |

The [upgrade proposal](https://delvingbitcoin.org/t/3338/1), [mansonz’s first-use figures](https://delvingbitcoin.org/t/2749/46)
and [our size study](https://delvingbitcoin.org/t/3454/1) give the 5,777 and 548 byte signatures used here.
We assume a depth-zero [P2MR](https://bips.dev/360/) leaf with a 32 byte key and a check opcode.
There is no extra sighash byte, annex, hybrid signature or selector. Each stateful use assumes a fresh
key and reliable state. P2MR alone supplies no such signature check. See the [stack limits](https://bips.dev/342/)
and [conduition on handling large elements](https://delvingbitcoin.org/t/3128/1).

| Alternative | Serialized data | Charge |
|---|---|---|
| Root | OP_RETURN, direct push of 4 byte tag and 32 byte root | 47 vB output, 157 vB per occupied block with funding and change |
| Public record | OP_RETURN, direct push of 4 byte tag, 36 byte outpoint and 32 byte commitment | 83 vB output, 193 vB per enrollment |
| Late root proof | 4 byte tag, 4 byte height, 1 byte slot and 7 siblings of 32 bytes. OP_RETURN and PUSHDATA1 make a 236 byte script | 245 vB per delivery plus any change in the output count encoding |
| Late record | Reconstruct commitment and look up the outpoint | No separate proof bytes. Requires a persistent public index |

The ordered trees use domain-separated SHA-256 with empty hashes for vacant slots. We allow one tagged root
per occupied height. Root proof outputs follow the aligned outputs and sponsor change in input order.
Early execution needs no opening. Each enrollment transaction has a P2WPKH funding input and P2WPKH change.
We assume this change is allowed. Post-cutoff sponsorship instead uses the new spending path and change.
The public record exposes the full outpoint. It adapts [jsalser’s carrier](https://delvingbitcoin.org/t/2467/1).
The root adapts [besiktaspokemon’s timestamp](https://delvingbitcoin.org/t/3306/1). Neither reproduces the full proposal.

**Weight of the fixed transaction and direct batches.**

| Original N | One ALL WU | One ALL vsize | Weight policy | Fits a block<sup>1</sup> | Optimized direct txs | Direct WU | Direct billed vB | Direct WU/4 per owner |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 128 | 56,874 | 14,219 | yes | yes | 1 | 56,874 | 14,219 | 111.0820 |
| 1000 | 444,058 | 111,015 | no | yes | 2 | 444,100 | 111,026 | 111.0250 |
| 10000 | 4,440,058 | 1,110,015 | no | no | 12 | 4,440,680 | 1,110,176 | 111.0170 |

<sup>1</sup> [BIP 141](https://bips.dev/141/) limits block weight to 4,000,000 WU. Allow 4,000 WU for coinbase/other overhead in this illustrative otherwise-empty block. The 400,000 WU per transaction is vnprc’s policy assumption. A miner could take the middle batch directly. Removing only the policy limit gives N·u^N expected moved with an available archive, adequate fees and timely execution. The largest single transaction cannot fit even without the allowance. The separate fixed-standard rows pre-sign one ALL transaction per optimal standard group (no regrouping after dropout).

**Maximum participants with each serialized shape.**

| Shape | Max owners | WU at maximum | WU with one more |
| --- | --- | --- | --- |
| direct | 900 | 399,658 | 400,102 |
| early | 899 | 399,610 | 400,054 |
| root | 280 | 399,703 | 401,127 |
| record | 898 | 399,695 | 400,139 |

The early shape includes sponsorship. Root and record here denote *late* sponsored assembly.

## Scenarios and probabilities

**Scenario inputs and simulated outcomes.** Copies include unavailable sites. The probability q applies only to the remaining sites. Fee is in sat/vB at execution. Repair is conditional on a live archive. The single withdrawal is a fixed case.

| Case | Early p | Copies / forced | q | Pr(any up) | Sites up | Fee | Tip | Helpers | Sponsor | Spent at N=128 / 1,000 / 10,000 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| baseline | 0 | 1 / 0 | 0 | 1 | 1 | 2 | kept | timely | yes | 0 / 0 / 0 |
| exactly-one | one pinned | 1 / 0 | 0 | 1 | 1 | 2 | kept | timely | yes | 1 / 1 / 1 |
| spend-1in128 | 1/128 | 1 / 0 | 0 | 1 | 1 | 2 | kept | timely | yes | 3 / 11 / 78 |
| spend-1pct | 1/100 | 1 / 0 | 0 | 1 | 1 | 2 | kept | timely | yes | 3 / 11 / 93 |
| spend-5pct | 1/20 | 1 / 0 | 0 | 1 | 1 | 2 | kept | timely | yes | 10 / 43 / 506 |
| one-site-down | 0 | 1 / 1 | 0 | 0 | 0 | 2 | kept | timely | yes | 0 / 0 / 0 |
| three-one-down | 0 | 3 / 1 | 1/10 | 99/100 | 2 | 2 | kept | timely | yes | 0 / 0 / 0 |
| iid-one-site | 0 | 1 / 0 | 1/10 | 9/10 | 0 | 2 | kept | timely | yes | 0 / 0 / 0 |
| iid-three-sites | 0 | 3 / 0 | 1/10 | 999/1000 | 2 | 2 | kept | timely | yes | 0 / 0 / 0 |
| fee-rise | 0 | 1 / 0 | 0 | 1 | 1 | 20 | kept | timely | yes | 0 / 0 / 0 |
| no-sponsor | 0 | 1 / 0 | 0 | 1 | 1 | 2 | kept | timely | no | 0 / 0 / 0 |
| orphan | 0 | 1 / 0 | 0 | 1 | 1 | 2 | orphan | timely | yes | 0 / 0 / 0 |
| orphan-repair | 0 | 1 / 0 | 0 | 1 | 1 | 2 | repair | timely | yes | 0 / 0 / 0 |
| deadline-first | 0 | 1 / 0 | 0 | 1 | 1 | 2 | kept | late | yes | 0 / 0 / 0 |
| orphan-late | 0 | 1 / 0 | 0 | 1 | 1 | 2 | orphan | late | yes | 0 / 0 / 0 |
| combined | 1/100 | 3 / 1 | 1/10 | 99/100 | 2 | 20 | repair | late | yes | 3 / 11 / 93 |
| combined-no-repair | 1/100 | 3 / 1 | 1/10 | 99/100 | 2 | 20 | orphan | late | yes | 3 / 11 / 93 |
| combined-one-site | 1/100 | 1 / 1 | 1/10 | 0 | 0 | 20 | repair | late | yes | 3 / 11 / 93 |
| combined-timely | 1/100 | 3 / 1 | 1/10 | 99/100 | 2 | 20 | repair | timely | yes | 3 / 11 / 93 |
| combined-1in128 | 1/128 | 3 / 1 | 1/10 | 99/100 | 2 | 20 | repair | late | yes | 3 / 11 / 78 |
| combined-5pct | 1/20 | 3 / 1 | 1/10 | 99/100 | 2 | 20 | repair | late | yes | 10 / 43 / 506 |

Let N be the starting count, p the withdrawal probability, u = 1 − p, K the number of sites, f the forced
failures and q the failure probability of each remaining site. If K exceeds f the probability of an available
archive is a = 1 − q^(K−f). Otherwise a = 0. The live count L(k) of a prefix of k inputs is binomial with
mean ku. In the fixed withdrawal case subtract one if the group contains index 41.

- **Direct.** P = M = L(N) and H = 0.
- **Fixed.** A group of b inputs survives withdrawals with probability u^b, or u^(b−1) conditional on one
  particular member surviving. For groups passing the time, weight and fee tests the expected number moved
  is a times the sum of b × u^b. Conditional on availability and these tests, the probability of any success
  among disjoint groups is one minus the product of their failure probabilities. At p = 1% and N = 128,
  0.99^128 is about 0.27625. With the other tests satisfied this gives about 35.36 moves in expectation.
  A single transaction still succeeds or fails in full.
- **Pairs.** Let d be N less the size of any disconnected final group. With an archive let e equal N when
  repair is enabled and d otherwise. Without an archive P = L(d) and H = 0. With an archive but no sponsor
  P = L(e) and H = 0. With both, timely delivery moves L(N) and late delivery moves L(e). P equals the count
  moved in either case. Weight the two availability outcomes by a and 1 − a.
- **Cost.** For each possible live count k − j, sum the rounded sizes of the actual batches and weight by
  C(k,j) p^j u^(k−j). Evaluate a fixed withdrawal directly. For fixed groups multiply the presigned size by
  success probability. For pairs condition on archive availability first. Add initial enrollment less orphaned
  enrollment plus replacement, then assembly and the later spend times completed moves. Divide by N for
  cost per start. Per move divides all costs, including sunk enrollment, by completions. It is undefined at zero.

## Results by population

These are the seeded draws. Each expandable table gives the probability-weighted means separately.
The [full results](results.tsv) include integer costs, fees and exact probability expressions. The decimals
for the means are rounded. An entry of n/a means no completed move.

### 128 starting coins

| Case | Approach | P | H<sub>D</sub> | H<sub>∞</sub> | M<sub>D</sub> | M<sub>∞</sub> | Lifetime vB, stateless / stateful | Per start vB | Per moved vB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| baseline | direct | 128 | 0 | 0 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| baseline | fixed-one | 128 | 128 | 128 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| baseline | pairs-root | 128 | 128 | 128 | 128 | 128 | 212,747 / 45,451 | 1,662.086 / 355.086 | 1,662.086 / 355.086 |
| baseline | pairs-record | 128 | 128 | 128 | 128 | 128 | 237,294 / 69,998 | 1,853.859 / 546.859 | 1,853.859 / 546.859 |
| baseline | fixed-standard | 128 | 128 | 128 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| exactly-one | direct | 127 | 0 | 0 | 127 | 127 | 210,831 / 44,842 | 1,647.117 / 350.328 | 1,660.087 / 353.087 |
| exactly-one | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| exactly-one | pairs-root | 127 | 127 | 127 | 127 | 127 | 211,087 / 45,098 | 1,649.117 / 352.328 | 1,662.102 / 355.102 |
| exactly-one | pairs-record | 127 | 127 | 127 | 127 | 127 | 235,634 / 69,645 | 1,840.891 / 544.102 | 1,855.386 / 548.386 |
| exactly-one | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-1in128 | direct | 125 | 0 | 0 | 125 | 125 | 207,511 / 44,136 | 1,621.180 / 344.812 | 1,660.088 / 353.088 |
| spend-1in128 | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-1in128 | pairs-root | 125 | 125 | 125 | 125 | 125 | 207,767 / 44,392 | 1,623.180 / 346.812 | 1,662.136 / 355.136 |
| spend-1in128 | pairs-record | 125 | 125 | 125 | 125 | 125 | 232,314 / 68,939 | 1,814.953 / 538.586 | 1,858.512 / 551.512 |
| spend-1in128 | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-1pct | direct | 125 | 0 | 0 | 125 | 125 | 207,511 / 44,136 | 1,621.180 / 344.812 | 1,660.088 / 353.088 |
| spend-1pct | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-1pct | pairs-root | 125 | 125 | 125 | 125 | 125 | 207,767 / 44,392 | 1,623.180 / 346.812 | 1,662.136 / 355.136 |
| spend-1pct | pairs-record | 125 | 125 | 125 | 125 | 125 | 232,314 / 68,939 | 1,814.953 / 538.586 | 1,858.512 / 551.512 |
| spend-1pct | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-5pct | direct | 118 | 0 | 0 | 118 | 118 | 195,891 / 41,665 | 1,530.398 / 325.508 | 1,660.093 / 353.093 |
| spend-5pct | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-5pct | pairs-root | 118 | 118 | 118 | 118 | 118 | 196,147 / 41,921 | 1,532.398 / 327.508 | 1,662.263 / 355.263 |
| spend-5pct | pairs-record | 118 | 118 | 118 | 118 | 118 | 220,694 / 66,468 | 1,724.172 / 519.281 | 1,870.288 / 563.288 |
| spend-5pct | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| one-site-down | direct | 128 | 0 | 0 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| one-site-down | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| one-site-down | pairs-root | 128 | 0 | 0 | 0 | 0 | 157 / 157 | 1.227 / 1.227 | n/a / n/a |
| one-site-down | pairs-record | 128 | 0 | 0 | 0 | 0 | 24,704 / 24,704 | 193.000 / 193.000 | n/a / n/a |
| one-site-down | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| three-one-down | direct | 128 | 0 | 0 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| three-one-down | fixed-one | 128 | 128 | 128 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| three-one-down | pairs-root | 128 | 128 | 128 | 128 | 128 | 212,747 / 45,451 | 1,662.086 / 355.086 | 1,662.086 / 355.086 |
| three-one-down | pairs-record | 128 | 128 | 128 | 128 | 128 | 237,294 / 69,998 | 1,853.859 / 546.859 | 1,853.859 / 546.859 |
| three-one-down | fixed-standard | 128 | 128 | 128 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| iid-one-site | direct | 128 | 0 | 0 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| iid-one-site | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| iid-one-site | pairs-root | 128 | 0 | 0 | 0 | 0 | 157 / 157 | 1.227 / 1.227 | n/a / n/a |
| iid-one-site | pairs-record | 128 | 0 | 0 | 0 | 0 | 24,704 / 24,704 | 193.000 / 193.000 | n/a / n/a |
| iid-one-site | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| iid-three-sites | direct | 128 | 0 | 0 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| iid-three-sites | fixed-one | 128 | 128 | 128 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| iid-three-sites | pairs-root | 128 | 128 | 128 | 128 | 128 | 212,747 / 45,451 | 1,662.086 / 355.086 | 1,662.086 / 355.086 |
| iid-three-sites | pairs-record | 128 | 128 | 128 | 128 | 128 | 237,294 / 69,998 | 1,853.859 / 546.859 | 1,853.859 / 546.859 |
| iid-three-sites | fixed-standard | 128 | 128 | 128 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| fee-rise | direct | 128 | 0 | 0 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| fee-rise | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| fee-rise | pairs-root | 128 | 128 | 128 | 128 | 128 | 212,747 / 45,451 | 1,662.086 / 355.086 | 1,662.086 / 355.086 |
| fee-rise | pairs-record | 128 | 128 | 128 | 128 | 128 | 237,294 / 69,998 | 1,853.859 / 546.859 | 1,853.859 / 546.859 |
| fee-rise | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| no-sponsor | direct | 128 | 0 | 0 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| no-sponsor | fixed-one | 128 | 128 | 128 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| no-sponsor | pairs-root | 128 | 0 | 0 | 0 | 0 | 157 / 157 | 1.227 / 1.227 | n/a / n/a |
| no-sponsor | pairs-record | 128 | 0 | 0 | 0 | 0 | 24,704 / 24,704 | 193.000 / 193.000 | n/a / n/a |
| no-sponsor | fixed-standard | 128 | 128 | 128 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| orphan | direct | 128 | 0 | 0 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| orphan | fixed-one | 128 | 128 | 128 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| orphan | pairs-root | 128 | 128 | 128 | 128 | 128 | 212,590 / 45,294 | 1,660.859 / 353.859 | 1,660.859 / 353.859 |
| orphan | pairs-record | 128 | 128 | 128 | 128 | 128 | 212,590 / 45,294 | 1,660.859 / 353.859 | 1,660.859 / 353.859 |
| orphan | fixed-standard | 128 | 128 | 128 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| orphan-repair | direct | 128 | 0 | 0 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| orphan-repair | fixed-one | 128 | 128 | 128 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| orphan-repair | pairs-root | 128 | 128 | 128 | 128 | 128 | 212,747 / 45,451 | 1,662.086 / 355.086 | 1,662.086 / 355.086 |
| orphan-repair | pairs-record | 128 | 128 | 128 | 128 | 128 | 237,294 / 69,998 | 1,853.859 / 546.859 | 1,853.859 / 546.859 |
| orphan-repair | fixed-standard | 128 | 128 | 128 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| deadline-first | direct | 128 | 0 | 0 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| deadline-first | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| deadline-first | pairs-root | 128 | 0 | 128 | 0 | 128 | 244,241 / 76,945 | 1,908.133 / 601.133 | 1,908.133 / 601.133 |
| deadline-first | pairs-record | 128 | 0 | 128 | 0 | 128 | 237,426 / 70,130 | 1,854.891 / 547.891 | 1,854.891 / 547.891 |
| deadline-first | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| orphan-late | direct | 128 | 0 | 0 | 128 | 128 | 212,491 / 45,195 | 1,660.086 / 353.086 | 1,660.086 / 353.086 |
| orphan-late | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| orphan-late | pairs-root | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| orphan-late | pairs-record | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| orphan-late | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined | direct | 125 | 0 | 0 | 125 | 125 | 207,511 / 44,136 | 1,621.180 / 344.812 | 1,660.088 / 353.088 |
| combined | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined | pairs-root | 125 | 0 | 125 | 0 | 125 | 238,524 / 75,149 | 1,863.469 / 587.102 | 1,908.192 / 601.192 |
| combined | pairs-record | 125 | 0 | 125 | 0 | 125 | 232,446 / 69,071 | 1,815.984 / 539.617 | 1,859.568 / 552.568 |
| combined | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-no-repair | direct | 125 | 0 | 0 | 125 | 125 | 207,511 / 44,136 | 1,621.180 / 344.812 | 1,660.088 / 353.088 |
| combined-no-repair | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-no-repair | pairs-root | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-no-repair | pairs-record | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-no-repair | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-one-site | direct | 125 | 0 | 0 | 125 | 125 | 207,511 / 44,136 | 1,621.180 / 344.812 | 1,660.088 / 353.088 |
| combined-one-site | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-one-site | pairs-root | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-one-site | pairs-record | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-one-site | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-timely | direct | 125 | 0 | 0 | 125 | 125 | 207,511 / 44,136 | 1,621.180 / 344.812 | 1,660.088 / 353.088 |
| combined-timely | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-timely | pairs-root | 125 | 125 | 125 | 125 | 125 | 207,767 / 44,392 | 1,623.180 / 346.812 | 1,662.136 / 355.136 |
| combined-timely | pairs-record | 125 | 125 | 125 | 125 | 125 | 232,314 / 68,939 | 1,814.953 / 538.586 | 1,858.512 / 551.512 |
| combined-timely | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-1in128 | direct | 125 | 0 | 0 | 125 | 125 | 207,511 / 44,136 | 1,621.180 / 344.812 | 1,660.088 / 353.088 |
| combined-1in128 | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-1in128 | pairs-root | 125 | 0 | 125 | 0 | 125 | 238,524 / 75,149 | 1,863.469 / 587.102 | 1,908.192 / 601.192 |
| combined-1in128 | pairs-record | 125 | 0 | 125 | 0 | 125 | 232,446 / 69,071 | 1,815.984 / 539.617 | 1,859.568 / 552.568 |
| combined-1in128 | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-5pct | direct | 118 | 0 | 0 | 118 | 118 | 195,891 / 41,665 | 1,530.398 / 325.508 | 1,660.093 / 353.093 |
| combined-5pct | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-5pct | pairs-root | 118 | 0 | 118 | 0 | 118 | 225,189 / 70,963 | 1,759.289 / 554.398 | 1,908.381 / 601.381 |
| combined-5pct | pairs-record | 118 | 0 | 118 | 0 | 118 | 220,826 / 66,600 | 1,725.203 / 520.312 | 1,871.407 / 564.407 |
| combined-5pct | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |

### 1,000 starting coins

| Case | Approach | P | H<sub>D</sub> | H<sub>∞</sub> | M<sub>D</sub> | M<sub>∞</sub> | Lifetime vB, stateless / stateful | Per start vB | Per moved vB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| baseline | direct | 1000 | 0 | 0 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| baseline | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| baseline | pairs-root | 1000 | 1000 | 1000 | 1000 | 1000 | 1,661,480 / 354,480 | 1,661.480 / 354.480 | 1,661.480 / 354.480 |
| baseline | pairs-record | 1000 | 1000 | 1000 | 1000 | 1000 | 1,853,224 / 546,224 | 1,853.224 / 546.224 | 1,853.224 / 546.224 |
| baseline | fixed-standard | 1000 | 1000 | 1000 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| exactly-one | direct | 999 | 0 | 0 | 999 | 999 | 1,658,366 / 352,673 | 1,658.366 / 352.673 | 1,660.026 / 353.026 |
| exactly-one | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| exactly-one | pairs-root | 999 | 999 | 999 | 999 | 999 | 1,659,820 / 354,127 | 1,659.820 / 354.127 | 1,661.481 / 354.481 |
| exactly-one | pairs-record | 999 | 999 | 999 | 999 | 999 | 1,851,564 / 545,871 | 1,851.564 / 545.871 | 1,853.417 / 546.417 |
| exactly-one | fixed-standard | 100 | 100 | 100 | 100 | 100 | 166,011 / 35,311 | 166.011 / 35.311 | 1,660.110 / 353.110 |
| spend-1in128 | direct | 989 | 0 | 0 | 989 | 989 | 1,641,766 / 349,143 | 1,641.766 / 349.143 | 1,660.026 / 353.026 |
| spend-1in128 | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-1in128 | pairs-root | 989 | 989 | 989 | 989 | 989 | 1,643,220 / 350,597 | 1,643.220 / 350.597 | 1,661.496 / 354.496 |
| spend-1in128 | pairs-record | 989 | 989 | 989 | 989 | 989 | 1,834,964 / 542,341 | 1,834.964 / 542.341 | 1,855.373 / 548.373 |
| spend-1in128 | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-1pct | direct | 989 | 0 | 0 | 989 | 989 | 1,641,766 / 349,143 | 1,641.766 / 349.143 | 1,660.026 / 353.026 |
| spend-1pct | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-1pct | pairs-root | 989 | 989 | 989 | 989 | 989 | 1,643,220 / 350,597 | 1,643.220 / 350.597 | 1,661.496 / 354.496 |
| spend-1pct | pairs-record | 989 | 989 | 989 | 989 | 989 | 1,834,964 / 542,341 | 1,834.964 / 542.341 | 1,855.373 / 548.373 |
| spend-1pct | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-5pct | direct | 957 | 0 | 0 | 957 | 957 | 1,588,646 / 337,847 | 1,588.646 / 337.847 | 1,660.027 / 353.027 |
| spend-5pct | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-5pct | pairs-root | 957 | 957 | 957 | 957 | 957 | 1,590,100 / 339,301 | 1,590.100 / 339.301 | 1,661.546 / 354.546 |
| spend-5pct | pairs-record | 957 | 957 | 957 | 957 | 957 | 1,781,844 / 531,045 | 1,781.844 / 531.045 | 1,861.906 / 554.906 |
| spend-5pct | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| one-site-down | direct | 1000 | 0 | 0 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| one-site-down | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| one-site-down | pairs-root | 1000 | 0 | 0 | 0 | 0 | 1,256 / 1,256 | 1.256 / 1.256 | n/a / n/a |
| one-site-down | pairs-record | 1000 | 0 | 0 | 0 | 0 | 193,000 / 193,000 | 193.000 / 193.000 | n/a / n/a |
| one-site-down | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| three-one-down | direct | 1000 | 0 | 0 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| three-one-down | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| three-one-down | pairs-root | 1000 | 1000 | 1000 | 1000 | 1000 | 1,661,480 / 354,480 | 1,661.480 / 354.480 | 1,661.480 / 354.480 |
| three-one-down | pairs-record | 1000 | 1000 | 1000 | 1000 | 1000 | 1,853,224 / 546,224 | 1,853.224 / 546.224 | 1,853.224 / 546.224 |
| three-one-down | fixed-standard | 1000 | 1000 | 1000 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| iid-one-site | direct | 1000 | 0 | 0 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| iid-one-site | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| iid-one-site | pairs-root | 1000 | 0 | 0 | 0 | 0 | 1,256 / 1,256 | 1.256 / 1.256 | n/a / n/a |
| iid-one-site | pairs-record | 1000 | 0 | 0 | 0 | 0 | 193,000 / 193,000 | 193.000 / 193.000 | n/a / n/a |
| iid-one-site | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| iid-three-sites | direct | 1000 | 0 | 0 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| iid-three-sites | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| iid-three-sites | pairs-root | 1000 | 1000 | 1000 | 1000 | 1000 | 1,661,480 / 354,480 | 1,661.480 / 354.480 | 1,661.480 / 354.480 |
| iid-three-sites | pairs-record | 1000 | 1000 | 1000 | 1000 | 1000 | 1,853,224 / 546,224 | 1,853.224 / 546.224 | 1,853.224 / 546.224 |
| iid-three-sites | fixed-standard | 1000 | 1000 | 1000 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| fee-rise | direct | 1000 | 0 | 0 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| fee-rise | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| fee-rise | pairs-root | 1000 | 1000 | 1000 | 1000 | 1000 | 1,661,480 / 354,480 | 1,661.480 / 354.480 | 1,661.480 / 354.480 |
| fee-rise | pairs-record | 1000 | 1000 | 1000 | 1000 | 1000 | 1,853,224 / 546,224 | 1,853.224 / 546.224 | 1,853.224 / 546.224 |
| fee-rise | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| no-sponsor | direct | 1000 | 0 | 0 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| no-sponsor | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| no-sponsor | pairs-root | 1000 | 0 | 0 | 0 | 0 | 1,256 / 1,256 | 1.256 / 1.256 | n/a / n/a |
| no-sponsor | pairs-record | 1000 | 0 | 0 | 0 | 0 | 193,000 / 193,000 | 193.000 / 193.000 | n/a / n/a |
| no-sponsor | fixed-standard | 1000 | 1000 | 1000 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| orphan | direct | 1000 | 0 | 0 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| orphan | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| orphan | pairs-root | 1000 | 1000 | 1000 | 1000 | 1000 | 1,661,323 / 354,323 | 1,661.323 / 354.323 | 1,661.323 / 354.323 |
| orphan | pairs-record | 1000 | 1000 | 1000 | 1000 | 1000 | 1,833,152 / 526,152 | 1,833.152 / 526.152 | 1,833.152 / 526.152 |
| orphan | fixed-standard | 1000 | 1000 | 1000 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| orphan-repair | direct | 1000 | 0 | 0 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| orphan-repair | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| orphan-repair | pairs-root | 1000 | 1000 | 1000 | 1000 | 1000 | 1,661,480 / 354,480 | 1,661.480 / 354.480 | 1,661.480 / 354.480 |
| orphan-repair | pairs-record | 1000 | 1000 | 1000 | 1000 | 1000 | 1,853,224 / 546,224 | 1,853.224 / 546.224 | 1,853.224 / 546.224 |
| orphan-repair | fixed-standard | 1000 | 1000 | 1000 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| deadline-first | direct | 1000 | 0 | 0 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| deadline-first | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| deadline-first | pairs-root | 1000 | 0 | 1000 | 0 | 1000 | 1,907,238 / 600,238 | 1,907.238 / 600.238 | 1,907.238 / 600.238 |
| deadline-first | pairs-record | 1000 | 0 | 1000 | 0 | 1000 | 1,853,488 / 546,488 | 1,853.488 / 546.488 | 1,853.488 / 546.488 |
| deadline-first | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| orphan-late | direct | 1000 | 0 | 0 | 1000 | 1000 | 1,660,026 / 353,026 | 1,660.026 / 353.026 | 1,660.026 / 353.026 |
| orphan-late | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| orphan-late | pairs-root | 896 | 0 | 896 | 0 | 896 | 1,708,959 / 537,887 | 1,708.959 / 537.887 | 1,907.320 / 600.320 |
| orphan-late | pairs-record | 896 | 0 | 896 | 0 | 896 | 1,660,534 / 489,462 | 1,660.534 / 489.462 | 1,853.275 / 546.275 |
| orphan-late | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined | direct | 989 | 0 | 0 | 989 | 989 | 1,641,766 / 349,143 | 1,641.766 / 349.143 | 1,660.026 / 353.026 |
| combined | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined | pairs-root | 989 | 0 | 989 | 0 | 989 | 1,886,283 / 593,660 | 1,886.283 / 593.660 | 1,907.263 / 600.263 |
| combined | pairs-record | 989 | 0 | 989 | 0 | 989 | 1,835,228 / 542,605 | 1,835.228 / 542.605 | 1,855.640 / 548.640 |
| combined | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-no-repair | direct | 989 | 0 | 0 | 989 | 989 | 1,641,766 / 349,143 | 1,641.766 / 349.143 | 1,660.026 / 353.026 |
| combined-no-repair | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-no-repair | pairs-root | 886 | 0 | 886 | 0 | 886 | 1,689,909 / 531,907 | 1,689.909 / 531.907 | 1,907.347 / 600.347 |
| combined-no-repair | pairs-record | 886 | 0 | 886 | 0 | 886 | 1,643,934 / 485,932 | 1,643.934 / 485.932 | 1,855.456 / 548.456 |
| combined-no-repair | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-one-site | direct | 989 | 0 | 0 | 989 | 989 | 1,641,766 / 349,143 | 1,641.766 / 349.143 | 1,660.026 / 353.026 |
| combined-one-site | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-one-site | pairs-root | 886 | 0 | 0 | 0 | 0 | 1,099 / 1,099 | 1.099 / 1.099 | n/a / n/a |
| combined-one-site | pairs-record | 886 | 0 | 0 | 0 | 0 | 172,928 / 172,928 | 172.928 / 172.928 | n/a / n/a |
| combined-one-site | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-timely | direct | 989 | 0 | 0 | 989 | 989 | 1,641,766 / 349,143 | 1,641.766 / 349.143 | 1,660.026 / 353.026 |
| combined-timely | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-timely | pairs-root | 989 | 989 | 989 | 989 | 989 | 1,643,220 / 350,597 | 1,643.220 / 350.597 | 1,661.496 / 354.496 |
| combined-timely | pairs-record | 989 | 989 | 989 | 989 | 989 | 1,834,964 / 542,341 | 1,834.964 / 542.341 | 1,855.373 / 548.373 |
| combined-timely | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-1in128 | direct | 989 | 0 | 0 | 989 | 989 | 1,641,766 / 349,143 | 1,641.766 / 349.143 | 1,660.026 / 353.026 |
| combined-1in128 | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-1in128 | pairs-root | 989 | 0 | 989 | 0 | 989 | 1,886,283 / 593,660 | 1,886.283 / 593.660 | 1,907.263 / 600.263 |
| combined-1in128 | pairs-record | 989 | 0 | 989 | 0 | 989 | 1,835,228 / 542,605 | 1,835.228 / 542.605 | 1,855.640 / 548.640 |
| combined-1in128 | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-5pct | direct | 957 | 0 | 0 | 957 | 957 | 1,588,646 / 337,847 | 1,588.646 / 337.847 | 1,660.027 / 353.027 |
| combined-5pct | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-5pct | pairs-root | 957 | 0 | 957 | 0 | 957 | 1,825,321 / 574,522 | 1,825.321 / 574.522 | 1,907.336 / 600.336 |
| combined-5pct | pairs-record | 957 | 0 | 957 | 0 | 957 | 1,782,108 / 531,309 | 1,782.108 / 531.309 | 1,862.182 / 555.182 |
| combined-5pct | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |

### 10,000 starting coins

| Case | Approach | P | H<sub>D</sub> | H<sub>∞</sub> | M<sub>D</sub> | M<sub>∞</sub> | Lifetime vB, stateless / stateful | Per start vB | Per moved vB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| baseline | direct | 10000 | 0 | 0 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| baseline | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| baseline | pairs-root | 10000 | 10000 | 10000 | 10000 | 10000 | 16,613,767 / 3,543,767 | 1,661.377 / 354.377 | 1,661.377 / 354.377 |
| baseline | pairs-record | 10000 | 10000 | 10000 | 10000 | 10000 | 18,531,364 / 5,461,364 | 1,853.136 / 546.136 | 1,853.136 / 546.136 |
| baseline | fixed-standard | 10000 | 10000 | 10000 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| exactly-one | direct | 9999 | 0 | 0 | 9999 | 9999 | 16,598,516 / 3,529,823 | 1,659.852 / 352.982 | 1,660.018 / 353.018 |
| exactly-one | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| exactly-one | pairs-root | 9999 | 9999 | 9999 | 9999 | 9999 | 16,612,107 / 3,543,414 | 1,661.211 / 354.341 | 1,661.377 / 354.377 |
| exactly-one | pairs-record | 9999 | 9999 | 9999 | 9999 | 9999 | 18,529,704 / 5,461,011 | 1,852.970 / 546.101 | 1,853.156 / 546.156 |
| exactly-one | fixed-standard | 9100 | 9100 | 9100 | 9100 | 9100 | 15,106,161 / 3,212,461 | 1,510.616 / 321.246 | 1,660.018 / 353.018 |
| spend-1in128 | direct | 9922 | 0 | 0 | 9922 | 9922 | 16,470,696 / 3,502,642 | 1,647.070 / 350.264 | 1,660.018 / 353.018 |
| spend-1in128 | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-1in128 | pairs-root | 9922 | 9922 | 9922 | 9922 | 9922 | 16,484,287 / 3,516,233 | 1,648.429 / 351.623 | 1,661.388 / 354.388 |
| spend-1in128 | pairs-record | 9922 | 9922 | 9922 | 9922 | 9922 | 18,401,884 / 5,433,830 | 1,840.188 / 543.383 | 1,854.655 / 547.655 |
| spend-1in128 | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-1pct | direct | 9907 | 0 | 0 | 9907 | 9907 | 16,445,796 / 3,497,347 | 1,644.580 / 349.735 | 1,660.018 / 353.018 |
| spend-1pct | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-1pct | pairs-root | 9907 | 9907 | 9907 | 9907 | 9907 | 16,459,387 / 3,510,938 | 1,645.939 / 351.094 | 1,661.390 / 354.390 |
| spend-1pct | pairs-record | 9907 | 9907 | 9907 | 9907 | 9907 | 18,376,984 / 5,428,535 | 1,837.698 / 542.854 | 1,854.949 / 547.949 |
| spend-1pct | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-5pct | direct | 9494 | 0 | 0 | 9494 | 9494 | 15,760,205 / 3,351,547 | 1,576.020 / 335.155 | 1,660.017 / 353.017 |
| spend-5pct | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| spend-5pct | pairs-root | 9494 | 9494 | 9494 | 9494 | 9494 | 15,773,697 / 3,365,039 | 1,577.370 / 336.504 | 1,661.438 / 354.438 |
| spend-5pct | pairs-record | 9494 | 9494 | 9494 | 9494 | 9494 | 17,691,294 / 5,282,636 | 1,769.129 / 528.264 | 1,863.418 / 556.418 |
| spend-5pct | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| one-site-down | direct | 10000 | 0 | 0 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| one-site-down | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| one-site-down | pairs-root | 10000 | 0 | 0 | 0 | 0 | 12,403 / 12,403 | 1.240 / 1.240 | n/a / n/a |
| one-site-down | pairs-record | 10000 | 0 | 0 | 0 | 0 | 1,930,000 / 1,930,000 | 193.000 / 193.000 | n/a / n/a |
| one-site-down | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| three-one-down | direct | 10000 | 0 | 0 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| three-one-down | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| three-one-down | pairs-root | 10000 | 10000 | 10000 | 10000 | 10000 | 16,613,767 / 3,543,767 | 1,661.377 / 354.377 | 1,661.377 / 354.377 |
| three-one-down | pairs-record | 10000 | 10000 | 10000 | 10000 | 10000 | 18,531,364 / 5,461,364 | 1,853.136 / 546.136 | 1,853.136 / 546.136 |
| three-one-down | fixed-standard | 10000 | 10000 | 10000 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| iid-one-site | direct | 10000 | 0 | 0 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| iid-one-site | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| iid-one-site | pairs-root | 10000 | 0 | 0 | 0 | 0 | 12,403 / 12,403 | 1.240 / 1.240 | n/a / n/a |
| iid-one-site | pairs-record | 10000 | 0 | 0 | 0 | 0 | 1,930,000 / 1,930,000 | 193.000 / 193.000 | n/a / n/a |
| iid-one-site | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| iid-three-sites | direct | 10000 | 0 | 0 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| iid-three-sites | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| iid-three-sites | pairs-root | 10000 | 10000 | 10000 | 10000 | 10000 | 16,613,767 / 3,543,767 | 1,661.377 / 354.377 | 1,661.377 / 354.377 |
| iid-three-sites | pairs-record | 10000 | 10000 | 10000 | 10000 | 10000 | 18,531,364 / 5,461,364 | 1,853.136 / 546.136 | 1,853.136 / 546.136 |
| iid-three-sites | fixed-standard | 10000 | 10000 | 10000 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| fee-rise | direct | 10000 | 0 | 0 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| fee-rise | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| fee-rise | pairs-root | 10000 | 10000 | 10000 | 10000 | 10000 | 16,613,767 / 3,543,767 | 1,661.377 / 354.377 | 1,661.377 / 354.377 |
| fee-rise | pairs-record | 10000 | 10000 | 10000 | 10000 | 10000 | 18,531,364 / 5,461,364 | 1,853.136 / 546.136 | 1,853.136 / 546.136 |
| fee-rise | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| no-sponsor | direct | 10000 | 0 | 0 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| no-sponsor | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| no-sponsor | pairs-root | 10000 | 0 | 0 | 0 | 0 | 12,403 / 12,403 | 1.240 / 1.240 | n/a / n/a |
| no-sponsor | pairs-record | 10000 | 0 | 0 | 0 | 0 | 1,930,000 / 1,930,000 | 193.000 / 193.000 | n/a / n/a |
| no-sponsor | fixed-standard | 10000 | 10000 | 10000 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| orphan | direct | 10000 | 0 | 0 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| orphan | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| orphan | pairs-root | 10000 | 10000 | 10000 | 10000 | 10000 | 16,613,610 / 3,543,610 | 1,661.361 / 354.361 | 1,661.361 / 354.361 |
| orphan | pairs-record | 10000 | 10000 | 10000 | 10000 | 10000 | 18,528,276 / 5,458,276 | 1,852.828 / 545.828 | 1,852.828 / 545.828 |
| orphan | fixed-standard | 10000 | 10000 | 10000 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| orphan-repair | direct | 10000 | 0 | 0 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| orphan-repair | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| orphan-repair | pairs-root | 10000 | 10000 | 10000 | 10000 | 10000 | 16,613,767 / 3,543,767 | 1,661.377 / 354.377 | 1,661.377 / 354.377 |
| orphan-repair | pairs-record | 10000 | 10000 | 10000 | 10000 | 10000 | 18,531,364 / 5,461,364 | 1,853.136 / 546.136 | 1,853.136 / 546.136 |
| orphan-repair | fixed-standard | 10000 | 10000 | 10000 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| deadline-first | direct | 10000 | 0 | 0 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| deadline-first | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| deadline-first | pairs-root | 10000 | 0 | 10000 | 0 | 10000 | 19,071,257 / 6,001,257 | 1,907.126 / 600.126 | 1,907.126 / 600.126 |
| deadline-first | pairs-record | 10000 | 0 | 10000 | 0 | 10000 | 18,532,948 / 5,462,948 | 1,853.295 / 546.295 | 1,853.295 / 546.295 |
| deadline-first | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| orphan-late | direct | 10000 | 0 | 0 | 10000 | 10000 | 16,600,176 / 3,530,176 | 1,660.018 / 353.018 | 1,660.018 / 353.018 |
| orphan-late | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| orphan-late | pairs-root | 9984 | 0 | 9984 | 0 | 9984 | 19,040,620 / 5,991,532 | 1,904.062 / 599.153 | 1,907.113 / 600.113 |
| orphan-late | pairs-record | 9984 | 0 | 9984 | 0 | 9984 | 18,503,300 / 5,454,212 | 1,850.330 / 545.421 | 1,853.295 / 546.295 |
| orphan-late | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined | direct | 9907 | 0 | 0 | 9907 | 9907 | 16,445,796 / 3,497,347 | 1,644.580 / 349.735 | 1,660.018 / 353.018 |
| combined | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined | pairs-root | 9907 | 0 | 9907 | 0 | 9907 | 18,894,090 / 5,945,641 | 1,889.409 / 594.564 | 1,907.145 / 600.145 |
| combined | pairs-record | 9907 | 0 | 9907 | 0 | 9907 | 18,378,568 / 5,430,119 | 1,837.857 / 543.012 | 1,855.109 / 548.109 |
| combined | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-no-repair | direct | 9907 | 0 | 0 | 9907 | 9907 | 16,445,796 / 3,497,347 | 1,644.580 / 349.735 | 1,660.018 / 353.018 |
| combined-no-repair | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-no-repair | pairs-root | 9891 | 0 | 9891 | 0 | 9891 | 18,863,453 / 5,935,916 | 1,886.345 / 593.592 | 1,907.133 / 600.133 |
| combined-no-repair | pairs-record | 9891 | 0 | 9891 | 0 | 9891 | 18,348,920 / 5,421,383 | 1,834.892 / 542.138 | 1,855.113 / 548.113 |
| combined-no-repair | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-one-site | direct | 9907 | 0 | 0 | 9907 | 9907 | 16,445,796 / 3,497,347 | 1,644.580 / 349.735 | 1,660.018 / 353.018 |
| combined-one-site | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-one-site | pairs-root | 9891 | 0 | 0 | 0 | 0 | 12,246 / 12,246 | 1.225 / 1.225 | n/a / n/a |
| combined-one-site | pairs-record | 9891 | 0 | 0 | 0 | 0 | 1,926,912 / 1,926,912 | 192.691 / 192.691 | n/a / n/a |
| combined-one-site | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-timely | direct | 9907 | 0 | 0 | 9907 | 9907 | 16,445,796 / 3,497,347 | 1,644.580 / 349.735 | 1,660.018 / 353.018 |
| combined-timely | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-timely | pairs-root | 9907 | 9907 | 9907 | 9907 | 9907 | 16,459,387 / 3,510,938 | 1,645.939 / 351.094 | 1,661.390 / 354.390 |
| combined-timely | pairs-record | 9907 | 9907 | 9907 | 9907 | 9907 | 18,376,984 / 5,428,535 | 1,837.698 / 542.854 | 1,854.949 / 547.949 |
| combined-timely | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-1in128 | direct | 9922 | 0 | 0 | 9922 | 9922 | 16,470,696 / 3,502,642 | 1,647.070 / 350.264 | 1,660.018 / 353.018 |
| combined-1in128 | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-1in128 | pairs-root | 9922 | 0 | 9922 | 0 | 9922 | 18,922,665 / 5,954,611 | 1,892.266 / 595.461 | 1,907.142 / 600.142 |
| combined-1in128 | pairs-record | 9922 | 0 | 9922 | 0 | 9922 | 18,403,468 / 5,435,414 | 1,840.347 / 543.541 | 1,854.814 / 547.814 |
| combined-1in128 | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-5pct | direct | 9494 | 0 | 0 | 9494 | 9494 | 15,760,205 / 3,351,547 | 1,576.020 / 335.155 | 1,660.017 / 353.017 |
| combined-5pct | fixed-one | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |
| combined-5pct | pairs-root | 9494 | 0 | 9494 | 0 | 9494 | 18,106,837 / 5,698,179 | 1,810.684 / 569.818 | 1,907.187 / 600.187 |
| combined-5pct | pairs-record | 9494 | 0 | 9494 | 0 | 9494 | 17,692,746 / 5,284,088 | 1,769.275 / 528.409 | 1,863.571 / 556.571 |
| combined-5pct | fixed-standard | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0.000 / 0.000 | n/a / n/a |

<details><summary>Probability-weighted means, 128 original coins</summary>

| Case | Approach | E[P] | E[H by cutoff] | E[H eventual] | E[M eventual] | E[lifetime cohort vB], stateless / stateful |
| --- | --- | --- | --- | --- | --- | --- |
| baseline | direct | 128 | 0 | 0 | 128 | 212,491 / 45,195 |
| baseline | fixed-one | 128 | 128 | 128 | 128 | 212,491 / 45,195 |
| baseline | pairs-root | 128 | 128 | 128 | 128 | 212,747 / 45,451 |
| baseline | pairs-record | 128 | 128 | 128 | 128 | 237,294 / 69,998 |
| baseline | fixed-standard | 128 | 128 | 128 | 128 | 212,491 / 45,195 |
| exactly-one | direct | 127 | 0 | 0 | 127 | 210,831 / 44,842 |
| exactly-one | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| exactly-one | pairs-root | 127 | 127 | 127 | 127 | 211,087 / 45,098 |
| exactly-one | pairs-record | 127 | 127 | 127 | 127 | 235,634 / 69,645 |
| exactly-one | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| spend-1in128 | direct | 127 | 0 | 0 | 127 | 210,831 / 44,842 |
| spend-1in128 | fixed-one | 46.904 | 46.904 | 46.904 | 46.904 | 77,864.7167 / 16,561.1526 |
| spend-1in128 | pairs-root | 127 | 127 | 127 | 127 | 211,087 / 45,098 |
| spend-1in128 | pairs-record | 127 | 127 | 127 | 127 | 235,634 / 69,645 |
| spend-1in128 | fixed-standard | 46.904 | 46.904 | 46.904 | 46.904 | 77,864.7167 / 16,561.1526 |
| spend-1pct | direct | 126.72 | 0 | 0 | 126.72 | 210,366.2 / 44,743.16 |
| spend-1pct | fixed-one | 35.3602 | 35.3602 | 35.3602 | 35.3602 | 58,700.9931 / 12,485.1941 |
| spend-1pct | pairs-root | 126.72 | 126.72 | 126.72 | 126.72 | 210,622.2 / 44,999.16 |
| spend-1pct | pairs-record | 126.72 | 126.72 | 126.72 | 126.72 | 235,169.2 / 69,546.16 |
| spend-1pct | fixed-standard | 35.3602 | 35.3602 | 35.3602 | 35.3602 | 58,700.9931 / 12,485.1941 |
| spend-5pct | direct | 121.6 | 0 | 0 | 121.6 | 201,867 / 42,935.8 |
| spend-5pct | fixed-one | 0.1802 | 0.1802 | 0.1802 | 0.1802 | 299.2003 / 63.6373 |
| spend-5pct | pairs-root | 121.6 | 121.6 | 121.6 | 121.6 | 202,123 / 43,191.8 |
| spend-5pct | pairs-record | 121.6 | 121.6 | 121.6 | 121.6 | 226,670 / 67,738.8 |
| spend-5pct | fixed-standard | 0.1802 | 0.1802 | 0.1802 | 0.1802 | 299.2003 / 63.6373 |
| one-site-down | direct | 128 | 0 | 0 | 128 | 212,491 / 45,195 |
| one-site-down | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| one-site-down | pairs-root | 128 | 0 | 0 | 0 | 157 / 157 |
| one-site-down | pairs-record | 128 | 0 | 0 | 0 | 24,704 / 24,704 |
| one-site-down | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| three-one-down | direct | 128 | 0 | 0 | 128 | 212,491 / 45,195 |
| three-one-down | fixed-one | 126.72 | 126.72 | 126.72 | 126.72 | 210,366.09 / 44,743.05 |
| three-one-down | pairs-root | 128 | 126.72 | 126.72 | 126.72 | 210,621.1 / 44,998.06 |
| three-one-down | pairs-record | 128 | 126.72 | 126.72 | 126.72 | 235,168.1 / 69,545.06 |
| three-one-down | fixed-standard | 126.72 | 126.72 | 126.72 | 126.72 | 210,366.09 / 44,743.05 |
| iid-one-site | direct | 128 | 0 | 0 | 128 | 212,491 / 45,195 |
| iid-one-site | fixed-one | 115.2 | 115.2 | 115.2 | 115.2 | 191,241.9 / 40,675.5 |
| iid-one-site | pairs-root | 128 | 115.2 | 115.2 | 115.2 | 191,488 / 40,921.6 |
| iid-one-site | pairs-record | 128 | 115.2 | 115.2 | 115.2 | 216,035 / 65,468.6 |
| iid-one-site | fixed-standard | 115.2 | 115.2 | 115.2 | 115.2 | 191,241.9 / 40,675.5 |
| iid-three-sites | direct | 128 | 0 | 0 | 128 | 212,491 / 45,195 |
| iid-three-sites | fixed-one | 127.872 | 127.872 | 127.872 | 127.872 | 212,278.509 / 45,149.805 |
| iid-three-sites | pairs-root | 128 | 127.872 | 127.872 | 127.872 | 212,534.41 / 45,405.706 |
| iid-three-sites | pairs-record | 128 | 127.872 | 127.872 | 127.872 | 237,081.41 / 69,952.706 |
| iid-three-sites | fixed-standard | 127.872 | 127.872 | 127.872 | 127.872 | 212,278.509 / 45,149.805 |
| fee-rise | direct | 128 | 0 | 0 | 128 | 212,491 / 45,195 |
| fee-rise | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| fee-rise | pairs-root | 128 | 128 | 128 | 128 | 212,747 / 45,451 |
| fee-rise | pairs-record | 128 | 128 | 128 | 128 | 237,294 / 69,998 |
| fee-rise | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| no-sponsor | direct | 128 | 0 | 0 | 128 | 212,491 / 45,195 |
| no-sponsor | fixed-one | 128 | 128 | 128 | 128 | 212,491 / 45,195 |
| no-sponsor | pairs-root | 128 | 0 | 0 | 0 | 157 / 157 |
| no-sponsor | pairs-record | 128 | 0 | 0 | 0 | 24,704 / 24,704 |
| no-sponsor | fixed-standard | 128 | 128 | 128 | 128 | 212,491 / 45,195 |
| orphan | direct | 128 | 0 | 0 | 128 | 212,491 / 45,195 |
| orphan | fixed-one | 128 | 128 | 128 | 128 | 212,491 / 45,195 |
| orphan | pairs-root | 128 | 128 | 128 | 128 | 212,590 / 45,294 |
| orphan | pairs-record | 128 | 128 | 128 | 128 | 212,590 / 45,294 |
| orphan | fixed-standard | 128 | 128 | 128 | 128 | 212,491 / 45,195 |
| orphan-repair | direct | 128 | 0 | 0 | 128 | 212,491 / 45,195 |
| orphan-repair | fixed-one | 128 | 128 | 128 | 128 | 212,491 / 45,195 |
| orphan-repair | pairs-root | 128 | 128 | 128 | 128 | 212,747 / 45,451 |
| orphan-repair | pairs-record | 128 | 128 | 128 | 128 | 237,294 / 69,998 |
| orphan-repair | fixed-standard | 128 | 128 | 128 | 128 | 212,491 / 45,195 |
| deadline-first | direct | 128 | 0 | 0 | 128 | 212,491 / 45,195 |
| deadline-first | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| deadline-first | pairs-root | 128 | 0 | 128 | 128 | 244,241 / 76,945 |
| deadline-first | pairs-record | 128 | 0 | 128 | 128 | 237,426 / 70,130 |
| deadline-first | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| orphan-late | direct | 128 | 0 | 0 | 128 | 212,491 / 45,195 |
| orphan-late | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| orphan-late | pairs-root | 0 | 0 | 0 | 0 | 0 / 0 |
| orphan-late | pairs-record | 0 | 0 | 0 | 0 | 0 / 0 |
| orphan-late | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined | direct | 126.72 | 0 | 0 | 126.72 | 210,366.2 / 44,743.16 |
| combined | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined | pairs-root | 125.4528 | 0 | 125.4528 | 125.4528 | 239,384.3018 / 75,417.4922 |
| combined | pairs-record | 125.4528 | 0 | 125.4528 | 125.4528 | 232,948.188 / 68,981.3784 |
| combined | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-no-repair | direct | 126.72 | 0 | 0 | 126.72 | 210,366.2 / 44,743.16 |
| combined-no-repair | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-no-repair | pairs-root | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-no-repair | pairs-record | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-no-repair | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-one-site | direct | 126.72 | 0 | 0 | 126.72 | 210,366.2 / 44,743.16 |
| combined-one-site | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-one-site | pairs-root | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-one-site | pairs-record | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-one-site | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-timely | direct | 126.72 | 0 | 0 | 126.72 | 210,366.2 / 44,743.16 |
| combined-timely | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-timely | pairs-root | 125.4528 | 125.4528 | 125.4528 | 125.4528 | 208,515.978 / 44,549.1684 |
| combined-timely | pairs-record | 125.4528 | 125.4528 | 125.4528 | 125.4528 | 232,817.508 / 68,850.6984 |
| combined-timely | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-1in128 | direct | 127 | 0 | 0 | 127 | 210,831 / 44,842 |
| combined-1in128 | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-1in128 | pairs-root | 125.73 | 0 | 125.73 | 125.73 | 239,912.4824 / 75,583.3724 |
| combined-1in128 | pairs-record | 125.73 | 0 | 125.73 | 125.73 | 233,408.34 / 69,079.23 |
| combined-1in128 | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-5pct | direct | 121.6 | 0 | 0 | 121.6 | 201,867 / 42,935.8 |
| combined-5pct | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-5pct | pairs-root | 120.384 | 0 | 120.384 | 120.384 | 229,726.6143 / 72,384.7263 |
| combined-5pct | pairs-record | 120.384 | 0 | 120.384 | 120.384 | 224,533.98 / 67,192.092 |
| combined-5pct | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |

</details>

<details><summary>Probability-weighted means, 1,000 original coins</summary>

| Case | Approach | E[P] | E[H by cutoff] | E[H eventual] | E[M eventual] | E[lifetime cohort vB], stateless / stateful |
| --- | --- | --- | --- | --- | --- | --- |
| baseline | direct | 1,000 | 0 | 0 | 1,000 | 1,660,026 / 353,026 |
| baseline | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| baseline | pairs-root | 1,000 | 1,000 | 1,000 | 1,000 | 1,661,480 / 354,480 |
| baseline | pairs-record | 1,000 | 1,000 | 1,000 | 1,000 | 1,853,224 / 546,224 |
| baseline | fixed-standard | 1,000 | 1,000 | 1,000 | 1,000 | 1,660,026 / 353,026 |
| exactly-one | direct | 999 | 0 | 0 | 999 | 1,658,366 / 352,673 |
| exactly-one | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| exactly-one | pairs-root | 999 | 999 | 999 | 999 | 1,659,820 / 354,127 |
| exactly-one | pairs-record | 999 | 999 | 999 | 999 | 1,851,564 / 545,871 |
| exactly-one | fixed-standard | 100 | 100 | 100 | 100 | 166,011 / 35,311 |
| spend-1in128 | direct | 992.1875 | 0 | 0 | 992.1875 | 1,647,057.25 / 350,268.1875 |
| spend-1in128 | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| spend-1in128 | pairs-root | 992.1875 | 992.1875 | 992.1875 | 992.1875 | 1,648,511.25 / 351,722.1875 |
| spend-1in128 | pairs-record | 992.1875 | 992.1875 | 992.1875 | 992.1875 | 1,840,255.25 / 543,466.1875 |
| spend-1in128 | fixed-standard | 46.4169 | 46.4169 | 46.4169 | 46.4169 | 77,057.0575 / 16,390.1929 |
| spend-1pct | direct | 990 | 0 | 0 | 990 | 1,643,426 / 349,496 |
| spend-1pct | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| spend-1pct | pairs-root | 990 | 990 | 990 | 990 | 1,644,880 / 350,950 |
| spend-1pct | pairs-record | 990 | 990 | 990 | 990 | 1,836,624 / 542,694 |
| spend-1pct | fixed-standard | 36.7094 | 36.7094 | 36.7094 | 36.7094 | 60,941.6048 / 12,962.4405 |
| spend-5pct | direct | 950 | 0 | 0 | 950 | 1,577,026 / 335,376 |
| spend-5pct | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| spend-5pct | pairs-root | 950 | 950 | 950 | 950 | 1,578,480 / 336,830 |
| spend-5pct | pairs-record | 950 | 950 | 950 | 950 | 1,770,224 / 528,574 |
| spend-5pct | fixed-standard | 0.5921 | 0.5921 | 0.5921 | 0.5921 | 982.873 / 209.0598 |
| one-site-down | direct | 1,000 | 0 | 0 | 1,000 | 1,660,026 / 353,026 |
| one-site-down | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| one-site-down | pairs-root | 1,000 | 0 | 0 | 0 | 1,256 / 1,256 |
| one-site-down | pairs-record | 1,000 | 0 | 0 | 0 | 193,000 / 193,000 |
| one-site-down | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| three-one-down | direct | 1,000 | 0 | 0 | 1,000 | 1,660,026 / 353,026 |
| three-one-down | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| three-one-down | pairs-root | 1,000 | 990 | 990 | 990 | 1,644,877.76 / 350,947.76 |
| three-one-down | pairs-record | 1,000 | 990 | 990 | 990 | 1,836,621.76 / 542,691.76 |
| three-one-down | fixed-standard | 990 | 990 | 990 | 990 | 1,643,425.74 / 349,495.74 |
| iid-one-site | direct | 1,000 | 0 | 0 | 1,000 | 1,660,026 / 353,026 |
| iid-one-site | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| iid-one-site | pairs-root | 1,000 | 900 | 900 | 900 | 1,495,457.6 / 319,157.6 |
| iid-one-site | pairs-record | 1,000 | 900 | 900 | 900 | 1,687,201.6 / 510,901.6 |
| iid-one-site | fixed-standard | 900 | 900 | 900 | 900 | 1,494,023.4 / 317,723.4 |
| iid-three-sites | direct | 1,000 | 0 | 0 | 1,000 | 1,660,026 / 353,026 |
| iid-three-sites | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| iid-three-sites | pairs-root | 1,000 | 999 | 999 | 999 | 1,659,819.776 / 354,126.776 |
| iid-three-sites | pairs-record | 1,000 | 999 | 999 | 999 | 1,851,563.776 / 545,870.776 |
| iid-three-sites | fixed-standard | 999 | 999 | 999 | 999 | 1,658,365.974 / 352,672.974 |
| fee-rise | direct | 1,000 | 0 | 0 | 1,000 | 1,660,026 / 353,026 |
| fee-rise | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| fee-rise | pairs-root | 1,000 | 1,000 | 1,000 | 1,000 | 1,661,480 / 354,480 |
| fee-rise | pairs-record | 1,000 | 1,000 | 1,000 | 1,000 | 1,853,224 / 546,224 |
| fee-rise | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| no-sponsor | direct | 1,000 | 0 | 0 | 1,000 | 1,660,026 / 353,026 |
| no-sponsor | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| no-sponsor | pairs-root | 1,000 | 0 | 0 | 0 | 1,256 / 1,256 |
| no-sponsor | pairs-record | 1,000 | 0 | 0 | 0 | 193,000 / 193,000 |
| no-sponsor | fixed-standard | 1,000 | 1,000 | 1,000 | 1,000 | 1,660,026 / 353,026 |
| orphan | direct | 1,000 | 0 | 0 | 1,000 | 1,660,026 / 353,026 |
| orphan | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| orphan | pairs-root | 1,000 | 1,000 | 1,000 | 1,000 | 1,661,323 / 354,323 |
| orphan | pairs-record | 1,000 | 1,000 | 1,000 | 1,000 | 1,833,152 / 526,152 |
| orphan | fixed-standard | 1,000 | 1,000 | 1,000 | 1,000 | 1,660,026 / 353,026 |
| orphan-repair | direct | 1,000 | 0 | 0 | 1,000 | 1,660,026 / 353,026 |
| orphan-repair | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| orphan-repair | pairs-root | 1,000 | 1,000 | 1,000 | 1,000 | 1,661,480 / 354,480 |
| orphan-repair | pairs-record | 1,000 | 1,000 | 1,000 | 1,000 | 1,853,224 / 546,224 |
| orphan-repair | fixed-standard | 1,000 | 1,000 | 1,000 | 1,000 | 1,660,026 / 353,026 |
| deadline-first | direct | 1,000 | 0 | 0 | 1,000 | 1,660,026 / 353,026 |
| deadline-first | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| deadline-first | pairs-root | 1,000 | 0 | 1,000 | 1,000 | 1,907,238 / 600,238 |
| deadline-first | pairs-record | 1,000 | 0 | 1,000 | 1,000 | 1,853,488 / 546,488 |
| deadline-first | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| orphan-late | direct | 1,000 | 0 | 0 | 1,000 | 1,660,026 / 353,026 |
| orphan-late | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| orphan-late | pairs-root | 896 | 0 | 896 | 896 | 1,708,959 / 537,887 |
| orphan-late | pairs-record | 896 | 0 | 896 | 896 | 1,660,534 / 489,462 |
| orphan-late | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined | direct | 990 | 0 | 0 | 990 | 1,643,426 / 349,496 |
| combined | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined | pairs-root | 988.9704 | 0 | 980.1 | 980.1 | 1,869,317.11 / 588,326.41 |
| combined | pairs-record | 988.9704 | 0 | 980.1 | 980.1 | 1,820,248.4 / 539,257.7 |
| combined | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-no-repair | direct | 990 | 0 | 0 | 990 | 1,643,426 / 349,496 |
| combined-no-repair | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-no-repair | pairs-root | 887.04 | 0 | 878.1696 | 878.1696 | 1,674,982.288 / 527,214.6208 |
| combined-no-repair | pairs-record | 887.04 | 0 | 878.1696 | 878.1696 | 1,630,933.076 / 483,165.4088 |
| combined-no-repair | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-one-site | direct | 990 | 0 | 0 | 990 | 1,643,426 / 349,496 |
| combined-one-site | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-one-site | pairs-root | 887.04 | 0 | 0 | 0 | 1,099 / 1,099 |
| combined-one-site | pairs-record | 887.04 | 0 | 0 | 0 | 172,928 / 172,928 |
| combined-one-site | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-timely | direct | 990 | 0 | 0 | 990 | 1,643,426 / 349,496 |
| combined-timely | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-timely | pairs-root | 988.9704 | 980.1 | 980.1 | 980.1 | 1,628,442.19 / 347,451.49 |
| combined-timely | pairs-record | 988.9704 | 980.1 | 980.1 | 980.1 | 1,819,987.04 / 538,996.34 |
| combined-timely | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-1in128 | direct | 992.1875 | 0 | 0 | 992.1875 | 1,647,057.25 / 350,268.1875 |
| combined-1in128 | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-1in128 | pairs-root | 991.1556 | 0 | 982.2656 | 982.2656 | 1,873,442.6256 / 589,621.4538 |
| combined-1in128 | pairs-record | 991.1556 | 0 | 982.2656 | 982.2656 | 1,823,843.3375 / 540,022.1656 |
| combined-1in128 | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-5pct | direct | 950 | 0 | 0 | 950 | 1,577,026 / 335,376 |
| combined-5pct | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-5pct | pairs-root | 949.012 | 0 | 940.5 | 940.5 | 1,793,877.1484 / 564,643.6484 |
| combined-5pct | pairs-record | 949.012 | 0 | 940.5 | 940.5 | 1,754,512.4 / 525,278.9 |
| combined-5pct | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |

</details>

<details><summary>Probability-weighted means, 10,000 original coins</summary>

| Case | Approach | E[P] | E[H by cutoff] | E[H eventual] | E[M eventual] | E[lifetime cohort vB], stateless / stateful |
| --- | --- | --- | --- | --- | --- | --- |
| baseline | direct | 10,000 | 0 | 0 | 10,000 | 16,600,176 / 3,530,176 |
| baseline | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| baseline | pairs-root | 10,000 | 10,000 | 10,000 | 10,000 | 16,613,767 / 3,543,767 |
| baseline | pairs-record | 10,000 | 10,000 | 10,000 | 10,000 | 18,531,364 / 5,461,364 |
| baseline | fixed-standard | 10,000 | 10,000 | 10,000 | 10,000 | 16,600,176 / 3,530,176 |
| exactly-one | direct | 9,999 | 0 | 0 | 9,999 | 16,598,516 / 3,529,823 |
| exactly-one | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| exactly-one | pairs-root | 9,999 | 9,999 | 9,999 | 9,999 | 16,612,107 / 3,543,414 |
| exactly-one | pairs-record | 9,999 | 9,999 | 9,999 | 9,999 | 18,529,704 / 5,461,011 |
| exactly-one | fixed-standard | 9,100 | 9,100 | 9,100 | 9,100 | 15,106,161 / 3,212,461 |
| spend-1in128 | direct | 9,921.875 | 0 | 0 | 9,921.875 | 16,470,488.3958 / 3,502,597.7708 |
| spend-1in128 | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| spend-1in128 | pairs-root | 9,921.875 | 9,921.875 | 9,921.875 | 9,921.875 | 16,484,079.4723 / 3,516,188.8473 |
| spend-1in128 | pairs-record | 9,921.875 | 9,921.875 | 9,921.875 | 9,921.875 | 18,401,676.4723 / 5,433,785.8473 |
| spend-1in128 | fixed-standard | 54.1547 | 54.1547 | 54.1547 | 54.1547 | 89,901.9696 / 19,121.7728 |
| spend-1pct | direct | 9,900 | 0 | 0 | 9,900 | 16,434,170.3515 / 3,494,870.3515 |
| spend-1pct | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| spend-1pct | pairs-root | 9,900 | 9,900 | 9,900 | 9,900 | 16,447,750.9444 / 3,508,450.9444 |
| spend-1pct | pairs-record | 9,900 | 9,900 | 9,900 | 9,900 | 18,365,347.9444 / 5,426,047.9444 |
| spend-1pct | fixed-standard | 37.7709 | 37.7709 | 37.7709 | 37.7709 | 62,703.703 / 13,337.1657 |
| spend-5pct | direct | 9,500 | 0 | 0 | 9,500 | 15,770,165 / 3,353,665 |
| spend-5pct | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| spend-5pct | pairs-root | 9,500 | 9,500 | 9,500 | 9,500 | 15,783,657 / 3,367,157 |
| spend-5pct | pairs-record | 9,500 | 9,500 | 9,500 | 9,500 | 17,701,254 / 5,284,754 |
| spend-5pct | fixed-standard | 0.5921 | 0.5921 | 0.5921 | 0.5921 | 982.873 / 209.0598 |
| one-site-down | direct | 10,000 | 0 | 0 | 10,000 | 16,600,176 / 3,530,176 |
| one-site-down | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| one-site-down | pairs-root | 10,000 | 0 | 0 | 0 | 12,403 / 12,403 |
| one-site-down | pairs-record | 10,000 | 0 | 0 | 0 | 1,930,000 / 1,930,000 |
| one-site-down | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| three-one-down | direct | 10,000 | 0 | 0 | 10,000 | 16,600,176 / 3,530,176 |
| three-one-down | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| three-one-down | pairs-root | 10,000 | 9,900 | 9,900 | 9,900 | 16,447,753.36 / 3,508,453.36 |
| three-one-down | pairs-record | 10,000 | 9,900 | 9,900 | 9,900 | 18,365,350.36 / 5,426,050.36 |
| three-one-down | fixed-standard | 9,900 | 9,900 | 9,900 | 9,900 | 16,434,174.24 / 3,494,874.24 |
| iid-one-site | direct | 10,000 | 0 | 0 | 10,000 | 16,600,176 / 3,530,176 |
| iid-one-site | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| iid-one-site | pairs-root | 10,000 | 9,000 | 9,000 | 9,000 | 14,953,630.6 / 3,190,630.6 |
| iid-one-site | pairs-record | 10,000 | 9,000 | 9,000 | 9,000 | 16,871,227.6 / 5,108,227.6 |
| iid-one-site | fixed-standard | 9,000 | 9,000 | 9,000 | 9,000 | 14,940,158.4 / 3,177,158.4 |
| iid-three-sites | direct | 10,000 | 0 | 0 | 10,000 | 16,600,176 / 3,530,176 |
| iid-three-sites | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| iid-three-sites | pairs-root | 10,000 | 9,990 | 9,990 | 9,990 | 16,597,165.636 / 3,540,235.636 |
| iid-three-sites | pairs-record | 10,000 | 9,990 | 9,990 | 9,990 | 18,514,762.636 / 5,457,832.636 |
| iid-three-sites | fixed-standard | 9,990 | 9,990 | 9,990 | 9,990 | 16,583,575.824 / 3,526,645.824 |
| fee-rise | direct | 10,000 | 0 | 0 | 10,000 | 16,600,176 / 3,530,176 |
| fee-rise | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| fee-rise | pairs-root | 10,000 | 10,000 | 10,000 | 10,000 | 16,613,767 / 3,543,767 |
| fee-rise | pairs-record | 10,000 | 10,000 | 10,000 | 10,000 | 18,531,364 / 5,461,364 |
| fee-rise | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| no-sponsor | direct | 10,000 | 0 | 0 | 10,000 | 16,600,176 / 3,530,176 |
| no-sponsor | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| no-sponsor | pairs-root | 10,000 | 0 | 0 | 0 | 12,403 / 12,403 |
| no-sponsor | pairs-record | 10,000 | 0 | 0 | 0 | 1,930,000 / 1,930,000 |
| no-sponsor | fixed-standard | 10,000 | 10,000 | 10,000 | 10,000 | 16,600,176 / 3,530,176 |
| orphan | direct | 10,000 | 0 | 0 | 10,000 | 16,600,176 / 3,530,176 |
| orphan | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| orphan | pairs-root | 10,000 | 10,000 | 10,000 | 10,000 | 16,613,610 / 3,543,610 |
| orphan | pairs-record | 10,000 | 10,000 | 10,000 | 10,000 | 18,528,276 / 5,458,276 |
| orphan | fixed-standard | 10,000 | 10,000 | 10,000 | 10,000 | 16,600,176 / 3,530,176 |
| orphan-repair | direct | 10,000 | 0 | 0 | 10,000 | 16,600,176 / 3,530,176 |
| orphan-repair | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| orphan-repair | pairs-root | 10,000 | 10,000 | 10,000 | 10,000 | 16,613,767 / 3,543,767 |
| orphan-repair | pairs-record | 10,000 | 10,000 | 10,000 | 10,000 | 18,531,364 / 5,461,364 |
| orphan-repair | fixed-standard | 10,000 | 10,000 | 10,000 | 10,000 | 16,600,176 / 3,530,176 |
| deadline-first | direct | 10,000 | 0 | 0 | 10,000 | 16,600,176 / 3,530,176 |
| deadline-first | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| deadline-first | pairs-root | 10,000 | 0 | 10,000 | 10,000 | 19,071,257 / 6,001,257 |
| deadline-first | pairs-record | 10,000 | 0 | 10,000 | 10,000 | 18,532,948 / 5,462,948 |
| deadline-first | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| orphan-late | direct | 10,000 | 0 | 0 | 10,000 | 16,600,176 / 3,530,176 |
| orphan-late | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| orphan-late | pairs-root | 9,984 | 0 | 9,984 | 9,984 | 19,040,620 / 5,991,532 |
| orphan-late | pairs-record | 9,984 | 0 | 9,984 | 9,984 | 18,503,300 / 5,454,212 |
| orphan-late | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined | direct | 9,900 | 0 | 0 | 9,900 | 16,434,170.3515 / 3,494,870.3515 |
| combined | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined | pairs-root | 9,899.8416 | 0 | 9,801 | 9,801 | 18,692,069.9176 / 5,882,162.9176 |
| combined | pairs-record | 9,899.8416 | 0 | 9,801 | 9,801 | 18,202,543.4252 / 5,392,636.4252 |
| combined | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-no-repair | direct | 9,900 | 0 | 0 | 9,900 | 16,434,170.3515 / 3,494,870.3515 |
| combined-no-repair | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-no-repair | pairs-root | 9,884.16 | 0 | 9,785.3184 | 9,785.3184 | 18,662,041.032 / 5,872,629.8832 |
| combined-no-repair | pairs-record | 9,884.16 | 0 | 9,785.3184 | 9,785.3184 | 18,173,391.7843 / 5,383,980.6355 |
| combined-no-repair | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-one-site | direct | 9,900 | 0 | 0 | 9,900 | 16,434,170.3515 / 3,494,870.3515 |
| combined-one-site | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-one-site | pairs-root | 9,884.16 | 0 | 0 | 0 | 12,246 / 12,246 |
| combined-one-site | pairs-record | 9,884.16 | 0 | 0 | 0 | 1,926,912 / 1,926,912 |
| combined-one-site | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-timely | direct | 9,900 | 0 | 0 | 9,900 | 16,434,170.3515 / 3,494,870.3515 |
| combined-timely | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-timely | pairs-root | 9,899.8416 | 9,801 | 9,801 | 9,801 | 16,283,395.895 / 3,473,488.895 |
| combined-timely | pairs-record | 9,899.8416 | 9,801 | 9,801 | 9,801 | 18,200,963.585 / 5,391,056.585 |
| combined-timely | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-1in128 | direct | 9,921.875 | 0 | 0 | 9,921.875 | 16,470,488.3958 / 3,502,597.7708 |
| combined-1in128 | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-1in128 | pairs-root | 9,921.7162 | 0 | 9,822.6562 | 9,822.6562 | 18,733,325.7513 / 5,895,114.0326 |
| combined-1in128 | pairs-record | 9,921.7162 | 0 | 9,822.6562 | 9,822.6562 | 18,238,497.0144 / 5,400,285.2957 |
| combined-1in128 | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-5pct | direct | 9,500 | 0 | 0 | 9,500 | 15,770,165 / 3,353,665 |
| combined-5pct | fixed-one | 0 | 0 | 0 | 0 | 0 / 0 |
| combined-5pct | pairs-root | 9,499.848 | 0 | 9,405 | 9,405 | 17,937,247.7062 / 5,644,912.7062 |
| combined-5pct | pairs-record | 9,499.848 | 0 | 9,405 | 9,405 | 17,544,948.06 / 5,252,613.06 |
| combined-5pct | fixed-standard | 0 | 0 | 0 | 0 | 0 / 0 |

</details>

## What remains open

The rule would require a consensus change. [BIP 361](https://bips.dev/361/) supplies no such exception.
An earlier break of the elliptic-curve signatures could compromise enrollment. We assume the commitments
bind their contents, signing stays secure through confirmation and the destinations have no old-key fallback.
Security here concerns one term of a classical accounting, not a proof.

Archive outages can be correlated. Relay, censorship, data retention on pruned nodes, proof access, denial
of service limits, key rotation, recovery after a deep reorganization and privacy remain open. We have no
deployment test of these data carriers. A comparison with shared proofs, selective enrollment, fee variants
and other funding patterns also remains open.

**Fixture fingerprints.** Each entry is SHA-256 over the ordered root list, or over the length-framed ALL signatures for the literal batch. The last column hashes the list of the standard group signature hashes. The observed signature-size range is diagnostic. All weights use the same nominal size.

| N | Cohort face value (sat) | Actual pair sig bytes incl. 0x83 | Enrollment roots hash | Literal ALL hash | Standard groups hash |
| --- | --- | --- | --- | --- | --- |
| 128 | 732,833,221 | 71–72 | `e0ca5a41a41f541e5e0eff10714e61e156f56f329ae9c96284877deccb2f9405` | `5b9320ae1119c54f923e997a93552e954a282d5f86f2c1bac1575553345222bc` | `c5ccffa2d121448106cfec5b9b2f1475b11dc5fe54d701c84b19f9332199a673` |
| 1000 | 5,437,785,411 | 70–72 | `38d8a040f58eb926f85975d254a3ee9ed058407189c9453980cf963d008c8632` | `ac3cffa04acba07d55aafa4b2076a1f5437cfb5be96e4089e47b7ed456820b5e` | `fca8897ca4d1c088f9ec892b042378e078363afaee1a7ddd44b1cf0c46961e92` |
| 10000 | 55,169,222,439 | 70–72 | `5075bb2d754ccc7570993c88b9b2d5ed3bfddeeacec3242e60ef52d8e3cc9ec1` | `5ae1e3a365d8fefac1d1107605c6374badc50b2f9b1e7802ff36858e62e253e1` | `4ab26b482bbff903011213f0587b7ea102e3801efb9821b6662268e517a67e8f` |
