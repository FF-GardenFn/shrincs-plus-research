# Delivery after the signing window

**Restriction.** From the cutoff, the simulation requires prior enrollment for every native P2WPKH spend.
It blocks even an unenrolled output whose key has stayed hidden. We study exposed single-key inputs only.
The point of the comparison is how many instructions survive and what it costs to use them.

@@HEADLINE@@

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

@@SIZES@@

## Scenarios and probabilities

@@CASES@@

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

@@ROWS@@

@@EXPECT@@

## What remains open

The rule would require a consensus change. [BIP 361](https://bips.dev/361/) supplies no such exception.
An earlier break of the elliptic-curve signatures could compromise enrollment. We assume the commitments
bind their contents, signing stays secure through confirmation and the destinations have no old-key fallback.
Security here concerns one term of a classical accounting, not a proof.

Archive outages can be correlated. Relay, censorship, data retention on pruned nodes, proof access, denial
of service limits, key rotation, recovery after a deep reorganization and privacy remain open. We have no
deployment test of these data carriers. A comparison with shared proofs, selective enrollment, fee variants
and other funding patterns also remains open.

@@FIXTURES@@
