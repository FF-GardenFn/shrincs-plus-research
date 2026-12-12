# Delivering signed pairs after the owner goes offline

**Restriction.** From the cutoff, **every native P2WPKH spend in this simulation needs prior enrollment**.
An unenrolled output is blocked even if its public key has stayed hidden. We study exposed single-key
outputs. The restriction extends beyond that population. It would require a consensus change.

**Question.** If many owners sign a single migration transaction in advance, one early spend invalidates
the whole transaction. Can a helper still deliver the other payments without another signing round?

**Result (LOCAL).** In the combined run, direct batches and both forms of enrollment protected the same
number of inputs. Only the signed pairs could be delivered after cutoff without the owners. They cost
more over the lifetime. Even a valid enrollment can outlast the only copy of the payment.

## What an owner signs

Each owner signs for one outpoint and the output at the same index. The entire amount goes to the
specified post-quantum destination.
[BIP 143](https://bips.dev/143/) already provides `SIGHASH_SINGLE|ANYONECANPAY` (`0x83`) for SegWit v0.
The digest covers the version, this outpoint, scriptCode, amount and sequence, the matching serialized
output, locktime and hash type. Other inputs and their sequences contribute zero hashes. There is no
separate index in the digest.

A helper can omit spent inputs with their outputs, reorder intact pairs with compatible version and
locktime, and add a sponsor input and change. The sponsor signs the final assembly and pays the fee.
The helper cannot redirect a payout, reduce its value or leave out its matching output under this rule.
Anyone with the packet can execute it early. Spending the payout still needs the destination key.

**Digest check.** The [published P2WSH example](https://bips.dev/143/) matched. Of 128 synthetic pairs
we removed 1, reversed the rest, added a sponsor and changed the fee. All 127 surviving digests matched.
Changing the destination or deducting 1 satoshi changed that pair’s digest.
[Code](offline_migration_bip143_check.py) and [output](logs/digest.txt).

## What a validator would have to check

- Bind the actual old signature including its type, compressed key, outpoint, amount, previous script,
  scriptCode, sequence, transaction fields and matching output. Commit the chain, cutoff, timing, payout
  and fee terms too. The signed fields stay fixed. The final txid and wtxid can change during assembly.
- Check the unspent output, reject duplicates and verify the old signature at the current index.
  From the cutoff require a timely active-chain commitment for each input in the class. A new valid
  signature alone cannot bypass it. A public record permits lookup by outpoint and commitment.
  With a shared root each late input needs its own Merkle branch. A root alone cannot tell a validator
  which outpoints opted in.
- Undo spends and enrollments in disconnected blocks. A helper can replace lost history only while
  the new enrollment can still qualify. The simulation allows ordinary earlier withdrawals and one
  authorized destination per input. It supplies no priority rule for conflicting hidden claims.

The [rule check](rulecheck.py) tests the extra lookup given a legacy-valid input. The [simulation](sim.py)
uses public fixture keys, checks selected signatures and opens every branch. Neither implements a node.

## What survived

**Enrollment.** The first restricted height is 1,000,000. Enrollment must confirm by height 999,994.
A funded root covers up to 128 inputs and costs 157 vB per occupied block. A separately funded public
record costs 193 vB per owner. These are alternative rules for the same simulated inputs.

**Combined case.** We start with 1,000 simulated owners and one coin each. The early spend probability
is 1% and 11 inputs are spent. Of 3 complete archives, 1 is forced down. Each remaining site fails
independently with probability 10%. Both survive this draw. The fee rises from 2 to 20 sat/vB.
The last enrollment block covers 104 inputs. A helper replaces it after a reorganization.
Direct signers move before cutoff. Helpers deliver after it.

A coin counts once as protected if it migrated in time or remains unspent with qualifying enrollment on
the active chain. An unrelated withdrawal does not qualify. Lifetime vB include enrollment on that chain,
assembly including sponsor and proof bytes where needed, and one separate
later spend per completed move. Divide by **all starting coins**, including withdrawals.
Costs are stateless / first stateful. These are realized counts in [results.tsv](results.tsv).

| Method | Protected at cutoff | Moved by cutoff | Eventually moved without the owner | Lifetime vB per starting coin |
|---|---|---|---|---|
| Direct, owners online | 989 | 989 | 0 | 1,641.8 / 349.1 |
| Fixed presigned SIGHASH_ALL | 0 | 0 | 0 | No move |
| signed pairs, root per occupied block and proof in an output per late input | 989 | 0 | 989 | 1,886.3 / 593.7 |
| signed pairs, public record per owner looked up by outpoint | 989 | 0 | 989 | 1,835.2 / 542.6 |

**Fixed batches.** The single fixed transaction exceeds the assumed 400,000 WU relay limit.
Presigning separate standard batches still moves 0 in this run. Fees and timing alone also exclude them.
With 1 early spend among 128 and no other disruption, the fixed transaction fits and moves 0.
Direct batches and both forms of signed pairs each move 127.

**Protection and delivery.** With the only archive down in the combined case, 886 remain protected
and 0 are delivered. In the separate no-sponsor run, 1,000 remain protected and 0 are delivered.
The first case also loses the chance to replace the disconnected enrollment.

**Later spend.** Each completed move adds 1,549 / 242 vB for a separate spend to one P2MR output
without change. The signatures are 5,777 / 548 bytes. We assume a depth-zero leaf, a 32-byte key,
no extra sighash byte and reliable state for first use. [Serialized sizes](sizes.json) and
[full costs and probability-weighted means](REPORT.md).

## A separate estimate at witness rates

**Root proof.** In the combined run each proof output costs 245 vB per delivered coin.
Its payload is 233 bytes, including the tag, height, slot and 7 sibling hashes.
Replacing the whole output charge with just that payload at witness rates gives about
**1,702 / 409 vB per starting coin**, about **4%** above direct with stateless spending.

Subtract the total proof output bytes from the lifetime bill, add a quarter of the payload bytes
for each delivery and divide by the original population. This estimate keeps the same batches and
ignores new framing, repacking and rounding changes. The [existing P2WPKH witness](https://bips.dev/141/)
takes only a signature and public key, as [hellostranger explains](https://delvingbitcoin.org/t/3261/1).
A compatible carrier remains open.

## What this builds on

- [JeremyRubin](https://delvingbitcoin.org/t/2419/1) separates commitment and later reveal.
  [reardencode](https://delvingbitcoin.org/t/2419/2) asks how to establish age.
  [JeremyRubin’s follow-up](https://delvingbitcoin.org/t/2419/3) points to PACTs.
  [SecondOrder](https://delvingbitcoin.org/t/3122/1) separates a freeze from registration and maturity.
- [jsalser](https://delvingbitcoin.org/t/2467/1) anchors an ALL digest, proposes expiry and gives priority
  to the earliest valid assertion. [besiktaspokemon’s PQOP](https://delvingbitcoin.org/t/3306/1)
  commits the actual signature, aggregates timestamps and requires post-quantum authorization at recovery.
  [The follow-up](https://delvingbitcoin.org/t/3306/3) discusses private registration.
- [hellostranger’s succession rule](https://delvingbitcoin.org/t/3261/1) names both txid and wtxid of a fixed
  spend in a role-authorized announcement with a delay and possible cancellation. The enrollment fixes the destination and fee ceiling.
  [The proposed extension to PQOP](https://delvingbitcoin.org/t/3306/4) adds roles and raises conflicts.
  Here a helper delivers only the signed payment. We do not price succession.
- [vnprc](https://delvingbitcoin.org/t/3489/1) compares efficient direct batches with a covenant root
  that defers outputs. Our enrollment root spends no cohort input and saves no eventual payout.
  [The fee-selection discussion](https://delvingbitcoin.org/t/2698/1) concerns funding a relayer.
  [duncan0k](https://delvingbitcoin.org/t/2866/1) distinguishes exposure from output type.
- We use signature sizes from the [upgrade proposal by AntoineP and coauthors](https://delvingbitcoin.org/t/3338/1),
  [mansonz](https://delvingbitcoin.org/t/2749/46) and [our study](https://delvingbitcoin.org/t/3454/1).
  See [jonasnick on SHRINCS](https://delvingbitcoin.org/t/2158/1) and
  [conduition on large stack items](https://delvingbitcoin.org/t/3128/1).

## What is not established

We assume signing stays secure through enrollment, commitments bind the instruction and the destination
has no elliptic-curve fallback. A break of the elliptic-curve signatures before enrollment could give
a competing signer equally old evidence. This is one term of a classical accounting, not a proof.

Actual withdrawal and failure rates are unknown. Copies may fail together. We assume a willing sponsor, relay,
inclusion, archive access and destination security in the successful runs. Selection of eligible outputs,
persistent indexes, privacy, key rotation and deep reorganizations remain open.

## Reproducing

Run from this folder with the standard library, RIPEMD-160 available in `hashlib` and assertions enabled.

```
python3 -B offline_migration_bip143_check.py
python3 -B rulecheck.py
python3 -B sim.py
python3 -B runs.py
python3 -B verify.py
python3 -B verify_readme.py
```

[Recorded runs and outputs](RUNS.md) give exit codes and file hashes. [The verifier](verify.py)
regenerates the results and report in memory and checks the original table digest and fixture hashes.
[The page check](verify_readme.py) reads the results, sizes and digest log independently.

**Changes for this folder.** [pairs.py](pairs.py) and [verify.py](verify.py) use the adjacent digest
check. The study first read the model code of [vnprc's comparison](https://delvingbitcoin.org/t/3489/1) for
serialized sizes. This folder carries [its own serializer](wire.py) instead: [model.py](model.py) uses it and checks
direct packing against the original study's results. The manifest covers
local files. [sim.py](sim.py) also writes the sizes. [rulecheck.py](rulecheck.py) now runs directly.
[The report text](study.md), [renderer](report.py) and [run record](runs.py) use the current links,
layout and measurements. The original results table is unchanged.
