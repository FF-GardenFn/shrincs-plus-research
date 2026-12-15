# When one claimant holds evidence

**Question.** The [candidate rule](../README.md) limits what leaves an old output per period when its holder has only the key. It says nothing about a holder who also has evidence that predates the break, such as a rescue signed and anchored in the chain in advance. Jonathan Bulkeley implemented the rule in a [held draft](https://github.com/jonathanbulkeley/pq-settlement/blob/draft/remainder-rule/REMAINDER_DRAFT.md) on top of his [evidence-graded settlement draft](https://github.com/jonathanbulkeley/pq-settlement/tree/draft/per-pair-e1) and found a conflict: a release moves the coin to a new outpoint, the rescue signs the old one, and so one release by someone else makes the rescue unusable. He names two ways out and notes that neither yet prevents a second claim. Which combination keeps the limit for the holder with only the key and loses nothing for the holder with evidence?

**Result (LOCAL).** On a grid of one coin of up to four units, with `q` the allowance per period:

- As implemented, the holder of evidence loses the whole coin once a release is included ahead of the rescue.
- If the evidence can follow the remainder but releases leave at once, the loss is one allowance per period until the evidence is included, and at least one even at the trigger.
- If each release goes to an escrow that settles after a window of `W` blocks, and each live piece of the coin (an escrow inside its window, or the current remainder) can be challenged **on its own** and is paid to the signed destination, the loss is one allowance for each release whose window had closed before the evidence was included. It is zero when the evidence is included inside the first window. This holds when the window is at least two blocks longer than a valid challenge can be kept out, and it assumes a challenge is ready one block after the release that made it necessary.
- If one challenge must **gather** every live piece and pay the signed amount exactly, the loss is all or nothing when the signed amount is the whole coin: nothing while every piece can still be gathered, the whole coin once one escrow has settled. When the signed amount leaves a fee, a gathering survives a settlement of that size and the loss can fall in between.
- A fee taken from the coin on a release is outside every window.

The combination in the third line answers the question on this grid, at a price: the remainder stops being an output under the old script, and each release needs another input to pay its fee ([below](#why-the-successor-changes-form-argued)).

LOCAL means run by its authors on their own machine and checked by nobody else. The transitions and the search were written with an AI model and read by the author.

## What is modelled

One original coin `U` of `V` units, confirmed before the trigger, the height from which the rules apply. Two parties can sign with its key and are the same thing on chain. One of them owns the coin and also holds evidence anchored before the trigger: a signed pair that fixes a destination `D` and a value `v`, where `V - v` is the fee the owner offered. The evidence is public once shown, anyone may present it, and it never needs a new signature. Nobody can create such evidence after the trigger.

Every release obeys the candidate rule: positive, at most the allowance `q = ceil(V/N)` where `N` is the number of periods for a full withdrawal, one per aligned period of `P` blocks, the remainder returning as the successor. A release creates at most one escrow. The rules differ in what happens to the released amount and in what the evidence can reach.

| Code | Released amount | What the evidence can claim |
|---|---|---|
| `R0` | Paid out at once | The original outpoint only |
| `Rb` | Paid out at once | The original, or the current successor at any height |
| `G` | Escrow, settles `W` blocks after its creation | One challenge spends the successor and every escrow inside its window, and pays `v` exactly |
| `I` | Escrow | Each live piece alone, paid in full to `D` |
| `C` | Escrow | Each live piece alone, the total to `D` capped at `v` by a counter kept for the coin |
| `L` | Escrow | Each live piece alone, capped at `v` with no counter: an escrow records which slice of the coin it holds and pays the part below `v` |
| `H` | Escrow | As `I`, but a challenge of the successor pays after a notice of `W` blocks, and a release cancels the notice (tried for comparison) |

A plus sign after the code means the fee of a release comes from another input. A minus sign means up to two units of the released amount may be paid as fee from the coin, taken from the top of the slice.

An escrow created at height `h` can be challenged in blocks `h` to `h + W - 1` and settles to the releaser at `h + W`. The successor never settles. A challenge's own fee comes from the presenter. In `G`, `C` and `L` whatever a challenge takes above the signed amount is fee, up to the `V - v` the owner offered.

**The loss** is what settles to a destination other than `D`, plus any fee from the coin beyond the `V - v` the owner offered.

**Who fills the blocks.** The evidence is first shown `t` blocks after the trigger. Before that every history of releases is tried. From then on the other party chooses each block's contents and order to maximize the loss, with one limit: a challenge that stays valid cannot be kept out for more than `k` consecutive blocks. Two conventions decide what counts. A challenge of a new escrow, if it is not in the block that creates the escrow, counts from the next block. A challenge whose input a release has just spent, or whose required payment another challenge has just changed, is a new transaction and also counts from the next block. Under `now`, every possible challenge, including a rebuilt one, is in the block before it closes; the order inside the block is still the other party's. All of this is measured on the chain that survives.

The grid is <!-- fig grid -->`V=1..4 N=1..4 P=2,3 W=1..2P v=V,V-1 t=0..N*P+W k=0,1,2,now`: <!-- fig rules -->`3360` rule instances and <!-- fig cases -->`142464` cases. `N` enters only through `q`, so <!-- fig distinct-rules -->`2040` of the instances and <!-- fig distinct-cases -->`88368` of the cases are distinct.

## Results

Three properties hold in every reachable state of every rule (PROVED ON THE GRID):

```text
PROVED on the grid, every state: paid to D + settled elsewhere + fees + live pieces = V
PROVED on the grid, every release: positive, at most q, none after another in its period; no piece paid twice
PROVED on the grid, one escrow per release, live at once: at most min(V, 1 + (W+P-2)//P)
```

The last line counts release escrows of one coin on this grid, where windows are at most two periods. `C` also keeps a counter, `L` a slice in each escrow and `H` a notice.

**The loss.** Let `e = min(V, q*max(0, (t+k-W)//P + 1))`, with `k = 0` under `now`: the allowances whose window had closed before a challenge shown at `t` and kept out `k` blocks could be included. A case is in range when `W >= k + 2`, or for any `W` under `now`. The first figure of each row counts every case, the second those in range, the third those in range where the searched worst loss differs from `e`. Then comes the worst loss found in range where `e` is zero, and the first differing case in the grid's order.

```text
ROW R0 | cases 11872 | in range 8876 | differ 4444 | worst where e=0: 4 | first: V=1 N=1 q=1 P=2 W=1 v=1 t=0 k=now loss=1 trace=0R1 expression=0
ROW Rb | cases 11872 | in range 8876 | differ 4340 | worst where e=0: 4 | first: V=1 N=1 q=1 P=2 W=1 v=1 t=0 k=now loss=1 trace=0R1 expression=0
ROW G+ | cases 11872 | in range 8876 | differ 2428 | worst where e=0: 4 | first: V=2 N=1 q=2 P=2 W=2 v=1 t=1 k=0 loss=1 trace=1R1.2R1.3G expression=0
ROW I+ | cases 11872 | in range 8876 | differ 0 | worst where e=0: 0 | first: none
ROW C+ | cases 11872 | in range 8876 | differ 420 | worst where e=0: 3 | first: V=2 N=1 q=2 P=2 W=2 v=1 t=0 k=0 loss=1 trace=0R1.1S expression=0
ROW L+ | cases 11872 | in range 8876 | differ 0 | worst where e=0: 0 | first: none
ROW H+ | cases 11872 | in range 8876 | differ 0 | worst where e=0: 0 | first: none
ROW I- | cases 11872 | in range 8876 | differ 3560 | worst where e=0: 4 | first: V=1 N=1 q=1 P=2 W=1 v=1 t=0 k=now loss=1 trace=0R1f1 expression=0
```

So for `I+`, `L+` and `H+` the worst loss equals `e` in every case in range (PROVED ON THE GRID). The search does not give a general proof, and the expression is a fit to the grid. Note what `e = 0` requires: `t + k < W`, so the evidence has to be included, not only shown, inside the first window.

For the gathering form:

```text
PROVED on the grid, G+ with v=V: the worst loss is 0 or V in all 6784 cases
GATHER G+ with v=V-1: 428 cases with a loss strictly between; first: V=2 N=1 q=2 P=2 W=2 v=1 t=1 k=0 loss=1 trace=1R1.2R1.3G
```

One coin of four units with an allowance of one unit shows the shapes. Each row is the worst loss when the evidence is first shown at `t = 0, 1, 2, ...`:

```text
TABLE V=4 N=4 q=1 P=2 v=4, loss by t=0..10
  R0  W=2 k=0 : 4 4 4 4 4 4 4 4 4 4 4
  Rb  W=2 k=0 : 1 2 2 3 3 4 4 4 4 4 4
  G+  W=2 k=0 : 0 4 4 4 4 4 4 4 4 4 4
  G+  W=4 k=0 : 0 0 0 4 4 4 4 4 4 4 4
  I+  W=2 k=0 : 0 0 1 1 2 2 3 3 4 4 4
  I+  W=4 k=0 : 0 0 0 0 1 1 2 2 3 3 4
  I+  W=2 k=1 : 4 4 4 4 4 4 4 4 4 4 4
  I+  W=3 k=1 : 0 0 1 1 2 2 3 3 4 4 4
  I-  W=3 k=0 : 1 2 2 3 3 4 4 4 4 4 4
```

In a trace, `0R1` is a release of one unit in block 0 and `R1f1` one whose whole amount is fee. `S` is a challenge of the successor, `E3` a challenge of the escrow created in block 3, `G` a gathering challenge and `D` the rescue spending the original. Each line ends with where the coin went.

```text
COUNTEREXAMPLE R0 R0 V=4 N=4 q=1 P=2 W=2 v=4 t=0 k=0 loss=4 trace=0R1.2R1.4R1.6R1 | to D 0, elsewhere 4, coin fee 0
COUNTEREXAMPLE Rb Rb V=4 N=4 q=1 P=2 W=2 v=4 t=0 k=0 loss=1 trace=0R1.0S | to D 3, elsewhere 1, coin fee 0
COUNTEREXAMPLE G G+ V=4 N=4 q=1 P=2 W=2 v=4 t=1 k=0 loss=4 trace=1R1.2R1.4R1.6R1 | to D 0, elsewhere 4, coin fee 0
COUNTEREXAMPLE I-late I+ V=4 N=4 q=1 P=2 W=2 v=4 t=2 k=0 loss=1 trace=0R1.2S | to D 3, elsewhere 1, coin fee 0
COUNTEREXAMPLE I-short-window I+ V=4 N=4 q=1 P=2 W=2 v=4 t=0 k=1 loss=4 trace=0R1.2R1.4R1.6R1 | to D 0, elsewhere 4, coin fee 0
COUNTEREXAMPLE I-coin-fee I- V=4 N=4 q=1 P=2 W=3 v=4 t=0 k=0 loss=1 trace=0R1f1.0S | to D 3, elsewhere 0, coin fee 1
COUNTEREXAMPLE C C+ V=3 N=1 q=3 P=2 W=2 v=2 t=0 k=0 loss=2 trace=0R2.1S | to D 1, elsewhere 2, coin fee 0
COMPARE C-same-L L+ V=3 N=1 q=3 P=2 W=2 v=2 t=0 k=0 loss=0 trace=0D | to D 2, elsewhere 0, coin fee 1
COMPARE C-same-I I+ V=3 N=1 q=3 P=2 W=2 v=2 t=0 k=0 loss=0 trace=0D | to D 2, elsewhere 0, coin fee 1
```

- **`R0`.** The release in block 0 is ordered ahead of the rescue. The rescue's input is gone and nothing else accepts the evidence, so the rest leaves at one unit per period.
- **`Rb`.** The same first release is lost for good. The evidence then claims the successor.
- **`G`.** The release in block 1 spends the original. The gathering challenge is rebuilt for block 2, where a second release, in a new period, changes the set again. In block 3 the first escrow settles, the pieces no longer add up to `v`, and no gathering can pay it.
- **`I`, late.** The escrow of block 0 settled at block 2. The evidence takes everything else.
- **`I`, short window.** With `W = 2` and a challenge that can be kept out one block, each escrow settles before its challenge is included. The window has to be at least two blocks longer than that delay.
- **`I`, fee from the coin.** The released unit is all fee, so nothing enters an escrow. The fee of a release has to come from another input. The settlement draft already requires that of an input that escrows (its rule ES4).
- **`C`.** A release of two units goes first. The challenge of the successor then moves the counter, so the pending challenge of the escrow must pay a different amount and is rebuilt; the escrow settles first and `D` ends with one unit of the two signed. This depends on the convention that a changed challenge counts from the next block. Under `now` the counter does no harm:

```text
PROVED on the grid, C+ under now: the worst loss equals e in all 2968 cases
```

  With the same coin `L` and `I` lose nothing. `L` reaches the cap with no shared record. `I` pays whole pieces to `D`, which can exceed `v` when the signed amount leaves a fee:

```text
OVER D received more than v (v=V-1, the whole coin paid to D): H+ H- I+ I-
```

In `I+` a release that lands ahead of a challenge of the successor costs the owner nothing when the case is in range, since the escrow it creates is challenged in turn. It does delay the claim on the successor by a period each time.

## Replaced blocks

The results are statements about the chain that survives: `t` and `k` are counted on it. A reorganization that removes a challenge and does not include it again is the same as keeping it out for those blocks, and the window is counted from the escrow's height on the surviving chain. So a replacement of `d` blocks that drops a challenge needs a window `d` blocks longer:

```text
COUNTEREXAMPLE I-replaced I+ V=2 N=2 q=1 P=2 W=2 v=2: release in block 0, its escrow challenged in block 1, loss=0; block 1 replaced by an empty block and every challenge included from block 2, loss=1
```

After a replacement the same evidence still names the original, and in the model every live piece carries the original's reference. That reference is an assumption about what nodes keep, not a result. The search does not try pairs of branches.

Two altered transitions check that the audits can fail:

```text
PLANTED a piece left open to challenge after it was paid out: noticed
PLANTED a challenge that lets the successor release again in its period: noticed
```

## Why the successor changes form (ARGUED)

The rescue's signature covers the outpoint of `U`: the signed message includes the outpoint being spent, under every signature-hash type a rescue would use. It therefore does not validate a spend of a successor under the old script, and an owner who signed in advance cannot sign again while away. A rule that let the evidence spend such a successor would accept a transaction that nodes without the rule reject, which is a hard fork. This holds for both ways out named in the conflict.

For the evidence to reach the remainder under a soft fork, the successor has to be an output that nodes without the rule let anyone spend and that nodes with the rule restrict: an output of the escrow form, recording the original's outpoint, amount and script and the cap. A release from that form is authorized by a signature of the key, read as data against the recorded script, the way section 19 of the settlement draft reads a signature in a challenge.

What carries over from that draft is the check of the signature and of the anchor. The allocation does not. There an escrow holds the whole of `U`, and the output the owner signed is matched exactly, with any excess as fee. Here a piece is smaller than the signed output, so paying it to the signed destination needs an allocation rule and an entry kind of its own.

Against the candidate rule, three things change. Clause 2: the successor is no longer spent under its existing script, wallets that predate the rule do not see it, and it is protected only by nodes that enforce the rule. Clause 3: "the identical script" becomes "the same recorded original". Clauses 4 and 5: the fee leaves the charge, since a fee taken from the coin escapes the window, so a holder who has only this coin needs a second party's input for every release. The settlement draft already asks for such an input after the trigger; the candidate rule alone did not. The model takes the new form as given: its successor carries a reference, and it does not model bytes or signatures.

## What is not covered

One coin. No batches, no second coin under the same key, no cap across coins. One escrow per release. Values up to four units, windows up to two periods, and a crude fee range. The other party is bounded only by `k` and the two conventions above; relay, block space and the cost of the presenter's fee are not modelled. Evidence is a single pair; a rescue with several outputs is not modelled. Activation, a reorganization through the trigger, and replacements beyond the one example are not modelled. Periods are aligned, as on the parent page. Nothing here is a statement about the settlement draft's own rules beyond what is quoted from it.

## Check it

Run <!-- fig command -->`python3 -B check.py` from this folder with the standard library and assertions enabled. The expected last line is <!-- fig last -->`OK. The search matches its record and the page matches the search.` The recorded run of the search took 28 s on this machine.
