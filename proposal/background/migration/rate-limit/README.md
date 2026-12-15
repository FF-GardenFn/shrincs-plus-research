# How much can leave an old output?

**Question.** In the topic's section 1.4 the holder of an old Bitcoin output has only the key. Someone able to compute a private key from a public key can spend on the same terms. Can a rule limit what leaves in a period, including fees, while keeping the remainder under the old script through later spends and reorganizations?

**Result (LOCAL).** The limit of `ceil(V/N)` per original per aligned period holds on the grid. A single successor can carry the old cap and wait for the next period. With splits, the descendants can share a counter. With several originals and a sponsor, `Pair` charges each input for its own shortfall. It can still release too much for a common key. `Both` holds on the grid for both limits. LOCAL means run by its authors on their own machine and checked by nobody else.

## The candidate rule

`Pair` allows both a sponsor and several originals. The names below point to the smallest printed failures of the indicated shortcuts. Some variants change several conditions together.

1. **Keep the cap with the coin.** Let `N` be the number of periods for full withdrawal and `P` the number of blocks per period. Both are positive integers. Just before activation, mark each covered unspent output of value `V` with `q = ceil(V/N)`. Keep its script, current value and confirmation height. Derive all later marks from the spent coins. A common budget alone lets one coin use another's allowance. See [`Key`](#several-originals).

2. **Read the inputs in order.** Require distinct unspent inputs and their existing authorizations. Take the protected inputs first, one per original, then any ordinary inputs. Require positive integer output values and a nonnegative integer fee. The input total must equal the output total plus the fee. Check each original separately even when scripts agree. Apportioning a batch by input value can hide which coin was emptied. See [`Paper`](#several-originals).

3. **Match by position.** Only output `i` can succeed protected input `i`, with or without a sponsor. If that output exists and has the identical script, its entire value stays protected with the old cap and this block's height. Otherwise there is no successor. To skip a return before a later match, put a real nonmatching output there. All unmatched outputs are ordinary, even payments back to an old script. Crediting such a payment as protected change breaks the limit. See [`Back`](#sponsorship). Giving split children fresh allowances also fails. See [`A+`](#split-and-fee).

4. **Charge the loss.** For each protected input of value `x`, let `c` be its matched amount or zero. Require `x - c` to be positive and at most that input's `q`. Check the whole input on a final spend. Without ordinary inputs the charges sum to ordinary payments plus the fee. Leaving the fee out fails in [mixed `F0`](#split-and-fee).

5. **Count the sponsor once.** Call the ordinary input total `b`, all ordinary outputs including refunds `Y`, and the fee `f`. Conservation gives `sum(x - c) = Y + f - b`. The fee is inside the charge. A second party can fund it all. Its input cannot enlarge a cap, replenish a protected coin or excuse another fee deduction. An ordinary-only payment leaves the protected state alone. See [`Waive`](#sponsorship).

6. **Use the surviving height.** Count blocks from activation at height zero. The period of height `h` is `floor(h/P)`. Treat activation coins as older. Require each successor's birth period to be strictly earlier than the spending period. Even a small withdrawal uses the opportunity for that period. It gives the recipient no priority over the next withdrawal. Unused room expires. Apply transactions in block order. On a reorganization restore the surviving prefix, including the birth heights, and apply the new blocks in order. See [`C0` dust](#coin-records) for the repeated spend and the separate height check below.

## What was modelled

These are test sizes. Values are indivisible units. Each search tries further transactions in a block until it reaches no new state. The bound concerns the fall in protected balance over a period, including fees. The charge used to admit a spend can be smaller in a failing rule.

**[Pool search](search.py)** with [transitions](model.py) and [output](selfcheck.out)

The pool ranges are <!-- fig pool-grid -->`V=1..12 N=1..4 P=2,3 periods=N+2 fee=0..2 successors=0..3 depth=1..P+1`.

The value range is for the **total** at activation. In a trace `V` is the target value. The search tries every division into a target and an optional second original under the same script. The successor range is per transaction. More can be live together. The fee cannot exceed the gross withdrawal. Only `D` takes later deposits into its pool. Its search allows positive deposits up to the unused part of the total test size.

The catalogue has <!-- fig shapes -->`271` shapes and <!-- fig proposals -->`181362` structural proposals. It groups shapes for the search by balance, charge, gross loss and remaining deposit supply. A direct search from a single original through <!-- fig units -->`4` units agrees on peak loss, peak charge and peak loss with a unit return in <!-- fig cases -->`384` cases. Each row has <!-- fig live -->`624` zero-fee withdrawal schedules and <!-- fig forks -->`3456` concrete fork tests. The other original stays idle in the schedules.

**[Mixed search](search2.py)** with [transitions](model2.py) and [output](selfcheck2.out)

The mixed ranges are <!-- fig mixed-grid -->`1 or 2 originals, total 1..6, N=1..4, P=2,3, ordinary and fee 0..2`. The ordinary input and fee ranges apply to each transaction.

The main search gives every original the same script and key. Separate probes supply different scripts and keys. It sorts the initial values and tries both input orders for batches. Each positive ordinary total comes from a fresh input. The controls `F`, `E`, `A` and `F0` exclude it. The fee must fit the transaction. `A`, `E` and `Shared` try every partition of change from a single original, including no return. There is no separate count limit. The other rules allow at most one return per protected input. Mixed batches cannot split an original.

The balance search uses the shorter period length. It records whether a coin predates this period and starts new periods until no new state appears. A separate check tries <!-- fig ordered -->`408240` ordered proposals at initial totals through <!-- fig total -->`4`. The sets of protected outcomes agree with those from grouping equivalent payments.

The concrete schedules use both lengths. They pay all originals within `N` periods and append an empty period. At each tip they replace suffixes with empty blocks and restore them, at depths from a single block up to `P` plus one or the tip length, whichever is smaller. Each control has <!-- fig control-live -->`120` zero-fee schedules and <!-- fig control-forks -->`3240` forks. Each other row adds schedules with a unit fee fully sponsored, giving <!-- fig other-live -->`240` schedules and <!-- fig other-forks -->`6480` forks. Full payment assumes timely inclusion and an uncontested holder.

## Variants and their fate

In the pool rows a plus counts the fee and a zero omits it. All those rows spend from a single pool. The mixed controls spend from one original at a time. The state column lists what the rule uses. Height means the current coin's confirmation height unless specified. A counter tracks use in this period and clears at the boundary.

The result concerns **each original**. A separate key limit means `Q = ceil(sum(V)/N)` for a supplied common key. The mixed search checks for an excess over `Q` in every row. That limit holds on the grid only for `Key` and `Both`. The only printed failure of this separate test is for `Pair`. State counts sum cached searches in the pool rows and reachable states by starting case in the mixed rows.

<!-- variants -->
| Search | Code | Rule | State | States | Result and smallest failure |
|---|---|---|---|---|---|
| Pool | `A+` | Sum `ceil(x/N)` over spent coins. Allow splits. | Script pool, no history | 4352 | [fails](#split-and-fee) |
| Pool | `A0` | Same rounding. Omit the fee. | Script pool, no history | 18184 | [fails](#split-and-fee) |
| Pool | `B+` | Copy the updated record to all siblings, even unspent ones. | Original reference, value at activation, first spend height and use on each sibling | 5468 | holds on the grid |
| Pool | `B0` | Update all siblings. Omit the fee. | Same as `B+` | 14976 | [fails](#coin-records) |
| Pool | `C+` | Keep the record on at most one return. Allow repeat spends. | Same as `B+` | 5468 | holds on the grid |
| Pool | `C0` | Allow repeat spends. Omit the fee. | Same as `C+` | 14976 | [fails](#coin-records) |
| Pool | `D+` | Round the activation total by script. Allow merges and deposits. | Cap and counter per script | 42786 | [fails](#script-pool) |
| Pool | `D0` | Pool by script. Omit the fee. | Same as `D+` | 110902 | [fails](#script-pool) |
| Pool | `E+` | Split and merge within an original. Debit once. | Original reference, shared cap and counter | 5468 | holds on the grid |
| Pool | `E0` | Share the counter. Omit the fee. | Same as `E+` | 14976 | [fails](#counter-and-height) |
| Pool | `F+` | One positive withdrawal per period. At most one return. | Cap and height | 5468 | holds on the grid |
| Pool | `F0` | One withdrawal. Omit the fee. | Cap and height | 12352 | [fails](#counter-and-height) |
| Mixed | `F` | Treat every matching output as protected. Allow at most one and wait. | Cap and height | 1638 | holds on the grid |
| Mixed | `E` | Protect all matching outputs. Allow splits and merges. | Original reference, shared cap and counter | 3269 | holds on the grid |
| Mixed | `A` | Round each selected descendant again. Allow splits. | Original grouping, no use counter | 3920 | [fails](#split-and-fee) |
| Mixed | `F0` | Apply `F` and omit the fee. | Cap and height | 2111 | [fails](#split-and-fee) |
| Mixed | `One` | Apply `F`. With a sponsor only the first output can match. | Cap and height | 1638 | holds on the grid |
| Mixed | `Shared` | Apply `E`. With a sponsor protect only the initial run of matches. | Same as `E` | 3269 | holds on the grid |
| Mixed | `Back` | Use `One`. Deduct every payment to the script, down to zero. | Cap and height | 2136 | [fails](#sponsorship) |
| Mixed | `Waive` | Use `One`. Subtract the fee again when ordinary inputs cover it, down to zero. | Cap and height | 2111 | [fails](#sponsorship) |
| Mixed | `Funded` | Use `One`, require `b = f` and charge `Y`. | Cap and height | 1638 | holds on the grid |
| Mixed | `Pair` | Match by position. Check each actual loss. | Cap and height | 1638 | holds on the grid, [key fails](#several-originals) |
| Mixed | `Paper` | Match as in `Pair`. Check proportional shares in place of losses. | Cap and height | 1650 | [fails](#several-originals) |
| Mixed | `Ratio` | Require each actual loss to equal its proportional share and fit its cap. | Cap and height | 1638 | holds on the grid |
| Mixed | `Key` | Keep the positions and timing of `Pair`. Check only the shared ceiling. | Height, key reference, key cap and counter | 1730 | [fails](#several-originals), key holds on the grid |
| Mixed | `Both` | Check each actual loss and their sum per key. | `Pair` plus key reference, key cap and counter | 1598 | holds on the grid, key holds on the grid |

`Paper` and `Ratio` weight the total loss by current protected input values. They round down, then distribute remaining units by largest fractional part, breaking ties in input order. `Key` and `Both` add each key's actual losses to its counter. Deposits and exhausted coins leave its cap fixed.

Follow a failure link to the lines bearing that code name. The first gives the bound failure. Further lines cover any different failures with a unit return or with rounding. A pool trace gives input values, outside payment, fee and protected change. A mixed trace gives input positions as (original, coin), the ordinary amount, ordered outputs and fee. A negative original index denotes ordinary funds. `S` is the old script. `W` is an outside payment.

Both searches replay each printed failure in place of an empty block. The pool search minimizes target value, `N`, `P` and other balance, then searches breadth first. The mixed search starts with total value, number of originals, sorted values and `N`. Its first block search is breadth first. Read “smallest” in each search's order.

### Split and fee

Rounding each child grants fresh room. Omitting fees lets a single spend exceed the cap. The planted split repeats as the first bound failure.

<!-- traces Pool A+ A0 -->
```text
COUNTEREXAMPLE planted A+ split | V=2 N=2 P=2 other=0 h=0 | (2,) pay 0 fee 0 return (1, 1) | (1, 1) pay 2 fee 0 return () | gross 2 > 1
COUNTEREXAMPLE A+ bound, authority, reorg, dust, rounding | V=2 N=2 P=2 other=0 h=0 | (2,) pay 0 fee 0 return (1, 1) | (1, 1) pay 2 fee 0 return () | gross 2 > 1
COUNTEREXAMPLE A0 bound, authority, reorg | V=2 N=2 P=2 other=0 h=0 | (2,) pay 1 fee 1 return () | gross 2 > 1
COUNTEREXAMPLE A0 dust, rounding | V=2 N=2 P=2 other=0 h=0 | (2,) pay 0 fee 0 return (1, 1) | (1, 1) pay 2 fee 0 return () | gross 2 > 1
```

<!-- traces Mixed A F0 -->
```text
COUNTEREXAMPLE A planted bound, authority, replacement V=(2,) N=2 P=2 h=0 | in=((0, 0),) ordinary=0 out=(('S', 1), ('S', 1)) fee=0 | in=((0, 0), (0, 1)) ordinary=0 out=(('W', 2),) fee=0 | loss=(2,)
COUNTEREXAMPLE F0 planted bound, authority, replacement V=(2,) N=2 P=2 h=0 | in=((0, 0),) ordinary=0 out=(('W', 1),) fee=1 | loss=(2,)
```

### Coin records

`dust` asks about gross loss in a period with a unit return. `rounding` asks whether the **charge** itself exceeded the original cap. A fee omission can fail the dust test while the charge stays within the cap.

<!-- traces Pool B0 C0 -->
```text
COUNTEREXAMPLE B0 bound, authority, reorg | V=2 N=2 P=2 other=0 h=0 | (2,) pay 1 fee 1 return () | gross 2 > 1
COUNTEREXAMPLE B0 dust | V=2 N=2 P=2 other=0 h=0 | (2,) pay 0 fee 0 return (1, 1) | (1, 1) pay 1 fee 1 return () | gross 2 > 1
COUNTEREXAMPLE C0 bound, authority, reorg | V=2 N=2 P=2 other=0 h=0 | (2,) pay 1 fee 1 return () | gross 2 > 1
COUNTEREXAMPLE C0 dust | V=2 N=2 P=2 other=0 h=0 | (2,) pay 1 fee 0 return (1,) | (1,) pay 0 fee 1 return () | gross 2 > 1
```

**Separate height check.** The `C0` dust line ends with a fee-only spend. That row omits fees. [The checker](check.py) also uses its exact amounts with `Pair`, counting the fee. The second spend fails in the same block and in a replacement of the following empty block. It succeeds at the boundary. Forgetting just the birth height in a copy of the surviving state admits both early spends. This last comparison is an extra test.

### Script pool

The other output can stay untouched. Its presence alone raises the script allowance.

<!-- traces Pool D+ D0 -->
```text
COUNTEREXAMPLE D+ bound, authority, reorg, rounding | V=2 N=2 P=2 other=1 h=0 | (2,) pay 2 fee 0 return () | gross 2 > 1
COUNTEREXAMPLE D+ dust | V=2 N=2 P=2 other=1 h=0 | (2,) pay 0 fee 0 return (1, 1) | (1, 1) pay 2 fee 0 return () | gross 2 > 1
COUNTEREXAMPLE D0 bound, authority, reorg | V=2 N=2 P=2 other=0 h=0 | (2,) pay 1 fee 1 return () | gross 2 > 1
COUNTEREXAMPLE D0 dust | V=2 N=2 P=2 other=0 h=0 | (2,) pay 0 fee 0 return (1, 1) | (1, 1) pay 1 fee 1 return () | gross 2 > 1
COUNTEREXAMPLE D0 rounding | V=2 N=2 P=2 other=1 h=0 | (2,) pay 2 fee 0 return () | gross 2 > 1
```

### Counter and height

Even a limit of one withdrawal leaves the fee inside the loss.

<!-- traces Pool E0 F0 -->
```text
COUNTEREXAMPLE E0 bound, authority, reorg | V=2 N=2 P=2 other=0 h=0 | (2,) pay 1 fee 1 return () | gross 2 > 1
COUNTEREXAMPLE E0 dust | V=2 N=2 P=2 other=0 h=0 | (2,) pay 0 fee 0 return (1, 1) | (1, 1) pay 1 fee 1 return () | gross 2 > 1
COUNTEREXAMPLE F0 bound, authority, reorg | V=2 N=2 P=2 other=0 h=0 | (2,) pay 1 fee 1 return () | gross 2 > 1
COUNTEREXAMPLE F0 dust | V=3 N=3 P=2 other=0 h=0 | (3,) pay 1 fee 1 return (1,) | gross 2 > 1
```

### Sponsorship

In `Back`, the later payment to the old script stays ordinary. In `Waive`, the ordinary input already pays the fee.

<!-- traces Mixed Back Waive -->
```text
COUNTEREXAMPLE Back planted bound, authority, replacement V=(2,) N=2 P=2 h=0 | in=((0, 0), (-1, 0)) ordinary=1 out=(('W', 2), ('S', 1)) fee=0 | loss=(2,)
COUNTEREXAMPLE Waive planted bound, authority, replacement V=(2,) N=2 P=2 h=0 | in=((0, 0), (-1, 0)) ordinary=1 out=(('W', 2),) fee=1 | loss=(2,)
```

### Several originals

`Pair` exceeds the key ceiling while respecting each coin. `Paper` takes too much from the first coin. `Key` takes too much from the larger coin without spending its neighbour.

<!-- traces Mixed Pair Paper Key -->
```text
COUNTEREXAMPLE Pair key ceiling V=(1, 1) N=2 P=2 h=0 | in=((0, 0), (1, 0)) ordinary=0 out=(('W', 2),) fee=0 | loss=(1, 1)
COUNTEREXAMPLE Paper planted bound, authority, replacement V=(2, 3) N=2 P=2 h=0 | in=((0, 0), (1, 0)) ordinary=0 out=(('W', 3), ('S', 2)) fee=0 | loss=(2, 1)
COUNTEREXAMPLE Key planted bound, authority, replacement V=(1, 2) N=2 P=2 h=0 | in=((1, 0),) ordinary=0 out=(('W', 2),) fee=0 | loss=(0, 2)
```

## Where the two models disagree

- **Common rules.** `F+` and `E+` agree with `F` and `E` on the per-original result. The split, omitted fee and pooled allowance failures recur. Mixed `A` splits within an original. `Key` groups by a supplied key. Neither repeats the full script pool search. The separate comparison of individual proposals reported by the authors is absent from both records. The mixed search does not repeat the larger grid, the sibling records or the dust and rounding tests.
- **State.** `F+` uses the cap and height. `A+` carries no history and fails. Neither search measures storage or establishes a minimum.
- **Deposits.** `D` absorbs a fresh payment to the script with the old cap and counter. Its pool total can rise. The other pool rules keep that payment separate. The mixed rules distinguish an ordinary deposit from a matched return.
- **What the transaction shows.** The pool search sees one declared change script and a total paid away. It cannot see a payment to that script inside the total. The probe for a forged record puts it in an amount slot. There is no input field for a fabricated history. The mixed search reads the actual order and scripts.
- **Authority and replay.** A bit stands for authorization of every input. A gross excess also fails the combined authority and replacement tests. The trace shows excess spending. It gives no evidence of a bad signature or a replay difference. The mixed rows report structural checks and replay separately.
- **Several coins.** For script pools the search takes the smaller of the target balance and the pool peak. Its witness leaves the other coin idle. It assigns no part of a mixed return to a particular original. Separate pools are searched independently. The mixed schedules exercise all originals together. They spread indivisible extras across periods, including under the key ceiling.
- **Forks.** The pool search reuses forward sets at forks. Its concrete plan replaces a deposit and empty blocks with spends at period ends, then rolls back. The mixed search also tries to spend room already used in a surviving prefix. Neither tries every pair of branch histories.
- **Omissions.** The searches do not remove each condition in isolation. Neither record gives a failure for dropping the marker, copying stale counters, banking unused room or clearing the surviving state on rollback.

## What is not covered

Periods are aligned. A spend in the last block of a period can be followed by another in the very next block. Both can take a full allowance if enough remains. There is no rolling limit over the last `P` blocks.

Neither search caps the total released per block across many coins. The mixed search can take a common key as given. Recognising one behind different scripts remains open. Neither search combines unrestricted splits and batches of different originals.

The checks do not establish ownership, real signature validity, priority between claimants or a recovery path. A recovery path beside the limit, for a holder whose evidence was anchored in advance, is modelled separately in [with-evidence/](with-evidence/). The amount rules admit a fee-only spend with no represented output. Relay, actual transaction limits, storage cost, forks through activation and anything beyond these grids remain open.

## Check it

Run <!-- fig command -->`python3 -B check.py` from this folder with the standard library and assertions enabled. The expected last line is <!-- fig last -->`OK. Both searches match their records. All figures and traces match.`

The recorded run took <!-- fig time -->`31.23 s` on this machine. [The run record](PLANTED.md) gives the timing and the failures after changing a figure and a trace in a copy.
