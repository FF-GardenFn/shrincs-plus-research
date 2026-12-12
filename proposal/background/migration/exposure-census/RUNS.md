# Run at block 978,959

**Record.** All times on 12 December 2026 are Eastern. The dates in the tables use UTC block header
times. This is a reconstruction from the run notes and [summary](tables/summary.json). Minute ranges
are approximate. We give the counters and final messages in place of per-file progress. Where the
notes give no exit status or individual timer we leave it open. Run the commands in
[Repeating the pass](README.md#repeating-the-pass) from this folder. The paths below are relative
to a new working copy.

## Before the pass

On 11 December we checked the checksum file under eight builder signatures and pinned the hash of
the 32.1 release archive. At installation the hash had to agree with both the pin and the checksum
entry. We checked detached signatures from the pinned key set, counting distinct primary keys.
The minimum was three. The number printed at installation is not in the record. The
[release check](README.md#release-and-snapshot) gives the command, digest and key revision.
The node used a 20,000 MiB cache setting, unpruned mainnet data, a separate block volume,
listening disabled and a requested stop at 978,959. There is no elapsed time for initial sync.

The separate sample check on 11 December used nine public blocks and two constructed blocks. The
independent reader built its own snapshot and compared all nonempty cells of each CSV. The snapshot
mix includes constructed payments chosen to test publication rules. It is not a historical unspent set.

| Table | Cells compared | Differences |
|---|---|---|
| by-type | 6 | 0 |
| hashed-all | 32 | 0 |
| exposed-hashed | 33 | 0 |
| p2pk | 5 | 0 |

There were 1,338 test coins, 560 matched hashed coins and 18 constructed cases. The comparison exited
0. The full suite passed 27 tests. The mutation driver first required a passing baseline, then caught
20 of 20 single-line changes in separate copies, exit 0. These are historical results with the public
sample present. The independent reader checks the selected cases. Its treatment of ambiguous input
shapes need not agree on arbitrary inputs.

## Snapshot and first check

- **04:40.** Shutdown finished at 978,962. We restarted with peer connections and name discovery
  disabled and cleared the stop height.
- **04:42 to 04:54.** We asked the node for the snapshot at 978,959, then stopped it. The file was
  9,230,283,426 bytes. The node reported 161,904,457 coins. The two hashes below are the base block
  and the commitment to the UTXO set, respectively.

```sh
bitcoin-cli -datadir="$PWD/node" dumptxoutset "$PWD/utxo.dat" rollback '{"rollback":978959}'
```

```
00000000000000000001dc98737b29c470810baf809b94123bbd4e647efa52e8
efd726d9d937f982b883a9284be4c96c0a4b840d17bab66a028420bb235b4759
```

**04:57 to 05:16.** The snapshot step took 1,142.851 seconds and peaked at 171 MB.
The database occupied about 3.5 GB.

```sh
python3 -I -B census/census.py snapshot --snapshot utxo.dat --work work --bitmap-bits 34
```

```
snapshot: 161904457 coins, 51990655 distinct hashed scripts, 2012151984183232 satoshis
```

**05:17.** The first comparison used the snapshot database before any historical lookup.

```sh
python3 -I -B queries/first_check.py work/snapshot/coins.db work/snapshot/meta.json tables/public/quantum-by-type-2026-12-06.csv
```

It printed each type in both sources and `FIRST CHECK PASS`. Totals were 161,904,457 outputs and
2,012,151,984,183,232 satoshis on each side. The zero anchor row also agrees.
[The saved comparison](tables/extra/first_check.out) is reconstructed from the final type table
and summary because the original console output was not retained.

## Pilot and scan

**05:18 to 05:24.** The first pilot was stopped during the header index. Serial reads gave about
146 headers per second. **05:25.** We changed that index to read files with 24 threads, collecting
results in file order. The observed rate was about 1,240 reads per second. The run notes record
another pass of the tests and independent check after the change.

**About 05:25 to 05:39.** The restart entry is marked 05:26. The header selection took 821 seconds.
The pilot used 16 evenly spaced files from `blk00000.dat` through `blk05903.dat`.

```sh
python3 -I -B census/census.py scan --blocks archive/blocks --work work --workers 8 --pilot 16
```

It selected 978,960 headers. Each file took 25 to 46 seconds and gave 25,540 to 66,555 records.
The largest recorded worker high-water mark was 830 MB including the shared bitmap.

| Projected over 5,904 files from the pilot | Estimate |
|---|---|
| Transactions | 1.55 billion |
| Inputs | 3.48 billion |
| Outputs | 3.91 billion |
| Probes | 21.4 billion |
| Bitmap passes | 971 million |
| Per-file records | 242 million |
| Record space | 9.5 GB |
| Worker seconds | 177,980 |
| Ideal time with eight workers, excluding join and headers | About 6.2 hours |

**05:40.** We started the full scan. The new header index selected the same branch. Sixteen
checkpoints were already complete.

```sh
python3 -I -B census/census.py scan --blocks archive/blocks --work work --workers 8
```

```
scan: 978960 selected headers, 5888/5904 files to process, workers=8
```

**07:36.** At 1,643 of the remaining 5,888 files we read only the snapshot database.

```sh
python3 -I -B queries/coins_per_script.py work/snapshot/coins.db
```

[The output](tables/extra/coins-per-script-978959.txt) gives five bins for each class and the combined
set. The total line gives 51,990,655 scripts, 106,913,454 coins and 18,214,528 BTC rounded to
whole BTC. Of those scripts, 45,597,010 had one coin. This query does not use publication history.

**12:02.** All 5,888 remaining files were processed. **12:10.** The join finished and the scan
exited 0. The header index and file processing took 22,887.946 seconds. The join took 535.953 seconds.
The timing for this invocation excludes the pilot. Workers selected 978,960 blocks and discarded six
frames. The record does not split those six by reason. Across the files there were 227,545,884
records taking 8,958,439,620 bytes.

```
join: 227545884 per-file records, 569431527 payment and 483879244 publication matches
scan complete: 1491979652 transactions, 3589661340 inputs, 4046371424 outputs
```

**12:10 to 12:13.** We wrote the four CSVs and summary, exit 0.

```sh
python3 -I -B census/census.py tables --work work --out repeat
```

```
tables: 161904457 coins, 2012151984183232 satoshis, 43967636 exposed hashed coins
```

The same tables command checks all five files byte for byte if run on the same work state and
destination before adding any files to that destination. A new pass has new timings.
[replay.py](check/replay.py) compares only invariant fields between runs.

## After the pass

**12:23.** We copied the tables and compared the type, hash and P2PK totals with one another
and with the two public tables. The original check exited 0. The
[repeated check](crosscheck.out) prints the annual differences and the comparisons at other heights.

```sh
python3 -I -B crosscheck.py
```

**12:26 to 12:45.** The following queries are listed in the order of the run notes. There are no
individual timers. They read the saved databases or snapshot without changing them.

```sh
python3 -I -B queries/exposed_concentration.py work
python3 -I -B queries/first_paid_all.py work
python3 -I -B queries/before_or_after.py work
PYTHONPATH=census python3 -B queries/p2pk_keys.py utxo.dat
```

| Output | Result at the base block |
|---|---|
| [Concentration](tables/extra/extra-concentration.txt) | 8,976,102 matched scripts with 528,538,929,162,493 satoshis. The largest 125 reach half. |
| [First payment](tables/extra/extra-first-paid.csv) | Matched and unmatched by class and first payment year. First payments through 2011 account for 15,898 matched scripts. |
| [Order](tables/extra/extra-before-after.csv) | 6,916,390 outputs before first publication, 3,227,209 in the same block, 33,824,037 later. |
| [P2PK keys](tables/extra/extra-p2pk-keys.txt) | 44,331 outputs on 37,399 keys, 170,286,879,102,067 satoshis. |

The [query checks](extra_totals.out) reconcile the CSV results to the pass and check the totals
printed by the other queries. To compare a new run, save the outputs under `repeat/extra/` as in
[Read-only queries](README.md#read-only-queries). The first database check and the coins-per-script query can both run
before the historical pass. The rank query prints tagged hashes and the P2PK query prints truncated
public keys in addition to the aggregates.

```sh
python3 -I -B extra_totals.py
python3 -I -B verify_readme.py
python3 -I -B check/replay.py repeat
```

## Working space

GB and MB are decimal. The original sizing exercise assumed an archive of about 790 GB and 80 GB
free on fast storage with another 150 GB free on the block volume. Those figures describe a budget.
We have no measurement of total disk use, total memory or the number of installed cores.

- During the sort, 161,904,457 records at 45 bytes take 7.29 GB. An intermediate merge of up to
  32 runs of 512,000 rows needs up to another 0.74 GB. The runs and the 3.5 GB snapshot database
  overlap during the final load.
- At join, allow for the 3.5 GB database, 8.96 GB of records, the bitmap and the growing result
  database. With a 34-bit bitmap the directory and at most one word per script take at most about
  0.47 GB. A sizing run used 231.6 MB for 5,000,000 observations including its header table.
  At the same ratio 51,990,655 observations take about 2.41 GB. Before rounding the terms give about 15.33 GB
  before filesystem overhead. Allow at least 20 GB of free work space for this record density,
  in addition to the archive, node data and 9.23 GB snapshot. Recheck the pilot on another archive.
- The planning allowance for the parent was 2 to 3 GB. The worker memory figures include shared
  pages. The concentration query also sorts balances in memory. Its peak was not recorded.
  Sync and scan did not run together.

## Tests and changes to this copy

Run the [checks](README.md#checks-and-files) from this folder. With only the manifest available,
`python3 -I -B check/offline.py` passed 21 of the 27 test cases, exit 0. It selects the cases without
altering the tests. The following six require the public files.

| Module | Test case |
|---|---|
| test_00_real | `test_real_blocks_and_sampled_inputs` |
| test_formats | `test_merkle_corruption` |
| test_pipeline | `test_cli_rejects_damage` |
| test_pipeline | `test_plain_and_xor` |
| test_pipeline | `test_reuse_file_checkpoints_after_join_interruption` |
| test_scale | `test_pilot_reuses_evenly_spaced_checkpoints` |

We also ran the six read-only queries on the constructed linked example from the tests.

```sh
python3 -I -B check/queries.py
```

The [query check](check/queries.out) exited 0. It reported 13 coins worth 142 satoshis, seven
hashed scripts and six matched coins worth 95 satoshis. Three later coins reuse earlier scripts.
The first-payment test therefore distinguishes script age from coin age.

The corruption case reads block 100,000. For the full suite, mutation driver and benchmark, restore
the nine blocks and transaction samples with [fetch_fixtures.py](check/fetch_fixtures.py).
The [manifest](check/fixtures-MANIFEST.json) gives their heights and digests. For the optional
sizing run, after exporting `CENSUS_INPUTS` as above, use the following command.

```sh
(cd census && python3 -I -B tests/benchmark.py --report ../benchmark.json)
```

- **Census.** The only edit to the supplied tree was the comment at
  [chain.py, lines 114 and 115](census/btcensus/chain.py#L114). It now gives the serial rate and
  date in the first person. The 24-thread change was already in the code used for this pass.
  No executable code, diagnostics or tests changed.
- **Checks.** We placed the manifest beside the download script, made the digest pins mandatory
  and changed the request identification string. The separate reader uses that manifest, checks
  the digests and requires an unused destination instead of removing a directory. We reworded
  its heading and result label and added `--constructed` for a run without the sample. That mode
  substitutes a fixed public point and one input for the publication from block 100,000.
  It leaves the eighteen expected cases unchanged. It found 16 matches in 18 test outputs and
  no differing cells, exit 0. It does not exercise the real-block part of the test.
- **Queries and tables.** We added `--tables` to the first check to reconstruct its comparison
  without the database. The other five queries, the five measurement files, five supplied query
  reports and two public tables are unchanged. We adjusted the paths of the two reconciliation
  scripts, reworded the heading of `crosscheck.py` and regenerated their outputs. The metadata
  in [run.json](tables/run.json) transcribes the run notes, release checks, sizing exercise and
  test record. [earlier.csv](tables/earlier.csv) transcribes the comparison inputs with their post links.
