# Reproducing the study

From this folder, run the commands in order with the standard library and RIPEMD-160
available in `hashlib`. Leave assertions enabled. The simulation rewrites the three
products below. The two verifiers can also check an existing copy without rewriting it.

| Command | Recorded exit | Output |
|---|---|---|
| `python3 -B offline_migration_bip143_check.py` | 0 | [digest](logs/digest.txt) |
| `python3 -B rulecheck.py` | 0 | [rulecheck](logs/rulecheck.txt) |
| `python3 -B sim.py` | 0 | [simulation](logs/simulation.txt) |
| `python3 -B verify.py --data-only` | 0 | [data](logs/data.txt) |
| `python3 -B runs.py` | 0 | [runs](logs/runs.txt) |
| `python3 -B verify.py` | 0 | [verify](logs/verify.txt) |
| `python3 -B verify_readme.py` | 0 | [readme](logs/readme.txt) |

## Regenerated files

| File | Bytes | SHA-256 |
|---|---|---|
| [results.tsv](results.tsv) | 127,565 | `c2eb17eb492492aac982684193a4a707c2544e13eff05af91fbf0da31d0caf20` |
| [sizes.json](sizes.json) | 604 | `fc4ded7877a6513afcb81bf5c2c663865ee4d3bc087eba9756b56ed114bf884e` |
| [REPORT.md](REPORT.md) | 80,977 | `3408b8e3fbd829b6d015b5d9354624ca7367935f99cdeca9d068db73b7ddf081` |

The [receipt](run-receipt.json) records these runs. Elapsed times in the logs can vary.
The [reference](reference.json) gives the original table digest and fixture fingerprints.
The [source manifest](inputs.sha256) covers the local experiment and its checks.
See [the study](README.md) for the changes to the original layout and dependencies.
