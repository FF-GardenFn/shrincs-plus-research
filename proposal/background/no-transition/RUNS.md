# Reproducing the figures

From the directory containing `material/` and `out/`, run:

```sh
python3 -B run.py
```

This is the complete check. It runs the four scripts below in order in one process. Use Python 3.11 or newer for the draft’s integer serialization defaults. All imports are from the standard library or this directory. No network, subprocesses, stored keys, or third-party packages are needed. Keep assertions enabled; `-B` suppresses bytecode files.

**CHECKED.** The expected scientific outputs are below. The measured wall/CPU times in the table exclude interpreter startup; the runner prints its own timings, which will vary. The full run took about 5.03 s inside the process and peaked at 22.8 MiB resident memory on this laptop.

| Individual command (also runnable on its own) | Expected output | Wall / CPU in full run |
|---|---|---:|
| `python3 -B layout.py` | All fields at the offsets below, then three totals/target lines | 0.008 / 0.007 s |
| `python3 -B costs.py` | Signing and verification calibration, selection costs, stateful integer savings | 0.021 / 0.020 s |
| `python3 -B batches.py` | Twelve lines of same-key batch results | 0.016 / 0.016 s |
| `python3 -B witness.py` | Two stateless round trips and a tag/length check | 4.984 / 4.932 s |

**Layout output — CHECKED.** Intervals exclude their right endpoint. The script prints `start:end  size  field`; these are all its intervals, grouped compactly. The original first run, before any selection or batch calculation, already matched the published signature sizes.

| Field group | Intervals printed (each column in wire order within a group) |
|---|---|
| Indicator, R | 0:1; 1:17 |
| FORS 0–4, secret then path | 17:33, 33:241; 241:257, 257:465; 465:481, 481:689; 689:705, 705:913; 913:929, 929:1137 |
| FORS 5–9, secret then path | 1137:1153, 1153:1361; 1361:1377, 1377:1585; 1585:1601, 1601:1809; 1809:1825, 1825:2033; 2033:2049, 2049:2257 |
| XMSS 0 | 2257:2769, 2769:2817, 2817:2961 |
| XMSS 1 | 2961:3473, 3473:3521, 3521:3665 |
| XMSS 2 | 3665:4177, 4177:4225, 4225:4369 |
| XMSS 3 | 4369:4881, 4881:4929, 4929:5073 |
| XMSS 4 | 5073:5585, 5585:5633, 5633:5777 |

```text
FORS=2240; hypertree=3520; bare SLH=5776; SHRINCS=5777
FXMSS wrapped=548..4619
draft targets (transcription only): category 1, stateless budget 2^40
```

**Cost output — CHECKED.** Hash counts refer to SHA256 compression calls, not elapsed time. The variable WOTS work is averaged over the exact distribution of the sum of the message digits. This accounting assumes an independent uniform hash digest, cached seed and keyed HMAC pad states, and no computation of the unused final root. The script also checks the draft’s combined key generation cost for its depth-31 unbalanced example. The WOTS+C counter estimate uses independent uniform grind hashes; conditioning on a successful stock signing has no effect at the precision printed.

```text
SLH verify=467..2792; stateful verify=255..509
SLH sign mean=1707228.877 -> 1707229; computing unused final root=1707515
top tree=292351; complete FORS=245753; HMAC(R)=3; H_msg=4
selected stock trials: fresh opt_rand, independent target bytes
1 B: 256 calls, ~437050624 compressions at published mean; R-only prefilter adds ~765 with cached HMAC pads
2 B: 65536 calls, ~111884959744 compressions at published mean; R-only prefilter adds ~196605 with cached HMAC pads
3 B: 16777216 calls, ~28642549694464 compressions at published mean; R-only prefilter adds ~50331645 with cached HMAC pads
1 B at cap 256: hit=0.632840; mean calls=162.0071; least saved=0
stateful counter hit=0.015226299; mean trials=65.6758; Pr[counter <256]=0.980315
UX depth 255: shortening index to one byte saves 6.125 B mean; range 0..7
```

**Batch output — CHECKED.** “Copies” removes repeated address/value fields. “Frontier” also removes a sibling if another opening computes it. The program uses exact fractions for stateless expectations, checks them by exhaustive enumeration on a small tree, and enumerates every valid consecutive starting position for the two stateful examples. `start=0` is the common separate case in which a new key starts with the batch.

```text
SL m=2: HT copies 16.0000, frontier 48.0000, WOTS 1.0959, FORS copies 4.55e-12, FORS frontier+secrets 1.36e-11 B
  copies incl WOTS+FORS 17.0959; frontier incl WOTS+FORS 49.0959; minima 0, 32 B
BX depth=8, m=2: copies mean/min 96.5020/0; frontier mean/min 128.5020/32; start=0 frontier 144 B
UX depth=31, m=2: copies mean/min 240/0; frontier mean/min 272/32 B
SL m=5: HT copies 117.0286, frontier 245.0286, WOTS 10.9376, FORS copies 4.55e-11, FORS frontier+secrets 1.36e-10 B
  copies incl WOTS+FORS 127.9661; frontier incl WOTS+FORS 255.9661; minima 64, 192 B
BX depth=8, m=5: copies mean/min 385.5238/320; frontier mean/min 513.5238/448; start=0 frontier 528 B
UX depth=31, m=5: copies mean/min 960/96; frontier mean/min 1088/224 B
SL m=20: HT copies 1048.1961, frontier 1656.1961, WOTS 205.8040, FORS copies 8.64e-10, FORS frontier+secrets 2.59e-09 B
  copies incl WOTS+FORS 1254.0000; frontier incl WOTS+FORS 1862.0000; minima 800, 1408 B
BX depth=8, m=20: copies mean/min 1829.2658/1760; frontier mean/min 2437.2658/2368; start=0 frontier 2480 B
UX depth=31, m=20: copies mean/min 4560/2736; frontier mean/min 5168/3344 B
```

**Wire output — CHECKED.** The fixture loads the marked algorithm definitions directly from the draft. It generates a public test key and selects one example that meets the FORS agreement predicate and one that misses. It signs those messages with the draft code, checks exact reconstruction, verifies both, rejects the redundant long encoding and checks that the restored signatures fail on a changed message. It also exercises the stateful verifier on a stock signature. This test checks the proposed single-signature encodings; it is not a batch consensus implementation.

```text
FORS agreement=True: 5777 -> 5776 -> identical, verified
FORS agreement=False: 5777 -> 5777 -> identical, verified
indicator: 256 distinct body lengths; 5777 and 548 B examples verified
```

Source inspection and development commands follow for completeness. The `cat`, `rg`, and `sed` outputs are selections of the supplied files; the output column identifies the selection instead of duplicating the material. **ESTIMATED** read-command wall times: under 0.5 s each including tool overhead. They are not part of the reproduction run.

| Command | Expected output |
|---|---|
| `pwd` | Workspace root ending in `fit/c` |
| `rg --files --hidden -g '!.git/**' -g '!**/__pycache__/**'` | Workspace input filenames |
| `cat -n material/spec/SHRINCS.md` | Numbered draft; long output truncated in the interactive view |
| `rg -n '^(###? \|[A-Z_0-9]+ =)\|sig(_fors\|_ht\|_xmss\|_wots\|_idx\|nature)? ?\+=' material/spec/SHRINCS.md` | Section headings, constants and signature appends |
| `sed -n '202,446p' material/spec/SHRINCS.md` | Design constraints and parameter tables |
| `sed -n '1937,1967p;2047,2072p;2563,2594p;2682,2764p' material/spec/SHRINCS.md` | Field construction, hypertree, forest and message selection |
| `mkdir -p out` | No output |
| `cat -n material/spec/PROPOSAL-first-post.md material/spec/THREAD-NOTES.md` | Numbered proposal and discussion notes |
| `cat material/challenge/RULES.md material/challenge/BOARD-NOTES.md material/ours/README.md` | Challenge contract, board and technique map |
| `cat material/challenge/BOARD-NOTES.md material/ours/challenge/p824/z1/SPEC.md` | Board and subtree search specification |
| `sed -n '1,65p' material/ours/challenge/f5/SPEC.md material/ours/challenge/p831/COMMON.md` | Opening lines of the concatenated stream, on ranking |
| `sed -n '1,55p' material/ours/challenge/p831/COMMON.md` | Pilot half-root agreement |
| `sed -n '1,58p' material/ours/challenge/p824/k3/REPORT.md` | Scope and limits of the family floor |
| `sed -n '448,500p;831,955p;1024,1204p;1335,1408p;1561,1805p' material/spec/SHRINCS.md` | Padding, hashes, chains and counters |
| `sed -n '2116,2260p;2363,2412p;2822,2979p' material/spec/SHRINCS.md` | Tree shapes, verification, keys and state rules |
| `sed -n '970,1023p;1108,1204p;1309,1336p;1878,1935p;1968,2017p;2452,2561p;2621,2654p;2760,2822p' material/spec/SHRINCS.md` | Hash frames and signing/verification loops |
| `rg -n '1707229\|1,707,229\|midstate\|inner pad\|HMAC\|uppermost\|top-layer\|final root\|signing counts\|compression counts' material/spec/SHRINCS.md` | Published averages and hash caching notes |
| `sed -n '603,824p' material/spec/SHRINCS.md` | Address types and wire formats |
| `sed -n '498,603p;1205,1334p;1410,1560p;1806,1936p;1994,2018p;2076,2115p;2292,2360p' material/spec/SHRINCS.md` | Draft helper definitions, index conventions and algorithms |
| `rg -n 'DOC START\|CHAIN_COUNT' material/spec/SHRINCS.md -g '*.md'` | Tagged executable definitions and chain counts |
| `cat -n out/REPORT.md` | Numbered working report |

**CHECKED calibration history.** The first draft of `python3 -B costs.py` failed the signing-cost assertion in 0.14 s. A diagnostic `python3 -B -O out/costs.py` (0.18 s) printed 1,707,231 with the two HMAC pad blocks charged each time. Reusing those fixed pad states reproduced 1,707,229. The corrected assertion-enabled standalone runs took 0.17 s and 0.05 s, including startup. The original standalone layout and batch runs each took about 0.15 s; the standalone wire run produced the same three lines as the timed run. No result relies on disabled assertions.

A working word-count check was `python3 -B -c 'from pathlib import Path; t=Path("out/REPORT.md").read_text().splitlines(); print(sum(len(s.split()) for s in t if not s.startswith("|")), "words outside tables")'`. It printed the then-current prose count (1,029) in 0.09 s. The final integrity check below checks the current files instead.

```sh
python3 -B - <<'PY'
from pathlib import Path
import re
out = Path("out")
report = (out / "REPORT.md").read_text()
words = sum(len(line.split()) for line in report.splitlines() if not line.startswith("|"))
links = re.findall(r"\]\(([^)]+)\)", report)
assert all((out / link.split("#")[0]).is_file() for link in links)
files = [p for p in out.rglob("*") if p.is_file()]
assert words <= 1250 and sum(p.stat().st_size for p in files) < 50_000_000
print(f"{words} words outside tables; {len(links)} local links resolve; {len(files)} files under 50 MB")
PY
```

**CHECKED expected output:** `1162 words outside tables; 13 local links resolve; 7 files under 50 MB` (0.06 s). A preceding editorial check used the same command and reported 1,160 words in 0.14 s.

