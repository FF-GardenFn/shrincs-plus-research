# Reproducing the stateless frontier

From the repository root, after `python3 proposal/fetch_sources.py` has placed the specification in `proposal/spec/`, run:

```sh
python3 -B proposal/background/signing-frontier/reproduce.py
```

This is the entire calculation in one interpreter, including the regression **before** the wider search. It uses only the standard library and writes `frontier.tsv`, `marginals.tsv`, `sensitivity.tsv` and `REPORT.md` in this folder. It reads [the mixed-layer study](../../mixed-layers/), [the stateless cost study](../stateless-costs/) and `proposal/spec/SHRINCS.md`. No generated grid or result file is an input to the optimization. No network, installation, signature generation, device benchmark, multiprocessing or spec-code execution is involved. The two studies' code is imported read-only with bytecode caching disabled. The driver binds the two different modules named `model` separately.

In a fresh interpreter, to regenerate all four outputs, compare their bytes to the delivered copies, parse all the TSVs, and check the counterfactual witnesses:

```sh
python3 -B proposal/background/signing-frontier/verify_replay.py
```

**CHECKED.** Both commands exited 0. The final clean calculation took 6.377 s inside Python; the separate byte comparison and readback, including a fresh complete calculation, took 6.487 s. Both recover 5,115 B at V0/1×/0 and 5,131 B at V0/1×/+2.237718 with the 11-bit filter. All 36 rows passed. Expected hashes (UTF-8, LF, same input files and Python/libm):

| File | SHA-256 |
| --- | --- |
| frontier.tsv | `97c8e44a3279700d4f3cb7e5e4c8d654bdfddf74884d3e4fa09abd8a66934eb3` |
| marginals.tsv | `5fda30b39f67693a93e3aee983cd858aa6ba0670cf47a19066228584d2d46567` |
| sensitivity.tsv | `663fbe7362d1aa61f0ccc09821793bbf6515a91ef1afe2b6238003083b79571a` |
| REPORT.md | `bf801880818f6f2998d07bae5845dacb327d9204e8834fcb19cf7d8af93757ab` |

**CHECKED, rerun in this repository's layout (2026-12-10).** `reproduce.py` exit 0, 6.15 s inside Python; `verify_replay.py` exit 0, 6.15 s. `frontier.tsv`, `marginals.tsv` and `sensitivity.tsv` are byte-identical to the first run's. `REPORT.md` differs from the first run's (`c0632ce2...`) only in its two links to the studies, which now point within this repository; the hash above is the one in this folder.

**CHECKED.** Replay environment: CPython 3.15.2, Darwin arm64. In the first run the 33 staged input files had bundle digest `2bc5ed694cb565db486c36dbd4104bff12e79520a500be4e3dabc3571bcbd25a`. It hashes the sorted relative filename, a space, its hex SHA-256, and LF, for every file under `inputs/`; the exact command is below. In this repository the same inputs are `proposal/mixed-layers/`, `proposal/background/stateless-costs/` and `proposal/spec/SHRINCS.md`. The study scripts here differ from the staged copies only in the lines that locate files, and the specification here is the revision the proposal links (`f6ec72bc`) where the first run read `ab78e53e`; the scripts read five integer constants from it, equal at both revisions. The outputs are unchanged. Arithmetic comparisons use unrounded model values; the exported decimal columns have fixed precision. The budget, floor and row ordering, tie selection and TSV serialization do not depend on clocks or random seeds.

**CHECKED.** Final calculation, serial stage wall times from `perf_counter` (s); each completed normally within the same process.

| Stage | Wall s |
| --- | ---: |
| Original-search and new-search regression, byte search and ties | 1.993816 |
| Independent winner audits and integer budget checks | 1.422206 |
| Mixed-family cap-removal searches | 0.859149 |
| Other study grids, plus shorter counterfactuals | 2.097419 |
| Export and report | 0.003973 |

**How the byte search works.** [check.py](check.py) reads the draft parameters, runs the original V0 search at the two reuse floors, and checks the two published witnesses with the study's independent audit. [solve.py](solve.py) separately searches the grid from below each byte bound. Its 5,131-byte ceiling comes from a priced witness feasible in every primary cell. It is an upper bound, not an answer supplied to a cell. The driver explicitly tests the V0/1× size and size minus one at both floors before proceeding. No offsets, caps, hash prices or security exponents are fitted to those checks.

For each allowed FORS height/count and total hypertree height, take the minimum filter satisfying direct binomial ITSR at the requested floor. A larger filter leaves wire and verification unchanged but raises signing cost and miss probability. Eliminate forests whose rounded 256-bit fields cannot fit or whose wire is already too long even granting the fewest possible layers and chain values. The old draft-only forest-build, signing and constant verifier pruning is not applied to the sweep. Filter 19 already exceeds 4× P99 from the message trials alone. Other ranges are the implemented grids: the results are explicitly bounded to them.

Enumerate unordered T/C format multisets and try each distinct top. For a tree-unit cost uᵢ = wᵢ nᵢ + tip(nᵢ) + 1, AM–GM gives Σ 2ʰⁱuᵢ ≥ d · 2^((H + Σ log₂ uᵢ)/d). Combine this with optimistic top-suffix credits, filter-only mean/P99 floors, wire bounds and optimistic format verification. Nonnegative linear combinations of those bounds remove branches. The V1 and V2 ceilings are nondecreasing in byte size: the ceiling at the search ceiling is safe for pruning, but at the leaf both are retested at the **actual wire**. Byte feasibility up to a limit is monotone even when a verifier cap jumps at a whole-payment boundary.

For each top format, minimize Σ 2ʰⁱuᵢ − h_top under the height and keygen bounds by taking successively cheapest increments, as in the input search. This simultaneously minimizes the deterministic part of mean and P99. If the best assignment lacks a legal bottom for the digest fields, explicitly force each distinct bottom format and legal height. Lower-layer permutations otherwise have identical cost and security. Offsets do not affect the choice of heights once the formats and top are fixed.

Every legal top offset is considered. A non-top negative shift is dominated by its mode; excess positive shifts can be decreased while the verifier still passes. Thus for a fixed top, search the required total nonnegative lower shift. Minimum summed counter means and minimum summed misses are separate optimistic bounds. The implementation takes cheapest marginal increments only for numerically convex sequences, and otherwise uses exact finite dynamic programming. When the cheapest allocation does not pass every cap, a bounded exhaustive search covers remaining shifts (equal formats are interchangeable). Final admission uses the original discrete tail, direct reuse, and the actual lifetime failure union. Small numerical guards in preliminary lower bounds favor keeping candidates; the final model inequalities have no relaxed tolerance. On a minimum wire the search minimizes actual mean, except that the explicitly requested two published V0 ties are retained.

**Other grids.** [controls.py](controls.py) uses the native stateless-costs encoders and geometries. Equal layers here: d = 3–10, layer height 5–13, H = 32–72, ≤64 bits above the bottom. For the local PORS comparator use checksummed widths 1, 2, 4, 8, one tree of height 10–20, subset size 6–20, and every shape cap. The bound is the study's moment bound for exposed leaves times the independent gate; no reuse credit for the shape filter. Compute uniform-selector admission and the shape pass probability for honest signing. For ranked/dense encoders use ordinary FORS only (a = 4–20, k = 3–32). Ranked chain counts 18–40 and radices 12–96 by 1, 98–128 by 2, 132–192 by 4, then 224 and 256; direct target 128, ground targets 108–128 by 2; use the input's carry and packed counter widths. Direct R is included only once. Homogeneous T/C+FORS combinations are covered by the mixed grid, including its ordinary forest and padded-digit cases.

To exclude a non-winning comparator it suffices to check wire, mean, keygen, the native reuse bound, and maximum verification (both verifier caps under V0, **giving away** PORS forest work in the average there). No such candidate ties or beats any cell even without P99 or the lifetime abort screen. For sensitivity tests, a lower bound on the discrete P99 eliminates additional candidates; 328 optimistic candidate/cell pairs require explicit checking. For these compute the actual law: equal-probability geometric counters for dense ranks; for PORS a geometric message search with the **combined** shape/selector admission probability, averaged over the exact top T suffix. Charge the counter cutoff and the geometric lifetime abort bound. The evaluator also computes actual expected occupied vertices given the admitted shape. No new OTS/forest pairing is introduced.

**Reading the additional evidence.** [diagnostics.py](diagnostics.py) searches for any strictly shorter mixed design for every inclusion-minimal combination of waived cost caps, keeping the security screen. Supersets of successful removals need not be searched. The comparator pass only needs to check alternatives not already explained by a successful subset. [sensitivity.tsv](sensitivity.tsv) gives one witness per minimal removal, not necessarily the least expensive such witness. For T/C+FORS its parameters are [layers,a,k,g]; for PORS they are [d,H,top height,T format,a,k,I,g], where I is the shape cap. [verify_replay.py](verify_replay.py) checks that exactly the indicated original cap fails. A cell's unused headroom is not treated as evidence that a limit is irrelevant. Reuse itself is compared by the two primary floors, never dropped below 128 total bits.

The supplied independent mixed-layer audit re-counts digit coefficients, builds complete sibling subtrees, computes ITSR using a high-precision binomial generating-function expansion, and convolves the trial distributions directly with a bounded remainder to check both sides of the integer 99th percentile. It is separate from the phase-type calculation which admits winners. The timing conversion in [marginals.tsv](marginals.tsv) uses the unrounded draft mean and the selected row's unrounded mean; a blank rate means no extra seconds. [REPORT.md](REPORT.md) lists the assumptions, exclusions and all numerical outcomes.

**Command ledger.** Kept as run in the working directory of the first run. There `out/` is this folder, `inputs/mixed-layers/` is `proposal/mixed-layers/`, `inputs/stateless-costs/` is `proposal/background/stateless-costs/`, `inputs/PROPOSAL-README.md` is `proposal/README.md`, `inputs/material/spec/SHRINCS.md` is the specification at `ab78e53e`, and `PROMPT.md` is the task statement, not in this repository. Every shell command issued in that workspace, in order; one foreground computation at a time. Times below are seconds. Shell-runner timings below clock resolution are shown as supplied. The early source reads marked “tool” use the outer tool's rounded time. † Three exploratory Python launches yielded before exit: the runner only recorded active wall waits on those launches. Their entries give that measured lower bound plus a full wall measurement of the same command replayed synchronously; the final commands and stage timings above are measured end to end. Authoring the files used editor calls rather than shell commands; one patch failed to match a text context and was corrected before a run. None of the exploratory timings or intermediate witnesses feeds the delivered frontier.

| # | Exit | Wall s | Command |
| ---: | ---: | --- | --- |
| 1 | 0 | 0.000004 | `rg --files --hidden -g '!.git' -g '!out'` |
| 2 | 0 | 0.000003 | `cat inputs/mixed-layers/search.py inputs/mixed-layers/model.py inputs/mixed-layers/frontier.py` |
| 3 | 0 | 0.000003 | `cat inputs/stateless-costs/model.py inputs/stateless-costs/forests.py inputs/stateless-costs/search.py` |
| 4 | 0 | 0.000002 | `cat inputs/PROPOSAL-README.md inputs/mixed-layers/REPORT.md inputs/mixed-layers/RUNS.md inputs/stateless-costs/REPORT.md inputs/stateless-costs/RUNS.md` |
| 5 | 0 | ~0.1 (tool) | `cat inputs/mixed-layers/RUNS.md inputs/mixed-layers/results.txt` |
| 6 | 0 | ~0.1 (tool) | `cat inputs/stateless-costs/REPORT.md` |
| 7 | 0 | ~0.1 (tool) | `cat inputs/mixed-layers/audit.py inputs/mixed-layers/reproduce.py` |
| 8 | 0 | 0.000002 | `mkdir -p out` |
| 9 | 0 | 0.614635 | `python3 -B out/check.py` |
| 10 | 0 | 0.238337 | `python3 -B -c "import sys; sys.path.insert(0,'out'); from check import S; print([(k.m,k.b,k.wire,k.unit,k.lo,k.hi) for k in S.alphabet(0)]); print(len(S.forests(0)),len(S.forests(2.237718)))"` |
| 11 | 0 | 0.719711 | `python3 -B -c "import sys,time; sys.path.insert(0,'out'); import solve as s; start=time.monotonic(); rows=s.regression(); print([(s.find('V0',1,t,r['bytes']-1),s.find('V0',1,t,r['bytes'])['bytes']) for t,r in zip(s.FLOORS,rows)],round(time.monotonic()-start,3))"` |
| 12 | 0 | 0.282917 | `python3 -B -c "import sys,time; sys.path.insert(0,'out'); import solve as s; t=time.monotonic(); r=s.shortest('V2',4,0,s.S.winner(s.REC)); print(r,round(time.monotonic()-t,3),flush=True); r=s.find('V2',4,0,r['bytes'],exact=True); print(r,round(time.monotonic()-t,3))"` |
| 13 | 0 | 1.002835 wait; 1.920 replay † | `python3 -B out/solve.py` |
| 14 | 0 | 0.000002 | `cat PROMPT.md` |
| 15 | 0 | 0.000002 | `rg -n -i 'conject\|unknown\|not establish\|not prov\|not proof\|reuse\|security\|failure\|abort' inputs/stateless-costs/REPORT.md inputs/stateless-costs/report.py inputs/stateless-costs/evidence.py` |
| 16 | 0 | 1.002554 wait; 3.933 replay † | `python3 -B out/controls.py` |
| 17 | 0 | 1.002492 wait; 2.725 replay † | `python3 -B out/diagnostics.py` |
| 18 | 0 | 3.244044 | `python3 -B -c "import sys,time; sys.path.insert(0,'out'); from solve import primary; from audit import audit; start=time.monotonic(); rows=primary(); [audit(r) for r in rows.values()]; print('Independently audited',len(rows),'rows in',round(time.monotonic()-start,3),'seconds')"` |
| 19 | 0 | 3.963662 | `python3 -B out/controls.py` |
| 20 | 0 | 3.901428 | `python3 -B out/controls.py` |
| 21 | 0 | 6.251708 | `python3 -B out/reproduce.py` |
| 22 | 0 | 0.000002 | `cat out/REPORT.md` |
| 23 | 0 | 0.000003 | `head -n 3 out/frontier.tsv` |
| 24 | 0 | 0.000002 | `rg -n 'raw=\|4\*draws>\|unrounded-rate\|at the zero and draft' out/controls.py out/render.py` |
| 25 | 0 | 6.350931 | `python3 -B out/reproduce.py` |
| 26 | 0 | 6.489661 | `python3 -B out/verify_replay.py` |
| 27 | 0 | 1.919682 | `python3 -B out/solve.py` |
| 28 | 0 | 3.933442 | `python3 -B out/controls.py` |
| 29 | 0 | 2.725358 | `python3 -B out/diagnostics.py` |
| 30 | 0 | 0.000002 | `python3 -B -c "from pathlib import Path; import hashlib,platform; p=Path('inputs'); files=sorted(x for x in p.rglob('*') if x.is_file()); print('input files',len(files),'bundle',hashlib.sha256(b''.join(x.as_posix().encode()+b' '+hashlib.sha256(x.read_bytes()).hexdigest().encode()+bytes([10]) for x in files)).hexdigest()); print(platform.python_implementation(),platform.python_version(),platform.machine()); print(sorted(x.name for x in Path('out').iterdir()))"` |
| 31 | 0 | 0.000018 | `python3 -B -c "from pathlib import Path; import csv,re; root=Path('out'); doc=(root/'REPORT.md').read_text(); runs=(root/'RUNS.md').read_text(); assert all(p.startswith(('# ','**CHECKED','**DERIVED','**ESTIMATED','**CITED','\|')) for p in doc.strip().split(chr(10)*2)); assert all((root/path).is_file() for path in re.findall(r'\]\(([^)]+)\)',doc+runs)); assert len(list(csv.DictReader((root/'frontier.tsv').open(),delimiter=chr(9))))==36; print('OK: 36 rows, labeled report blocks, all report and run-log links resolve')"` |
| 32 | 0 | 0.414527 | `python3 -B -c "import sys; sys.path.insert(0,'out'); from check import S,D; e=S.Search('avg'); r=e.run(); assert e.caps['max']==D['max'] and r['bytes']==4971; print('Old average-only frontier:',r['bytes'],'bytes, maximum cap',e.caps['max'])"` |
