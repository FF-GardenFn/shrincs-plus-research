# Offline run record

From the workspace root, using Python 3 with only the standard library:

```sh
python3 -B proposal/background/post-tripwire-spend/model/verify.py
```

This is the read-only reproduction command. It reruns all three regression gates first, copies vnprc under a temporary directory inside `proposal/background/post-tripwire-spend/model/`, and regenerates the report, four TSVs and parameter snapshot in another temporary directory there. It compares the complete byte strings, verifies the run-book rendering from the archived observations and checks `SHA256SUMS`. On any failure it exits nonzero. It checks the same upstream Python serializer independently on real round-tripped byte strings. It never imports the side-effecting upstream analysis from `proposal/spec/`. All workers are sequential. The recorded run had no matplotlib; only the upstream plotting call was skipped. On an installation with matplotlib, that call runs in the copy and its disposable plots are not part of this package.

To reconstruct the canonical files in place with the same input archive and supplied sources, in order:

```sh
python3 -B proposal/background/post-tripwire-spend/model/model.py
python3 -B proposal/background/post-tripwire-spend/model/runbook.py render
python3 -B proposal/background/post-tripwire-spend/model/verify.py
```

`render` rebuilds RUNS.md and the hash manifest from the original timing observations. Measured wall-clock times themselves cannot be regenerated; deliberately re-recording them (`python3 -B proposal/background/post-tripwire-spend/model/runbook.py record`) creates a **new** audit. Scientific products contain no timestamps, host paths, random values or temporary directory names. SHA-256 paths are relative to the workspace root. For an alternate model, keep results separate; e.g. `python3 -B proposal/background/post-tripwire-spend/model/model.py --dest proposal/background/post-tripwire-spend/model/alternative --set k=7 --set lower=1/3 --set civ_leaves=1 --set nonce=16 --set aggregators=10`. Overrides use the field names in parameters.json; programmatic helpers also accept a concrete CIV input index/depth. Alternate runs generate the TSVs and parameter snapshot; the narrative is specific to the canonical settings.

The unmodified, licensed upstream Python code runs from a fresh copy with bytecode disabled. The driver removes its eight archived numeric products after unit tests, runs `analyze.main()`, then checks every regenerated product against the archive. The Rust product was not regenerated. With matplotlib absent it imports `analyze` in the copy and replaces only `make_figures` with a no-op before calling the unmodified main. The commands below show the exact invocation. COPY and scratch/cache directories are under `proposal/background/post-tripwire-spend/model/`; the children inherit TMPDIR, MPLCONFIGDIR and XDG_CACHE_HOME there, PYTHONDONTWRITEBYTECODE=1, PYTHONHASHSEED=0 and SOURCE_DATE_EPOCH=0.

## Recorded build and independent clean reproductions


Interpreter: 3.15.2. Platform: darwin. All times below are observed wall seconds, not CPU or simulated block days.

```text
$ python3 -B out/model.py
exit=0 wall=3.218s
$ (cd COPY && python3 -B -m unittest discover -s tests -v)
exit=0 wall=0.161s
test_committed_root_roundtrip_all_kinds (test_analysis.AnalysisTests.test_committed_root_roundtrip_all_kinds) ... ok
test_high_radix_standard_size (test_analysis.AnalysisTests.test_high_radix_standard_size) ... ok
test_real_input_shapes (test_analysis.AnalysisTests.test_real_input_shapes) ... ok
test_post_length_charts_and_links (test_deliverables.DeliverableTests.test_post_length_charts_and_links) ... ok
test_commitment_binds_outputs (test_model.SerializationTests.test_commitment_binds_outputs) ... ok
test_compact_size (test_model.SerializationTests.test_compact_size) ... ok
test_ctv_official_vectors (test_model.SerializationTests.test_ctv_official_vectors) ... ok
test_input_shapes (test_model.SerializationTests.test_input_shapes) ... ok
test_output_sizes (test_model.SerializationTests.test_output_sizes) ... ok
test_p2mr_shapes (test_model.SerializationTests.test_p2mr_shapes) ... ok
test_real_tx_parse_and_size (test_model.SerializationTests.test_real_tx_parse_and_size) ... ok
test_templatehash_basics (test_model.SerializationTests.test_templatehash_basics) ... ok
test_tree_counts (test_model.SerializationTests.test_tree_counts) ... ok

----------------------------------------------------------------------
Ran 13 tests in 0.044s

OK
$ (cd COPY && python3 -B -c 'import sys; sys.path.insert(0,'"'"'src'"'"'); import analyze; analyze.make_figures=lambda *args: None; analyze.main()')
exit=0 wall=2.869s
PASS: 8 upstream numeric products byte-identical; direct/root 149.277473/101.039164 days; matplotlib missing, figures skipped.
PASS: witness 5867 B; 6417/616 WU = 10.4172x; 623 payments/block; marginal [5385, 6031] WU, [1347, 1508] sat at 1 sat/vB (approximately 1300–1500).
Wrote tables to proposal/background/post-tripwire-spend/model
```

```text
$ python3 -B out/verify.py --numeric-only
exit=0 wall=3.122s
$ (cd COPY && python3 -B -m unittest discover -s tests -v)
exit=0 wall=0.125s
test_committed_root_roundtrip_all_kinds (test_analysis.AnalysisTests.test_committed_root_roundtrip_all_kinds) ... ok
test_high_radix_standard_size (test_analysis.AnalysisTests.test_high_radix_standard_size) ... ok
test_real_input_shapes (test_analysis.AnalysisTests.test_real_input_shapes) ... ok
test_post_length_charts_and_links (test_deliverables.DeliverableTests.test_post_length_charts_and_links) ... ok
test_commitment_binds_outputs (test_model.SerializationTests.test_commitment_binds_outputs) ... ok
test_compact_size (test_model.SerializationTests.test_compact_size) ... ok
test_ctv_official_vectors (test_model.SerializationTests.test_ctv_official_vectors) ... ok
test_input_shapes (test_model.SerializationTests.test_input_shapes) ... ok
test_output_sizes (test_model.SerializationTests.test_output_sizes) ... ok
test_p2mr_shapes (test_model.SerializationTests.test_p2mr_shapes) ... ok
test_real_tx_parse_and_size (test_model.SerializationTests.test_real_tx_parse_and_size) ... ok
test_templatehash_basics (test_model.SerializationTests.test_templatehash_basics) ... ok
test_tree_counts (test_model.SerializationTests.test_tree_counts) ... ok

----------------------------------------------------------------------
Ran 13 tests in 0.040s

OK
$ (cd COPY && python3 -B -c 'import sys; sys.path.insert(0,'"'"'src'"'"'); import analyze; analyze.make_figures=lambda *args: None; analyze.main()')
exit=0 wall=2.853s
PASS: 8 upstream numeric products byte-identical; direct/root 149.277473/101.039164 days; matplotlib missing, figures skipped.
PASS: witness 5867 B; 6417/616 WU = 10.4172x; 623 payments/block; marginal [5385, 6031] WU, [1347, 1508] sat at 1 sat/vB (approximately 1300–1500).
PASS: 12 independent transaction round trips; 672 holder rows and 336 network rows; all 6 analytical outputs byte-identical.
```

```text
$ python3 -B out/verify.py
exit=0 wall=3.154s
$ (cd COPY && python3 -B -m unittest discover -s tests -v)
exit=0 wall=0.125s
test_committed_root_roundtrip_all_kinds (test_analysis.AnalysisTests.test_committed_root_roundtrip_all_kinds) ... ok
test_high_radix_standard_size (test_analysis.AnalysisTests.test_high_radix_standard_size) ... ok
test_real_input_shapes (test_analysis.AnalysisTests.test_real_input_shapes) ... ok
test_post_length_charts_and_links (test_deliverables.DeliverableTests.test_post_length_charts_and_links) ... ok
test_commitment_binds_outputs (test_model.SerializationTests.test_commitment_binds_outputs) ... ok
test_compact_size (test_model.SerializationTests.test_compact_size) ... ok
test_ctv_official_vectors (test_model.SerializationTests.test_ctv_official_vectors) ... ok
test_input_shapes (test_model.SerializationTests.test_input_shapes) ... ok
test_output_sizes (test_model.SerializationTests.test_output_sizes) ... ok
test_p2mr_shapes (test_model.SerializationTests.test_p2mr_shapes) ... ok
test_real_tx_parse_and_size (test_model.SerializationTests.test_real_tx_parse_and_size) ... ok
test_templatehash_basics (test_model.SerializationTests.test_templatehash_basics) ... ok
test_tree_counts (test_model.SerializationTests.test_tree_counts) ... ok

----------------------------------------------------------------------
Ran 13 tests in 0.041s

OK
$ (cd COPY && python3 -B -c 'import sys; sys.path.insert(0,'"'"'src'"'"'); import analyze; analyze.make_figures=lambda *args: None; analyze.main()')
exit=0 wall=2.855s
PASS: 8 upstream numeric products byte-identical; direct/root 149.277473/101.039164 days; matplotlib missing, figures skipped.
PASS: witness 5867 B; 6417/616 WU = 10.4172x; 623 payments/block; marginal [5385, 6031] WU, [1347, 1508] sat at 1 sat/vB (approximately 1300–1500).
PASS: 12 independent transaction round trips; 672 holder rows and 336 network rows; all 6 analytical outputs byte-identical.
PASS: RUNS.md byte-identical from the archived observations; all input, code, audit and product SHA-256 digests match.
```

Recording driver: `python3 -B proposal/background/post-tripwire-spend/model/runbook.py record`; successful exit 0; 9.513 s through its final verification, before sealing this timing record. It recorded the complete build, a clean regeneration, and a verification including the audit; then it rechecked the sealed log and manifest in process.

## Work leading up to the recorded build

Sequential workspace commands, including source inspection and exploratory checks. Heredoc source bodies are identified by their target or purpose and are not repeated here. Compound shell invocations share one measured elapsed time and shell exit code. The initial gates were run before any extended modeling. Transient shell inspections made no artifacts in inputs/.

1. Exit 0; 0.300 s. Tool-call wall time, displayed to 0.1 s.

```text
pwd; rg --files --hidden -g '!.git' -g '!__pycache__' -g '!*.pyc'
```

2. Exit 0; 0.100 s. Tool-call wall time, displayed to 0.1 s.

```text
cat inputs/vnprc/run.sh inputs/vnprc/tests/test_deliverables.py inputs/vnprc/tests/test_analysis.py; cat inputs/vnprc/data/processed/summary.json; rg -n 'matplotlib|figures|def main|argparse|--' inputs/vnprc/src/analyze.py; rg -n 'post 3\b|5867|5,867|623|~12%|1,300|1,500' inputs/sources/forum/{t3446,t3338}.txt
```

3. Exit 0; 0.100 s. Tool-call wall time, displayed to 0.1 s.

```text
cat inputs/sources/forum/t3446.txt; cat inputs/vnprc/src/analyze.py | sed -n '1,165p;383,440p'; cat inputs/sources/our-proposal-README.md; cat inputs/sources/SHRINCS-head-b9464f9.md
```

4. Exit 0; 0.200 s. Tool-call wall time, displayed to 0.1 s.

```text
cat inputs/vnprc/sources/bip-0360.mediawiki | sed -n '30,164p'; sed -n '73,119p' inputs/sources/our-proposal-README.md; cat inputs/vnprc/data/raw/quantum-by-type.csv; rg -n -i 'control block|witness stack|transaction size|block weight' inputs/vnprc/sources/bip-0{141,341}.mediawiki | head -25; python3 -B -c 'import importlib.util,sys;print(sys.version, importlib.util.find_spec("matplotlib"))'
```

5. Exit 0; 0.100 s. Tool-call wall time, displayed to 0.1 s.

```text
rg -n -i 'depth-1|5,867|5777|5,777|sighash|witness|pqweight|script' inputs/sources/forum/t2749.txt | head -85; rg -n -i 'opcode|sighash|48-byte|schnorr leaf|OP_.*SIG|PUSH|scheme|algor' inputs/sources/forum/t3338.txt | head -35; rg -n 'sig|Script|key' inputs/vnprc/sources/delving-3446.json | cut -c1-700 | head -6; ls -la
```

6. Exit 0; 0.200 s. Tool-call wall time, displayed to 0.1 s.

```text
python3 -B - <<'PY' [display archived posts 3446 and 2749/46]
sed -n '36,52p' inputs/sources/forum/t2749.txt; cat inputs/sources/forum/t2177.txt | head -80
```

7. Exit 0; 0.100 s. Tool-call wall time, displayed to 0.1 s.

```text
rg -n -i 'sighash|51.byte|50.byte|49.byte|tag|push|leaf script|scriptSig|script bytes' inputs/sources/forum/{t3446,t2749}.txt inputs/sources/our-proposal-README.md; cat inputs/sources/OP_CIV-bitcoindev-2025-11-01.txt | head -140; rg -n 'tapscript|leaf version|520|pubkey type' inputs/sources/forum/t3338.txt | head -20; ls -a out
```

8. Exit 0; 4.011 s. First regression run; no extended model had been run.

```text
cat > out/wire.py <<'PY' [wire helpers]
cat > out/regress.py <<'PY' [first gate driver]
python3 -B out/regress.py
  (cd COPY && python3 -B -m unittest discover -s tests -v) [exit 0; 0.263s]
  (cd COPY && python3 -B -c "import sys; sys.path.insert(0,'src'); import analyze; analyze.make_figures=lambda *args: None; analyze.main()") [exit 0; 3.352s]
```

9. Exit 0; 0.089 s. 

```text
wc -lc inputs/sources/forum/{t2158,t2177,t2419,t2467,t3306,t3338,t3489}.txt inputs/sources/OP_CIV-bitcoindev-2025-11-01.txt; cat inputs/sources/forum/t2419.txt
```

10. Exit 0; 0.095 s. 

```text
cat inputs/sources/forum/t2467.txt inputs/sources/forum/t3306.txt
```

11. Exit 0; 0.120 s. 

```text
cat inputs/sources/forum/t2158.txt; sed -n '36,71p' inputs/sources/OP_CIV-bitcoindev-2025-11-01.txt; cat inputs/sources/forum/t3489.txt; cat inputs/vnprc/docs/assumptions.md
```

12. Exit 0; 0.149 s. 

```text
rg -n 'SHRINCS_SF_SIGNATURE_SIZE|FXMSS_(HEIGHT|INDEX_BITS)|WOTS_C_CHAINS_SIZE|548|5,777|5,?131|bounded|WOTS.C.*[Ss]ize' inputs/sources/SHRINCS-head-b9464f9.md | head -68; cat inputs/sources/forum/t2177.txt | tail -41; rg -n 'depth|520|128' inputs/vnprc/sources/bip-0360.mediawiki | tail -23; sed -n '24,38p' inputs/sources/OP_CIV-bitcoindev-2025-11-01.txt
```

13. Exit 0; 0.125 s. 

```text
sed -n '185,248p;258,282p' inputs/vnprc/sources/bip-0360.mediawiki; rg -n 'assert|sig|earliest|commit' inputs/vnprc/docs/prior-art.md | head -35; sed -n '78,125p' inputs/sources/SHRINCS-head-b9464f9.md; ls -lh out
```

14. Exit 0; 0.124 s. 

```text
cat inputs/vnprc/data/processed/input_shapes.csv; sed -n '90,115p' inputs/sources/forum/t2177.txt; head -30 inputs/vnprc/docs/results.md; sed -n '6,41p' inputs/sources/forum/t3338.txt
```

15. Exit 0; 0.119 s. 

```text
cat > out/model.py <<'PY' [scenario and serialization accounting]
```

16. Exit 0; 0.101 s. 

```text
cat > out/phase.py <<'PY' [commit/reveal accounting]
```

17. Exit 0; 0.201 s. 

```text
python3 -B - <<'PY' [print grids, selected sweep, phase, reveal rows]
```

18. Exit 0; 0.173 s. 

```text
python3 -B - <<'PY' [singleton recovery case, BIP depth-zero support]
cat > out/report.py <<'PY' [regressions, witness costs and assumptions]
```

19. Exit 0; 3.307 s. 

```text
cat >> out/report.py <<'PY' [holder, network, phase-one and reveal tables]
python3 -B out/model.py
  (cd COPY && python3 -B -m unittest discover -s tests -v) [exit 0; 0.139s]
  (cd COPY && python3 -B -c "import sys; sys.path.insert(0,'src'); import analyze; analyze.make_figures=lambda *args: None; analyze.main()") [exit 0; 2.851s]
```

20. Exit 0; 0.154 s. 

```text
rg -n '^##|^\|.*[0-9,]{5,}' out/REPORT.md | tail -47; wc -l out/*; cat inputs/vnprc/src/covenant_migration.py | sed -n '20,210p'
```

21. Exit 0; 3.285 s. 

```text
python3 -B - <<'PY' [expose variable proof/legacy sizes, maturity columns, report refinements]
cat > out/verify.py <<'PY' [independent round trips and regeneration]
python3 -B out/model.py
  (cd COPY && python3 -B -m unittest discover -s tests -v) [exit 0; 0.135s]
  (cd COPY && python3 -B -c "import sys; sys.path.insert(0,'src'); import analyze; analyze.make_figures=lambda *args: None; analyze.main()") [exit 0; 2.848s]
```

22. Exit 0; 3.380 s. 

```text
python3 -B out/verify.py --numeric-only
  (cd COPY && python3 -B -m unittest discover -s tests -v) [exit 0; 0.134s]
  (cd COPY && python3 -B -c "import sys; sys.path.insert(0,'src'); import analyze; analyze.make_figures=lambda *args: None; analyze.main()") [exit 0; 3.013s]
```

23. Exit 1; 0.188 s. Post-regression exploratory assertion failed on the hand-expected short CIV witness size.

```text
python3 -B - <<'PY' [exercise alternative parameter set in disposable directory, including a hand-calculated short CIV witness expectation]
```

24. Exit 0; 0.151 s. 

```text
python3 -B - <<'PY' [print short script, witness and alternate phase values; 36 B script, 73 B witness]
```

25. Exit 0; 0.135 s. 

```text
python3 -B - <<'PY' [check the minimal script with the independent serializer]
sed -n '1,110p;343,374p' out/REPORT.md
```

26. Exit 0; 0.168 s. 

```text
python3 -B - <<'PY' [expose the CIV position helper, compare Schnorr marginal example, improve citations]
cat > out/runbook.py <<'PY' [audit recorder/renderer]
```

27. Exit 0; 0.166 s. 

```text
python3 -B - <<'PY' [format the two requested final tables from the TSVs]
```

28. Exit 0; 0.160 s. 

```text
python3 -B - <<'PY' [add the same net wire saving divided by original signature bytes, alongside signature payload saving]
```

29. Exit 0; 9.685 s. First sealed build, before adding a separate delegation-plus-age column. All children and mandatory gates passed.

```text
python3 -B out/runbook.py record
  python3 -B out/model.py [exit 0; 3.204s; COPY unittest 0.134s and analyze 2.897s, both exit 0]
  python3 -B out/verify.py --numeric-only [exit 0; 3.137s; COPY unittest 0.133s and analyze 2.857s, both exit 0]
  python3 -B out/verify.py [exit 0; 3.145s; COPY unittest 0.125s and analyze 2.857s, both exit 0]
```

30. Exit 0; 0.163 s. 

```text
python3 -B - <<'PY' [add separately framed delegation-plus-age cost over existing dual authorization]
```

31. Exit 0; 0.142 s. 

```text
python3 -B - <<'PY' [extract timing records from the first sealed build]
```

The one nonzero exploratory assertion in this log was a manual expectation for an alternate *post-gate* CIV encoding. The actual short leaf serializes to 36 bytes; the count, empty position, script and depth-one control serialize to 1+1+(1+36)+(1+33)=73 bytes. No model or source number was changed to match it. The enduring check in verify.py constructs that witness with the independent serializer. All mandatory regression gates passed on every run.

## Canonical output hashes

These are the byte strings from the recorded build; SHA256SUMS additionally covers the complete supplied input archive, scripts and audit data.

```text
3ee4a55ae6e71a2fa5f0bbe4ba5a652430707b1d8bdb0d28ea37a243247a879b  proposal/background/post-tripwire-spend/model/REPORT.md
32683b8b6521bae147922c7216f35ba9d3eb12e25420c3bb467bc0e24873b176  proposal/background/post-tripwire-spend/model/network.tsv
6c6d173bc0eb5e5c28d2325ec15d587661fcb68c75ea1ca0260860f2b862618b  proposal/background/post-tripwire-spend/model/parameters.json
0ee256108ede6f871c5fa1862f62770ba6b44e2f13724e6400ed7ee302a1f1a4  proposal/background/post-tripwire-spend/model/phase1.tsv
4d4717a4dbe6f4e952de4936f8008bd44a170bc425b8972e48bd95ce8e5be222  proposal/background/post-tripwire-spend/model/results.tsv
0f20440e28bc831a3be8dc1de950acd0e87f861d5deb012df823af3ef1c64d1a  proposal/background/post-tripwire-spend/model/reveals.tsv
```
