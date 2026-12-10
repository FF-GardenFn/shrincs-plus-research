"""Record serial research commands once; separately render the reproducible audit."""
import argparse
import hashlib
import json
import platform
import shlex
import subprocess
import sys
import time

from model import HERE, ROOT

MODEL = HERE.relative_to(ROOT).as_posix()
PRODUCTS=('REPORT.md','results.tsv','network.tsv','phase1.tsv','reveals.tsv','parameters.json')
AUDIT=('RUNS.md','run-record.json','worklog.json')
SCRIPTS=('model.py','wire.py','regress.py','phase.py','report.py','verify.py','runbook.py')


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def manifest():
    # gates() checks each outside file against the lock before any upstream code runs.
    files = [ROOT/'sources.lock.json', ROOT/'proposal/fetch_sources.py']
    files.extend(HERE/n for n in (*PRODUCTS,*AUDIT,*SCRIPTS))
    return ''.join(f'{sha(p)}  {p.relative_to(ROOT).as_posix()}\n' for p in sorted(files))


def render(record):
    log=json.loads((HERE/'worklog.json').read_text())
    part=[f"""# Offline run record

From the workspace root, using Python 3 with only the standard library:

```sh
python3 -B {MODEL}/verify.py
```

This is the read-only reproduction command. It reruns all three regression gates first, copies vnprc under a temporary directory inside `{MODEL}/`, and regenerates the report, four TSVs and parameter snapshot in another temporary directory there. It compares the complete byte strings, verifies the run-book rendering from the archived observations and checks `SHA256SUMS`. On any failure it exits nonzero. It checks the same upstream Python serializer independently on real round-tripped byte strings. It never imports the side-effecting upstream analysis from `proposal/spec/`. All workers are sequential. The recorded run had no matplotlib; only the upstream plotting call was skipped. On an installation with matplotlib, that call runs in the copy and its disposable plots are not part of this package.

To reconstruct the canonical files in place with the same input archive and supplied sources, in order:

```sh
python3 -B {MODEL}/model.py
python3 -B {MODEL}/runbook.py render
python3 -B {MODEL}/verify.py
```

`render` rebuilds RUNS.md and the hash manifest from the original timing observations. Measured wall-clock times themselves cannot be regenerated; deliberately re-recording them (`python3 -B {MODEL}/runbook.py record`) creates a **new** audit. Scientific products contain no timestamps, host paths, random values or temporary directory names. SHA-256 paths are relative to the workspace root. For an alternate model, keep results separate; e.g. `python3 -B {MODEL}/model.py --dest {MODEL}/alternative --set k=7 --set lower=1/3 --set civ_leaves=1 --set nonce=16 --set aggregators=10`. Overrides use the field names in parameters.json; programmatic helpers also accept a concrete CIV input index/depth. Alternate runs generate the TSVs and parameter snapshot; the narrative is specific to the canonical settings.

The unmodified, licensed upstream Python code runs from a fresh copy with bytecode disabled. The driver removes its eight archived numeric products after unit tests, runs `analyze.main()`, then checks every regenerated product against the archive. The Rust product was not regenerated. With matplotlib absent it imports `analyze` in the copy and replaces only `make_figures` with a no-op before calling the unmodified main. The commands below show the exact invocation. COPY and scratch/cache directories are under `{MODEL}/`; the children inherit TMPDIR, MPLCONFIGDIR and XDG_CACHE_HOME there, PYTHONDONTWRITEBYTECODE=1, PYTHONHASHSEED=0 and SOURCE_DATE_EPOCH=0.

## Recorded build and independent clean reproductions
"""]
    part.append(f"Interpreter: {record['python']}. Platform: {record['platform']}. All times below are observed wall seconds, not CPU or simulated block days.")
    for r in record['commands']:
        part.append(f"```text\n$ {r['cmd']}\nexit={r['exit']} wall={r['seconds']:.3f}s\n{r['stdout'].rstrip()}\n```")
    part.append(f"Recording driver: `python3 -B {MODEL}/runbook.py record`; successful exit 0; {record['driver_seconds']:.3f} s through its final verification, before sealing this timing record. It recorded the complete build, a clean regeneration, and a verification including the audit; then it rechecked the sealed log and manifest in process.")
    part.append('## Work leading up to the recorded build')
    part.append("Sequential workspace commands, including source inspection and exploratory checks. Heredoc source bodies are identified by their target or purpose and are not repeated here. Compound shell invocations share one measured elapsed time and shell exit code. The initial gates were run before any extended modeling. Transient shell inspections made no artifacts in inputs/.")
    for j,r in enumerate(log,1):
        part.append(f"{j}. Exit {r['exit']}; {r['sec']:.3f} s. {r.get('note','')}\n\n```text\n{r['cmd']}\n```")
    part.append("""The one nonzero exploratory assertion in this log was a manual expectation for an alternate *post-gate* CIV encoding. The actual short leaf serializes to 36 bytes; the count, empty position, script and depth-one control serialize to 1+1+(1+36)+(1+33)=73 bytes. No model or source number was changed to match it. The enduring check in verify.py constructs that witness with the independent serializer. All mandatory regression gates passed on every run.

## Canonical output hashes

These are the byte strings from the recorded build; SHA256SUMS additionally covers the complete supplied input archive, scripts and audit data.""")
    part.append('```text\n'+''.join(f'{h}  {MODEL}/{name}\n' for name,h in sorted(record['product_hashes'].items()))+'```')
    return '\n\n'.join(part)+'\n'


def seal(r):
    (HERE/'run-record.json').write_text(json.dumps(r,indent=2,sort_keys=True)+'\n')
    (HERE/'RUNS.md').write_text(render(r))
    (HERE/'SHA256SUMS').write_text(manifest())


def run(args, record):
    args = [f'{MODEL}/{args[0]}', *args[1:]]
    start=time.monotonic()
    proc=subprocess.run([sys.executable,'-B',*args],cwd=ROOT,text=True,
                        stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    elapsed=time.monotonic()-start
    cmd=shlex.join(['python3','-B',*args])
    print(f'{cmd} -> exit {proc.returncode}, {elapsed:.3f} s')
    if proc.returncode:
        print(proc.stdout)
        raise SystemExit(proc.returncode)
    record['commands'].append(dict(cmd=cmd,exit=proc.returncode,seconds=round(elapsed,6),stdout=proc.stdout))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode',choices=('record','render'))
    mode=ap.parse_args().mode
    if mode=='record':
        start=time.monotonic()
        r=dict(python=platform.python_version(),platform=sys.platform,commands=[],driver_seconds=0)
        run(['model.py'],r)
        run(['verify.py','--numeric-only'],r)
        r['product_hashes']={n:sha(HERE/n) for n in PRODUCTS}
        r['driver_seconds']=round(time.monotonic()-start,6)
        seal(r)
        run(['verify.py'],r)
        r['driver_seconds']=round(time.monotonic()-start,6)
        seal(r)
        if (HERE/'RUNS.md').read_bytes()!=render(r).encode() or (HERE/'SHA256SUMS').read_bytes()!=manifest().encode():
            raise RuntimeError('final audit differed')
        print('Sealed the observed log and checked the final bytes and hashes.')
    else:
        r=json.loads((HERE/'run-record.json').read_bytes())
        (HERE/'RUNS.md').write_text(render(r))
        (HERE/'SHA256SUMS').write_text(manifest())


if __name__=='__main__':
    main()
