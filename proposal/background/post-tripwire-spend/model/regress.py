"""Run upstream unchanged in a disposable offline copy, then independent gates."""
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

from model import HERE, ROOT, VN
from wire import INPUT, ceildiv, control, push, signed, stack, weight


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def gates():
    # Check the pinned bytes before executing the upstream tests or importing its serializer.
    subprocess.run([sys.executable, '-B', 'proposal/fetch_sources.py', '--only', 'vnprc', '--check'],
                   cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(dir=HERE, prefix='.gate-') as td:
        tmp = Path(td)
        src = tmp / 'vnprc'
        shutil.copytree(VN, src)
        # Numeric products must be created anew. The deliverable tests read archived files.
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', TMPDIR=str(tmp),
                   MPLCONFIGDIR=str(tmp/'mpl'), XDG_CACHE_HOME=str(tmp/'cache'),
                   PYTHONHASHSEED='0', SOURCE_DATE_EPOCH='0')
        def run(args):
            start = time.monotonic()
            r = subprocess.run([sys.executable, '-B', *args], cwd=src, env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(f'$ (cd COPY && python3 -B {shlex.join(args)})\nexit={r.returncode} wall={time.monotonic()-start:.3f}s')
            if r.returncode:
                print(r.stdout)
            require(r.returncode == 0, "regression command failed")
            return r.stdout
        tests = run(['-m', 'unittest', 'discover', '-s', 'tests', '-v'])
        print(tests, end='')
        require('\nRan 13 tests in ' in tests, 'expected 13 upstream tests')
        products = [p.name for p in (src/'data/processed').iterdir() if p.name != 'rust_verification.json']
        for name in products:
            (src/'data/processed'/name).unlink()
        # Reproduce only numeric products, including on hosts with a plotting library installed.
        run(['-c', "import sys; sys.path.insert(0,'src'); import analyze; analyze.make_figures=lambda *args: None; analyze.main()"])
        for name in products:
            require((src/'data/processed'/name).read_bytes() == (VN/'data/processed'/name).read_bytes(),
                    'upstream product differs: ' + name)
        summary = json.loads((src/'data/processed/summary.json').read_text())
        r = summary['key_results']['all_m1']
        require(len(products) == 8, 'expected eight numeric products')
        require((round(r['direct_full_days'],4), round(r['covenant_root_full_days'],4)) == (149.2775,101.0392),
                'phase-one full days')
    w = signed(5777)
    p, tr = weight([w], 2), weight([stack(bytes(64))], 2)
    require((len(w), p, tr, round(p/tr, 2), 4_000_000//p) == (5867,6417,616,10.42,623), 'payment weights')
    require((len(signed(548)),4_000_000//weight([signed(548)],2)) == (638,3367), 'first stateful payment')
    marginal = [4*len(INPUT) + len(signed(n)) for n in (5131,5777)]
    ecc = 4*len(INPUT) + len(stack(bytes(64), push(bytes(32))+b'\xac', control(1)))
    require(ecc/4 == 74.75, 'illustrative depth-one Schnorr marginal input')
    fees = [ceildiv(n, 4) for n in marginal]
    require([round(f,-2) for f in fees] == [1300,1500], 'post 177 rounded marginal fees')
    print(f'PASS: {len(products)} upstream numeric products byte-identical; direct/root '
          f'{r["direct_full_days"]:.6f}/{r["covenant_root_full_days"]:.6f} days; '
          'upstream plots skipped.')
    print(f'PASS: witness {len(w)} B; {p}/{tr} WU = {p/tr:.4f}x; {4_000_000//p} payments/block; '
          f'marginal {marginal} WU, {fees} sat at 1 sat/vB (approximately 1300–1500).')


if __name__ == '__main__':
    gates()
