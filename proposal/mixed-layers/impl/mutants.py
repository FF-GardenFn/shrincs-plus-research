"""Mutation check: does the suite notice when one check is deleted?

Run from the repository root:  python3 -B proposal/mixed-layers/impl/mutants.py

Copies mixed.py, test_mixed.py, experiment.py and vectors/ into a temporary
directory created inside this folder (removed afterwards), laid out as proposal/ is:
the copies under mixed-layers/impl/, with links to the read-only
mixed-layers/model.py and shared-certificate/ beside them. It runs the whole
suite there once unchanged (it must pass)
and once per mutant, one child process at a time. Each mutant changes exactly
one line of the copy's mixed.py so that the check it names is gone while every
valid signature still verifies. Exit status 0 only if the unchanged copy passes
and every mutant makes the suite fail.

Not listed: deleting `assert cursor == len(sig)` in verify. While the length
check stands that line can never fire, so no input tells the mutant apart (an
equivalent mutant); with the length check deleted, it is what raises.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from time import perf_counter

HERE = Path(__file__).resolve().parent
PROPOSAL = HERE.parents[1]
COPIED = ('mixed.py', 'test_mixed.py', 'experiment.py')

# (name, where, what the change removes, exact old line, new line)
MUTANTS = [
    ('public-key length', 'verify', 'len(pub) != 48 rejection',
     '    if (len(pub) != 3*N or len(ctx) > 255 or len(sig) != p.signature_bytes\n',
     '    if (len(ctx) > 255 or len(sig) != p.signature_bytes\n'),
    ('context length', 'verify', 'len(ctx) > 255 rejection',
     '    if (len(pub) != 3*N or len(ctx) > 255 or len(sig) != p.signature_bytes\n',
     '    if (len(pub) != 3*N or len(sig) != p.signature_bytes\n'),
    ('signature length', 'verify', 'len(sig) != 5,131 rejection',
     '    if (len(pub) != 3*N or len(ctx) > 255 or len(sig) != p.signature_bytes\n',
     '    if (len(pub) != 3*N or len(ctx) > 255\n'),
    ('tag', 'verify', 'first byte must be ff',
     '            or sig[:1] != TAG):\n',
     '            ):\n'),
    ('filter', 'verify', 'the 11 filter bits must be zero',
     '    if not _gate(p, dig):\n',
     '    if False:\n'),
    ('sum', 'verify', 'counter digits must sum to the target',
     '            word = _fixed_word(meter, layer, _grind_address(i, tree, leaf), node, read(2))\n',
     '            word = _grind_digits(meter, layer, _grind_address(i, tree, leaf), node, read(2))\n'),
    ('root', 'verify', 'recomputed root must equal sl_root',
     '    return compare_digest(node, pub[N:2*N]), meter.work\n',
     '    return True, meter.work\n'),
    ('suite derivation', 'keygen', 'MIXED seeds expanded under the suite label',
     '    if params.seed_label is None:\n',
     '    if True:\n'),
    ('sum, shared helper', 'signer and verifier', 'sum test inside _fixed_word',
     '    return word if sum(word) == layer.target else None\n',
     '    return word\n'),
    ('filter, shared helper', 'signer and verifier', 'filter test inside _gate',
     '    return tail >> (8 * width - p.filter_bits) == 0\n',
     '    return True\n'),
]

HEADER = re.compile(r'^(FAIL|ERROR): (\w+) \(')
EXCEPTION = re.compile(r'^([A-Za-z_][\w.]*(?:Error|Exception|Exhausted))\b')


def mutate(source, old, new):
    if source.count(old) != 1:
        raise SystemExit(f'mutation target not found exactly once: {old!r}')
    text = source.replace(old, new)
    before, after = source.splitlines(), text.splitlines()
    changed = [i for i, (a, b) in enumerate(zip(before, after)) if a != b]
    if len(before) != len(after) or len(changed) != 1:
        raise SystemExit(f'not a one-line mutation: {old!r}')
    compile(text, 'mixed.py', 'exec')
    return text, changed[0] + 1


def run_suite(root):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    start = perf_counter()
    done = subprocess.run([sys.executable, '-B', 'mixed-layers/impl/test_mixed.py'], cwd=root, env=env,
                          capture_output=True, text=True)
    wall = perf_counter() - start
    failures = {}
    for block in re.split(r'^={70}$', done.stderr, flags=re.M):
        lines = block.strip('\n').splitlines()
        if not lines:
            continue
        head = HEADER.match(lines[0])
        if not head:
            continue
        kinds = [m.group(1) for m in map(EXCEPTION.match, lines) if m]
        kind = head.group(1) if head.group(1) == 'FAIL' else f'ERROR {kinds[-1] if kinds else "?"}'
        failures.setdefault(head.group(2), set()).add(kind)
    summary = [line for line in done.stderr.splitlines() if line.startswith(('OK', 'FAILED', 'Ran '))]
    return done.returncode, failures, ' '.join(summary), wall


def main():
    original = (HERE / 'mixed.py').read_text()
    rows, bad = [], []
    with tempfile.TemporaryDirectory(prefix='.mutants-', dir=HERE) as tmp:
        root = Path(tmp)
        impl = root / 'mixed-layers' / 'impl'
        impl.mkdir(parents=True)
        for name in COPIED:
            shutil.copy2(HERE / name, impl / name)
        shutil.copytree(HERE / 'vectors', impl / 'vectors')
        (root / 'mixed-layers' / 'model.py').symlink_to(PROPOSAL / 'mixed-layers' / 'model.py')
        (root / 'shared-certificate').symlink_to(PROPOSAL / 'shared-certificate',
                                                 target_is_directory=True)
        target = impl / 'mixed.py'

        code, failures, summary, wall = run_suite(root)
        print(f'control (no change): exit {code}; {summary}; {wall:.1f} s', flush=True)
        if code != 0 or failures:
            bad.append('control')
        for name, where, removes, old, new in MUTANTS:
            text, line = mutate(original, old, new)
            target.write_text(text)
            code, failures, summary, wall = run_suite(root)
            caught = code != 0 and bool(failures)
            if not caught:
                bad.append(name)
            tests = '; '.join(f'{test} ({"/".join(sorted(kinds))})'
                              for test, kinds in sorted(failures.items()))
            rows.append((name, where, removes, line, caught, len(failures), tests, summary, wall))
            print(f'{name}: line {line}; exit {code}; caught {caught}; {summary}; {wall:.1f} s',
                  flush=True)
        target.write_text(original)

    print('\n| Mutant | Where | Removes | Line | Suite fails | Failing tests | Summary |')
    print('|---|---|---|---:|---|---|---|')
    for name, where, removes, line, caught, n, tests, summary, wall in rows:
        print(f'| {name} | {where} | {removes} | {line} | {"yes" if caught else "NO"} '
              f'({n} tests) | {tests} | {summary} |')
    if bad:
        print(f'\nNOT AS EXPECTED: {", ".join(bad)}')
        return 1
    print(f'\nControl passed; all {len(MUTANTS)} mutants make the suite fail.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
