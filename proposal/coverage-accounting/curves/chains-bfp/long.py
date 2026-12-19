"""Long Theorem 2 sums. Run one selected block or all standard blocks."""
import argparse
import json

from exact import numerators
from parameters import PUBLISHED

if not __debug__:
    raise RuntimeError('Assertions must be enabled')


def jobs():
    for row in PUBLISHED[:6]:
        for s, L in dict.fromkeys(row.blocks):
            yield f'{row.name}.{s}.{L}', row.child, s, L


def calculate(name, p, s, L):
    end = 21 if name.startswith('256f.') else 18
    count, values = numerators(p, s, L, end)
    return dict(block=name, terms=count, successes=values)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('blocks', nargs='*', help='names such as 192s.2.9 (default all)')
    args = parser.parse_args()
    if set(args.blocks) - {name for name, *_ in jobs()}:
        parser.error('unknown block')
    for job in jobs():
        if not args.blocks or job[0] in args.blocks:
            print(json.dumps(calculate(*job), separators=(',', ':')), flush=True)


if __name__ == '__main__':
    main()
