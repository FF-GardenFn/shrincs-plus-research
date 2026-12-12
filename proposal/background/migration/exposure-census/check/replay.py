"""Compare the measurement, ignoring times, file layout and machine-dependent counters."""
import json
from pathlib import Path
import sys

EXPECT = Path(__file__).resolve().parents[1] / 'tables'


def compare(root):
    for name in ('by-type.csv', 'exposed-hashed.csv', 'hashed-all.csv', 'p2pk.csv'):
        if (EXPECT/name).read_bytes() != (root/name).read_bytes():
            sys.exit('Different ' + name)
        print('PASS ', name)
    a,b = [json.loads((p/'summary.json').read_text()) for p in (EXPECT, root)]
    for key in ('base_height', 'base_hash', 'totals', 'by_type', 'distinct_hashed_scripts',
                'exposed_by_class', 'exposed_by_class_and_route', 'exposed_by_first_shown_year'):
        if a[key] != b[key]:
            sys.exit('Different ' + key)
    for key in ('blocks','transactions','inputs','outputs'):
        if a['scan'][key] != b['scan'][key]:
            sys.exit('Different scan ' + key)
    for event in ('payments','publications'):
        for key in ('tested','matched'):
            if a['candidates'][event][key] != b['candidates'][event][key]:
                sys.exit('Different ' + event + ' ' + key)
    print('PASS  summary, selected blocks and exact match counts')
    for name in ('coins-per-script-978959.txt','extra-before-after.csv','extra-first-paid.csv',
                 'extra-p2pk-keys.txt','extra-concentration.txt'):
        if (EXPECT/'extra'/name).read_text() != (root/'extra'/name).read_text():
            sys.exit('Different ' + name)
        print('PASS ', name)


if __name__ == '__main__':
    compare(Path(sys.argv[1]))
