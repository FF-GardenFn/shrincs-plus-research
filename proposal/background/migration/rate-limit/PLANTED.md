# Check runs

## Unchanged page

Run from this folder.

```sh
python3 -B check.py
```

```text
search.py matches selfcheck.out byte for byte.
search2.py matches selfcheck2.out byte for byte.
Pair rejects the C0 repeat and replacement. Forgetting birth admits both.
Elapsed 31.23 s
OK. Both searches match their records. All figures and traces match.
```

The command exited with status 0. The time on the page comes from this run. A new run prints its own time.

## Changed copy

The copy raises the count of ordered proposals by one. It also changes the last script in `Back` while keeping the amounts fixed. Both changes go into the same copy. The command reads the original search records.

```sh
d=$(mktemp -d)
python3 -B - "$d/changed.md" <<'PY'
from pathlib import Path
import sys

page = Path("README.md").read_text(encoding="utf-8")
for old, new in [("408240", "408241"),
                 ("ordinary=1 out=(('W', 2), ('S', 1))", "ordinary=1 out=(('W', 2), ('W', 1))")]:
    assert page.count(old) == 1
    page = page.replace(old, new)
Path(sys.argv[1]).write_text(page, encoding="utf-8")
PY
python3 -B check.py "$d/changed.md"
```

The command exited with status 1 after 31.76 s. Both search outputs matched first. These were the two differences.

```text
changed.md:41 ordered
  expected 408240
  found    408241
changed.md:150 trace
  expected COUNTEREXAMPLE Back planted bound, authority, replacement V=(2,) N=2 P=2 h=0 | in=((0, 0), (-1, 0)) ordinary=1 out=(('W', 2), ('S', 1)) fee=0 | loss=(2,)
  found    COUNTEREXAMPLE Back planted bound, authority, replacement V=(2,) N=2 P=2 h=0 | in=((0, 0), (-1, 0)) ordinary=1 out=(('W', 2), ('W', 1)) fee=0 | loss=(2,)
```
