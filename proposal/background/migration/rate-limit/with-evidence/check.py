"""Run the search, compare it with its record, then read the marked evidence in the page."""

from itertools import zip_longest
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
SUCCESS = "OK. The search matches its record and the page matches the search."


def main(page_path):
    errors = []
    proc = subprocess.run([sys.executable, "-B", "search.py"], cwd=HERE, capture_output=True)
    if proc.returncode:
        errors.append(f"search.py exited {proc.returncode}\n{proc.stderr.decode(errors='replace')}")
    saved = (HERE / "selfcheck.out").read_bytes()
    if saved != proc.stdout:
        pos = next(i for i, (a, b) in enumerate(zip_longest(saved, proc.stdout)) if a != b)
        errors.append(f"selfcheck.out differs from search.py at byte {pos}\n"
                      f"  recorded {saved[pos:pos+64]!r}\n  produced {proc.stdout[pos:pos+64]!r}")
    elif not proc.returncode:
        print("search.py matches selfcheck.out byte for byte.")
    lines = proc.stdout.decode("utf-8").splitlines()
    if not lines or lines[-1] != "OK":
        errors.append("the search did not end with OK")

    page = Path(page_path).read_text(encoding="utf-8")

    # Every line of a text block on the page is a line the search printed.
    quoted = 0
    for block in re.findall(r"```text\n(.*?)```", page, flags=re.S):
        for line in block.splitlines():
            quoted += 1
            if line not in lines:
                errors.append(f"the page quotes a line the search did not print:\n  {line}")
    if not quoted:
        errors.append("the page quotes no line of the search")

    # Marked figures.
    grid = lines[0].removeprefix("GRID ") if lines else ""
    checked = dict(zip(*[iter(lines[1].split()[1:])] * 2)) if len(lines) > 1 else {}
    distinct = dict(zip(*[iter(lines[2].split()[1:5])] * 2)) if len(lines) > 2 else {}
    expected = {
        "grid": grid,
        "rules": checked.get("rules"),
        "cases": checked.get("cases"),
        "distinct-rules": distinct.get("rules"),
        "distinct-cases": distinct.get("cases"),
        "command": "python3 -B check.py",
        "last": SUCCESS,
    }
    seen = set()
    for name, value in re.findall(r"<!-- fig ([a-z-]+) -->`([^`]*)`", page):
        seen.add(name)
        if name not in expected:
            errors.append(f"unknown figure on the page: {name}")
        elif expected[name] != value:
            errors.append(f"figure {name}: the page says {value!r}, the search says {expected[name]!r}")
    for name in sorted(set(expected) - seen):
        errors.append(f"figure {name} is not on the page")

    # The rows the page's prose relies on.
    rows = {line.split()[1]: line for line in lines if line.startswith("ROW ")}
    for name in ("I+", "L+", "H+"):
        if "| differ 0 | worst where e=0: 0 |" not in rows.get(name, ""):
            errors.append(f"row {name} no longer matches the expression in every case in range")
    for name in ("R0", "Rb", "G+", "C+", "I-"):
        if "| differ 0 |" in rows.get(name, "| differ 0 |"):
            errors.append(f"row {name} is missing or no longer differs from the expression")

    if errors:
        print("\n".join(errors))
        print("FAILED")
        return 1
    print(f"{quoted} quoted lines and {len(seen)} figures match.")
    print(SUCCESS)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else HERE / "README.md"))
