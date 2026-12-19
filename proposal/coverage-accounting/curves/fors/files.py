"""Check the two saved outputs and the numerical claims on each page."""
from collections import Counter
from difflib import unified_diff
import json
import re
import sys


def compare_page(path, lines, figures, givens, expected_quotes):
    page = path.read_text(encoding="utf-8") if path.exists() else ""
    fences = r"^```text\n(.*?)^```$"
    quotes = [s for block in re.findall(fences, page, re.M | re.S) for s in block.splitlines()]
    errors = []
    if len(quotes) != expected_quotes:
        errors.append(f"{path.name} has {len(quotes)} quoted lines, expected {expected_quotes}")
    for s in quotes:
        if s not in lines:
            errors.append(f"{path.name} quotes a line absent from the run: {s}")
    body = re.sub(fences, "", page, flags=re.M | re.S)
    actual = Counter(s for s in body.splitlines() if re.search(r"\d", s))
    expected = Counter(figures + givens)
    for s in (expected-actual).elements():
        errors.append(f"{path.name} is missing: {s}")
    for s in (actual-expected).elements():
        errors.append(f"{path.name} has an unexpected line: {s}")
    return errors


def finish(folder, lines, summary, pages):
    record = "\n".join(lines) + "\n"
    data = json.dumps(summary, indent=2, ensure_ascii=False) + "\n"
    if not sys.argv[1:]:
        print(record, end="")
        return 0
    if sys.argv[1:] == ["--json"]:
        print(data, end="")
        return 0
    if sys.argv[1:] != ["--verify"]:
        raise SystemExit("Use --verify, --json, or no option")
    errors = []
    for name, expected in (("selfcheck.out", record), ("summary.json", data)):
        path = folder / name
        saved = path.read_text(encoding="utf-8") if path.exists() else ""
        if expected != saved:
            errors.extend(unified_diff(saved.splitlines(keepends=True), expected.splitlines(keepends=True),
                                       fromfile=name, tofile="run", lineterm=""))
    for name, spec in pages.items():
        errors.extend(compare_page(folder / name, lines, *spec))
    if errors:
        print("\n".join(errors))
        return 1
    for name, (figures, _, quotes) in pages.items():
        print(f"{name} matches {quotes} quoted lines and {len(figures)} computed lines.")
    print("OK. The record and the page match the run.")
    return 0
