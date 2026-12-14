"""Run both searches, then read the marked evidence in the supplied page."""

from collections import defaultdict
from itertools import zip_longest
from pathlib import Path
import re
import subprocess
import sys
from time import perf_counter


HERE = Path(__file__).resolve().parent
SUCCESS = "OK. Both searches match their records. All figures and traces match."


def run(script, record, errors):
    proc = subprocess.run([sys.executable, "-B", script], cwd=HERE, capture_output=True)
    if proc.returncode:
        errors.append(f"{script} exited {proc.returncode}\n{proc.stderr.decode(errors='replace')}")
    try:
        saved = (HERE / record).read_bytes()
    except OSError as exc:
        errors.append(f"{record} could not be read ({exc.strerror})")
        return []
    if saved != proc.stdout:
        pos = next(i for i, (a, b) in enumerate(zip_longest(saved, proc.stdout)) if a != b)
        errors.append(f"{record} differs from {script} at byte {pos}\n"
                      f"  recorded {saved[pos:pos+64]!r}\n  produced {proc.stdout[pos:pos+64]!r}")
    elif not proc.returncode:
        print(f"{script} matches {record} byte for byte.")
    return proc.stdout.decode("utf-8").splitlines()


def evidence(pool, mixed):
    """Index by search, tag and field. The same tag can occur in both logs."""
    rows = {}
    traces = defaultdict(list)
    for source, lines in (("Pool", pool), ("Mixed", mixed)):
        for line in lines:
            if line.startswith("COUNTEREXAMPLE "):
                tag = line.removeprefix("COUNTEREXAMPLE ").removeprefix("planted ").split()[0]
                traces[source, tag].append(line)
            elif " states | " in line:
                summary, states, second, third = line.split(" | ")
                tag, tests = summary.removeprefix("PROVED ").split(" ", 1)
                fields = dict(item.split()[::-1] for item in (states, second, third))
                rows[source, tag] = (tests.split(", "), fields)

    def common(source, tags, field):
        values = {rows[source, tag][1][field] for tag in tags}
        if len(values) != 1:
            raise ValueError(f"{source} has conflicting {field} counts for {tags}")
        return values.pop()

    def extract(lines, pattern):
        hits = [m for line in lines if (m := re.fullmatch(pattern, line))]
        if len(hits) != 1:
            raise ValueError(f"expected a single result matching {pattern}")
        return hits[0].groups()

    shapes, proposals = extract(pool, r"PROVED (\d+) shapes, (\d+) structural proposals")
    units, cases = extract(pool, r"PROVED direct search through (\d+) units agrees on all three peaks in (\d+) cases")
    ordered, total = extract(mixed, r"PROVED initial protected outcomes agree on (\d+) ordered proposals through total (\d+)")
    pools = [name for source, name in rows if source == "Pool"]
    controls = {"A", "F", "E", "F0"}
    others = {name for source, name in rows if source == "Mixed"} - controls

    # A past elapsed time belongs to the captured run, never to a new stopwatch.
    transcript = (HERE / "PLANTED.md").read_text(encoding="utf-8").splitlines()
    elapsed, = extract(transcript, r"Elapsed (\d+\.\d\d s)")
    figures = {
        "pool-grid": pool[0].removeprefix("PROVED "),
        "mixed-grid": mixed[0].removeprefix("PROVED grid covers "),
        "shapes": shapes, "proposals": proposals, "units": units, "cases": cases,
        "ordered": ordered, "total": total,
        "live": common("Pool", pools, "live"),
        "forks": common("Pool", pools, "forks"),
        "control-live": common("Mixed", controls, "schedules"),
        "control-forks": common("Mixed", controls, "forks"),
        "other-live": common("Mixed", others, "schedules"),
        "other-forks": common("Mixed", others, "forks"),
        "command": "python3 -B check.py", "last": SUCCESS, "time": elapsed,
    }
    return figures, rows, traces


def age_probe(traces):
    """Reuse the printed C0 amounts. Only the counterfactual view forgets birth."""
    import model2 as m

    line, = [s for s in traces["Pool", "C0"] if s.startswith("COUNTEREXAMPLE C0 dust ")]
    header, first, last, gross = line.split(" | ")[1:]
    v, n, p, h = map(int, re.fullmatch(r"V=(\d+) N=(\d+) P=(\d+) other=0 h=(\d+)", header).groups())
    rule = m.Rule("Pair", n, p)
    root = m.activate(rule, (("S", "K", v),))

    def spend(action):
        take, pay, fee, change = re.fullmatch(
            r"\((\d+),\) pay (\d+) fee (\d+) return \((?:(\d+),)?\)", action).groups()
        out = (("S", int(change)),) if change else ()
        if int(pay):
            out += (("W", int(pay)),)
        return int(take), m.Tx(((0, 0),), out, int(fee))

    x, withdraw = spend(first)
    y, again = spend(last)
    chain = m.Chain(rule, root)
    chain.append((withdraw,))
    prefix = chain.tip
    coin, = prefix.lines
    assert (x, y, h) == (v, coin.coins[0], coin.born)
    assert gross == f"gross {v} > {coin.cap}" and v > coin.cap
    chain.append(())
    for action in (lambda: m.apply(rule, prefix, h, again),
                   lambda: chain.replace(1, ((again,),))):
        try:
            action()
        except m.Invalid:
            continue
        raise ValueError("Pair accepted the second spend before the boundary")
    assert chain.tip == prefix
    forgotten = prefix._replace(lines=(coin._replace(born=-1),))
    assert not m.apply(rule, forgotten, h, again).lines[0].coins
    assert not m.connect(rule, forgotten, h + 1, (again,)).lines[0].coins
    assert not m.connect(rule, prefix, p, (again,)).lines[0].coins
    print("Pair rejects the C0 repeat and replacement. Forgetting birth admits both.")


def check_page(page, figures, rows, traces, errors):
    """Markers cover an inline quotation, the table, or a complete fenced block."""
    lines = page.read_text(encoding="utf-8").splitlines()
    unused = set(figures)
    missing_rows = set(rows)
    missing_traces = set(traces)
    links = {}
    section = ""
    table = False
    ordinal = 0

    def compare(name, expected, actual):
        if expected != actual:
            errors.append(f"{page.name}:{num} {name}\n  expected {expected}\n  found    {actual}")

    def figure(match):
        key, value = match.groups()
        if key not in unused:
            errors.append(f"{page.name}:{num} unknown or repeated figure {key}")
        else:
            unused.remove(key)
            compare(key, figures[key], value)
        return ""

    stream = iter(enumerate(lines, 1))
    for num, line in stream:
        if line.startswith("### "):
            section = line[4:].lower().replace(" ", "-")
        if line == "<!-- variants -->":
            table = True
            continue
        if not line.startswith("|"):
            table = False
        if table:
            if line in ("| Search | Code | Rule | State | States | Result and smallest failure |",
                        "|---|---|---|---|---|---|"):
                continue
            cells = [s.strip() for s in line.strip("|").split("|")]
            if len(cells) != 6:
                errors.append(f"{page.name}:{num} malformed variant row")
                continue
            source, code, meaning, state, count, outcome = cells
            key = source, code.strip("`")
            if key not in missing_rows:
                errors.append(f"{page.name}:{num} unknown or repeated row {source} {code}")
                continue
            missing_rows.remove(key)
            tests, values = rows[key]
            compare(f"{source} {code} states", values["states"], count)
            expected = "holds on the grid" if "bound" in tests else "fails"
            if "key ceiling" in tests:
                expected += ", key holds on the grid"
            elif any(" key ceiling " in t for t in traces.get(key, ())):
                expected += ", key fails"
            if key in traces:
                links[key] = re.findall(r"\]\(#([a-z-]+)\)", outcome)
            compare(f"{source} {code} result", expected,
                    re.sub(r"\[([^]]+)\]\(#[a-z-]+\)", r"\1", outcome))
            line = meaning + " " + state
        block = re.fullmatch(r"<!-- traces (Pool|Mixed) (.+) -->", line)
        if block:
            want = []
            for tag in block[2].split():
                key = block[1], tag
                if key not in missing_traces:
                    errors.append(f"{page.name}:{num} unknown or repeated trace group {key}")
                else:
                    missing_traces.remove(key)
                    compare(f"{tag} table link", [section], links.get(key))
                    want.extend(traces[key])
            num, opening = next(stream, (num, ""))
            compare("trace fence", "```text", opening)
            for expected in want:
                num, actual = next(stream, (num, "<end of page>"))
                compare("trace", expected, actual)
            num, closing = next(stream, (num, ""))
            compare("trace fence", "```", closing)
            continue

        rest = re.sub(r"<!-- fig ([a-z-]+) -->`([^`]+)`", figure, line)
        # List indices, the section citation and file and rule names are identifiers.
        if m := re.match(r"^(\d+)\. ", rest):
            ordinal += 1
            compare("clause number", str(ordinal), m[1])
            rest = rest[m.end():]
        rest = rest.replace("the topic's section 1.4", "")
        rest = re.sub(r"\b(?:search2\.py|model2\.py|selfcheck2\.out)\b", "", rest)
        rest = re.sub(r"`([A-F]0)`", lambda m: "" if ("Pool", m[1]) in rows else m[0], rest)
        if re.search(r"\d|COUNTEREXAMPLE|<!-- (?:fig|traces)", rest):
            errors.append(f"{page.name}:{num} unmarked figure or trace in {line}")
    for kind, missing in (("figures", unused), ("rows", missing_rows), ("traces", missing_traces)):
        if missing:
            errors.append(f"{page.name} missing {kind} {sorted(missing)}")


def main():
    if not __debug__ or len(sys.argv) > 2:
        print("Use python3 -B check.py [page] with assertions enabled.")
        return 1
    started = perf_counter()
    page = Path(sys.argv[1]) if len(sys.argv) == 2 else HERE / "README.md"
    errors = []
    try:
        pool = run("search.py", "selfcheck.out", errors)
        mixed = run("search2.py", "selfcheck2.out", errors)
        if not errors:
            figures, rows, traces = evidence(pool, mixed)
            age_probe(traces)
            check_page(page, figures, rows, traces, errors)
    except (OSError, AssertionError, ValueError, KeyError, IndexError, AttributeError, ImportError) as exc:
        errors.append(f"Check failed ({type(exc).__name__}) {exc}")
    print(f"Elapsed {perf_counter() - started:.2f} s")
    if errors:
        print("\n".join(errors))
        return 1
    print(SUCCESS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
