"""Recompute the single-oracle accounting and check both numbered pages."""
from collections import Counter
from difflib import unified_diff
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled. Run without -O.")

sys.dont_write_bytecode = True
import bounds as b
import pages
import small
import certificate
import stress

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from page_markup import page_text

HERE = Path(__file__).resolve().parent
METRICS = {
    "independent": "Independent factor at $N$",
    "grouped": "Grouped factor at $N$",
    "mean_trials": "Independent factor at the mean trial count",
    "capped_trials": "Independent factor at $T$",
    "direct": "Direct bound including losses",
    "reduction": "All trials including losses",
}
NAMES = {"uniform": "Uniform", "prefix": "Prefix", "private": "Private pruning",
         "counter": "Public counters"}


def power(n):
    assert n > 0 and n & (n-1) == 0
    return n.bit_length() - 1


def render(lines, fields):
    return [re.sub(r"@(\w+)@", lambda match: str(fields[match[1]]), s) for s in lines]


def run():
    tests, games = small.run()
    tests.extend(stress.run(games))
    integers, metrics, bits, extras = b.compare()
    exact, results, gaps, saving, ratio = certificate.certify()
    assert exact == integers
    assert results == [(f"{metrics[key]:.12e}", f"{bits[key]:.10f}") for key in METRICS]
    assert gaps == [f"{extras[key]:.10f}" for key in ("mean_gap", "cap_gap", "saving")]
    assert saving == f"{extras['saving']:.2f}" and ratio == f"{extras['ratio']:.8e}"
    groups, last, leaders, followers, ideal, cap, row_exp, time_exp = integers
    assert b.ETA.numerator == 1
    fields = dict(Nlog=power(b.N), h=b.H, b=b.BITS, size=b.SIZE, last=last,
                  k=b.TREES, a=b.HEIGHT, Klog=power(b.KEYS), qlog=power(b.Q),
                  eta=power(b.ETA.denominator), ideal=ideal, cap=cap, slack=power(b.SLACK),
                  tail=b.TAIL_BITS, eps=b.LOSS_BITS, groups=groups, leaders=leaders,
                  followers=followers, row_exp=row_exp, time_exp=time_exp,
                  agreement=b.AGREEMENT, precisions=" and ".join(map(str, b.PRECISIONS)))
    for key in ("mean_gap", "cap_gap", "saving"):
        fields[key] = f"{extras[key]:.10f}"
    fields["rounded_saving"] = f"{extras['saving']:.2f}"
    mantissa, exponent = f"{extras['ratio']:.8e}".split("e")
    fields["ratio"] = mantissa + r"\times10^{" + str(int(exponent)) + "}"
    checks = dict(tests)
    win, mean, twice, cond, count, success = checks["stopping"]
    fields.update(stop_win=win, stop_mean=mean, stop_twice=twice, stop_cond=cond,
                  stop_total=count / win, stop_good=count, stop_avoid=success,
                  stop_full=mean / cond, reject=checks["rejected output and relaxed trial game"][0])
    assert len(games) == 5
    single, uniform, prefix, _, public = games
    total, above, better, capped = checks["independent games, above bare, gain from stopping, extra capped"]
    one, both, best, gain = checks["prefix one, both, optional, stopping gain"]
    counter, pooled, split = checks["counter optimum, pooled, split"]
    large, unit = checks["prefix large alphabet and unit bound"]
    histories, new, leader, cell = checks["category histories and maxima"]
    gap, limited = checks["gap unlimited and cap four"]
    trees, tree_main, tree_split = checks["two-tree optimum, general and split"]
    assert gap == fields["reject"] and best == prefix[1]
    assert 32 * gap == 64 * limited == 1
    fields.update(single_gap=single[1]-single[2], total_games=total, above_bare=above,
                  stop_better=better, capped_games=capped, one_slot=one, both_slots=both,
                  prefix_opt=best, stop_gain=gain, pool_value=counter, pool_bound=pooled,
                  pool_split=split, large_value=large, large_unit=unit, limited_reject=limited,
                  histories=histories, max_new=new, max_leader=leader, max_cell=cell,
                  tree_value=trees, tree_bound=tree_main, tree_split=tree_split,
                  rules=checks["monotone rules and tight positive moments"][0],
                  relaxed_games=checks["relaxed games and tightest nontrivial multi-trial case"][0],
                  limit=certificate.LIMIT, scale_log=certificate.DIGITS, log_terms=certificate.TERMS)
    fields.update(uniform_gap=uniform[1]-uniform[2], counter_gap=public[1]-public[2],
                  single=single[1], uniform=uniform[1], uniform_leaves=uniform[0][3],
                  public_leaves=public[0][3], public_base=public[2],
                  simple_counter=small.counter_policy(public[0][3]))
    assert fields["simple_counter"] < public[1]

    numbers = [f"| {label} | {metrics[key]:.12e} | {bits[key]:.10f} |"
               for key, label in METRICS.items()]
    rows = []
    report = ["CHECKED  exact finite enumerations"]
    for label, result in tests:
        values = result if isinstance(result, (list, tuple)) else (result,)
        report.append(label + "  " + "  ".join(map(str, values)))
    report.append("CHECKED  full tables agree with factored search for every selector")
    report.append("CHECKED  both solvers and policy replay agree on all five values")
    report.append("selector  keys messages leaves queries  optimum bare general leaf-bound  states")
    for case, value, base, general, special, states in games:
        kind, keys, messages, leaves, q = case
        cells = [NAMES[kind], keys, messages, leaves, q, value, base, general, special]
        report.append("  ".join(map(str, cells + [states])))
        rows.append("| " + " | ".join(map(str, cells)) + " |")
    report.extend([
        "CHECKED  uniform excesses {single_gap} and {uniform_gap}  counter excess {counter_gap}".format(**fields),
        "CHECKED  simple public counter strategy {simple_counter}".format(**fields),
        f"CHECKED  N={b.N}  h={b.H}  b={b.BITS}  size={b.SIZE}  last={last}  k={b.TREES}  a={b.HEIGHT}",
        "DESIGN  K=2^{Klog}  q=2^{qlog}  eta=2^-{eta}".format(**fields),
        f"CHECKED  full groups {groups}  leaders {leaders}  followers {followers}",
        f"CHECKED  mean {ideal}  slack {b.SLACK}  cap {cap}",
        f"CHECKED  row exponent {row_exp}  trial exponent {time_exp}  both allowances 2^-{b.TAIL_BITS}",
        f"CHECKED  direct and trial multipliers, full-history lower multiplier within 2^-{b.LOSS_BITS} of one",
        "NUMERICAL  {precisions} decimal digits, relative differences below 10^-{agreement}".format(**fields),
        "CHECKED  rational enclosures through {limit} visits at scale 10^{scale_log}, "
        "{log_terms} logarithm terms".format(**fields),
        *numbers,
        "CHECKED  factor gaps {mean_gap} and {cap_gap} bits at mean and cap".format(**fields),
        f"CHECKED  corrected saving {fields['saving']} bits  ratio {extras['ratio']:.8e}",
    ])
    expected = {"README.md": render(pages.README, fields) + numbers + rows,
                "PROOFS.md": render(pages.PROOFS, fields)}
    return "\n".join(report) + "\n", expected


def read(name):
    path = HERE / name
    return path.read_bytes().decode("utf-8") if path.is_file() else ""


def compare(record, expected):
    errors = []
    saved = read("selfcheck.out")
    if saved != record:
        errors.extend(unified_diff(saved.splitlines(True), record.splitlines(True),
                                    fromfile="selfcheck.out", tofile="run"))
    for page, rows in expected.items():
        actual = Counter(s for s in page_text(read(page)).splitlines() if pages.tracked(s))
        wanted = Counter(rows)
        for s in (wanted - actual).elements():
            errors.append(f"{page} missing or changed: {s}\n")
        for s in (actual - wanted).elements():
            errors.append(f"{page} unexpected: {s}\n")
    if errors:
        sys.stderr.write("".join(errors))
        return 1
    for page, rows in expected.items():
        print(f"{page} matches all {len(rows)} listed lines.")
    print("OK. The record and the page match the run.")
    return 0


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--verify"]):
        raise SystemExit("Usage: python3 -B check.py [--verify]")
    text, expected_pages = run()
    if sys.argv[1:]:
        raise SystemExit(compare(text, expected_pages))
    sys.stdout.write(text)
