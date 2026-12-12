"""Check the displayed figures directly against recorded data. No simulation imports."""
import csv
import json
from decimal import Decimal as D
from fractions import Fraction
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load():
    with (HERE / "results.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    index = {}
    for row in rows:
        key = int(row["n"]), row["case"], row["approach"]
        require(key not in index, f"duplicate row {key}")
        index[key] = row
    sizes = json.loads((HERE / "sizes.json").read_bytes())
    log = (HERE / "logs/digest.txt").read_text(encoding="utf-8")
    return index, sizes, log


def verify(page, index, sizes, log):
    def case(name, approach="pairs-root", n=1000):
        return index[n, name, approach]

    methods = {
        "Direct, owners online": "direct",
        "Fixed presigned SIGHASH_ALL": "fixed-one",
        "signed pairs, root per occupied block and proof in an output per late input": "pairs-root",
        "signed pairs, public record per owner looked up by outpoint": "pairs-record",
    }
    root = case("combined")
    n = int(root["n"])
    delivered = int(root["helper_eventual"])
    require(delivered == int(root["moved_eventual"]) > 0, "root delivery")
    require(int(root["roll"]) and int(root["repair"]) and int(root["late"])
            and int(root["orphan_vB"]) == int(root["re_enroll_vB"]) > 0, "late repair")
    require(int(root["sites_up"]) == int(root["copies"]) - int(root["forced_down"]), "surviving sites")
    require(int(root["spent"]) + int(root["live"]) == n, "withdrawals")
    require(int(root["orphan_block_owners"]) == (n - 1) % sizes["slots"] + 1, "last group")
    require(sizes["control_bytes"] == 1, "later spend uses a depth-zero leaf")
    later = sizes["later"]
    sigs = [v["signature_bytes"] for v in later]
    spend = [v["stripped"] + (v["witness"] + 3) // 4 for v in later]
    require(spend == [v["vB"] for v in later] and len(spend) == 2, "later spend weights")

    slots = sizes["slots"]
    require(slots == 2 ** sizes["depth"], "root capacity")
    blocks = (n + slots - 1) // slots
    require(int(root["enrollment_blocks"]) == blocks, "occupied blocks")
    root_cost, rem1 = divmod(int(root["initial_enroll_vB"]), blocks)
    record_cost, rem2 = divmod(int(case("combined", "pairs-record")["initial_enroll_vB"]), n)
    require(rem1 == rem2 == 0 and sizes["anchor_vB"] == dict(root=root_cost, record=record_cost),
            "enrollment costs")

    def total(r, i):
        sig = sigs[i]
        moves = int(r["moved_eventual"])
        bill = int(r["chain_enroll_vB"]) + int(r["assembly_vB"]) + moves * spend[i]
        require(int(r["later%d_vB" % sig]) == moves * spend[i], "later cost")
        require(int(r["life%d_vB" % sig]) == bill, "lifetime cost")
        require(D(r["life%d_vB_per_start" % sig]) == D(bill) / n, "cost per start")
        return bill

    totals = {}
    table = [line for line in page.splitlines() if line.startswith("|")]
    require(len(table) == 2 + len(methods), "missing or extra table rows")
    require(table[0] == "| Method | Protected at cutoff | Moved by cutoff | Eventually moved without the owner | Lifetime vB per starting coin |"
            and table[1] == "|---|---|---|---|---|", "table headings or separator")
    for line, (label, method) in zip(table[2:], methods.items()):
        r = case("combined", method)
        bills = totals[method] = [total(r, i) for i in range(2)]
        cost = " / ".join(f"{D(x)/n:,.1f}" for x in bills)
        if not int(r["moved_eventual"]):
            require(bills == [0, 0], "fixed bill")
            cost = "No move"
        expected = [label, r["protected"], r["moved_deadline"], r["helper_eventual"], cost]
        require(line == "| " + " | ".join(expected) + " |", f"{method} expected {expected}")

    # Hold batch composition constant, removing whole stripped outputs.
    payload = sum(sizes["proof_fields"]) + sizes["depth"] * sizes["siblings_bytes"]
    output, remainder = divmod(int(root["proof_vB"]), delivered)
    require(not remainder and output == sizes["proof_output_bytes"] and
            payload == sizes["proof_payload_bytes"], "root proof sizes")
    extra = delivered * D(payload) / 4 - int(root["proof_vB"])
    alt = [v + extra for v in totals["pairs-root"]]
    premium = 100 * (alt[0] / totals["direct"][0] - 1)

    small = {m: case("exactly-one", m, 128) for m in methods.values()}
    one = small["fixed-one"]
    count = int(one["n"])
    survivors = count - int(one["spent"])
    require(all(int(r["fixed_one_standard"]) for r in small.values()), "small batch fit")
    require(all(int(small[m]["moved_eventual"]) == survivors
                for m in ("direct", "pairs-root", "pairs-record")), "small deliveries")
    require(case("combined", "fixed-one")["fixed_one_standard"] == "0", "large batch fit")
    lost, unpaid = case("combined-one-site"), case("no-sponsor")
    for r in (lost, unpaid):
        other = case(r["case"], "pairs-record")
        require(all(r[k] == other[k] for k in ("protected", "helper_eventual")), "failure variants")
    require(lost["sites_up"] == unpaid["sponsor_offered"] == "0", "failure settings")
    require(f"surviving pairs {survivors}/{survivors} " in log and f"for {count} independent" in log
            and "by one satoshi" in log and "Matched BIP 143 digest" in log
            and log.rstrip().endswith("Exit code 0"), "digest run")
    deduction = {"one": 1}[re.search(r"by (\w+) satoshi", log)[1]]
    percent = lambda p: f"{100 * Fraction(p)}%"
    # Numbers outside the table must occur in the right paragraph, in order,
    # including repeated figures. Only protocol identifiers and links are excluded.
    checks = {
        "Digest check.": [count, one["spent"], survivors, deduction],
        "Enrollment.": [f"{sizes['cutoff']:,}", f"{sizes['cutoff'] - sizes['margin']:,}",
                        slots, root_cost, record_cost],
        "Combined case.": [f"{n:,}", percent(root["spend_p"]), root["spent"], root["copies"],
                           root["forced_down"], percent(root["other_site_failure_p"]),
                           root["sign_sat_vB"], root["exec_sat_vB"], root["orphan_block_owners"]],
        "Fixed batches.": [f"{sizes['relay_limit_WU']:,}", case("combined", "fixed-standard")["moved_eventual"],
                           one["spent"], count, one["moved_eventual"], survivors],
        "Protection and delivery.": [lost["protected"], lost["helper_eventual"],
                                     f"{int(unpaid['protected']):,}", unpaid["helper_eventual"]],
        "Later spend.": [*(f"{x:,}" for x in spend + sigs), sizes["key_bytes"]],
        "Root proof.": [output, payload, sizes["depth"], *(f"{x/n:,.0f}" for x in alt), f"{premium:.0f}%"],
    }
    numeric = 0
    for para in page.split("\n\n"):
        if para.startswith("|"):
            continue
        visible = re.sub(r"\]\([^)]+\)", "]", para)
        visible = re.sub(r"\b(?:RIPEMD-160|duncan0k|BIP 143|P2WPKH|P2WSH|P2MR|SegWit v0|0x83|python3|offline_migration_bip143_check.py)\b", "", visible)
        values = re.findall(r"[-+]?\d+(?:,\d{3})*(?:\.\d+)?%?", visible)
        key = next((k for k in checks if para.startswith("**" + k + "**")), None)
        expected = list(map(str, checks.pop(key))) if key else []
        require(values == expected, f"{key or para[:45]} found {values}, expected {expected}")
        numeric += len(values)
    require(not checks, f"missing paragraphs {list(checks)}")
    return numeric, len(methods)


def main():
    page = (HERE / "README.md").read_text(encoding="utf-8")
    numeric, rows = verify(page, *load())
    print(f"OK. {rows} complete result rows and {numeric} figures in the text, including the witness estimate.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, IndexError, ArithmeticError) as error:
        sys.exit(str(error))
