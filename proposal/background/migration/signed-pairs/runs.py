"""Render the run record from the stored observations. No timing enters the study."""
import json
from hashlib import sha256
from pathlib import Path

DIR = Path(__file__).resolve().parent


def render():
    receipt = json.loads((DIR / "run-receipt.json").read_bytes())
    lines = [
        "# Reproducing the study", "",
        "From this folder, run the commands in order with the standard library and RIPEMD-160",
        "available in `hashlib`. Leave assertions enabled. The simulation rewrites the three",
        "products below. The two verifiers can also check an existing copy without rewriting it.", "",
        "| Command | Recorded exit | Output |", "|---|---|---|",
    ]
    for run in receipt["runs"]:
        path = "logs/" + run["log"] + ".txt"
        lines.append(f"| `python3 -B {run['script']}` | {run['exit']} | [{run['log']}]({path}) |")
    lines += ["", "## Regenerated files", "", "| File | Bytes | SHA-256 |", "|---|---|---|"]
    for name, record in receipt["products"].items():
        lines.append(f"| [{name}]({name}) | {record['bytes']:,} | `{record['sha256']}` |")
    lines += [
        "", "The [receipt](run-receipt.json) records these runs. Elapsed times in the logs can vary.",
        "The [reference](reference.json) gives the original table digest and fixture fingerprints.",
        "The [source manifest](inputs.sha256) covers the local experiment and its checks.",
        "See [the study](README.md) for the changes to the original layout and dependencies.", ""
    ]
    return "\n".join(lines).encode()


def check():
    assert (DIR / "RUNS.md").read_bytes() == render(), "run record differs"
    for name, record in json.loads((DIR / "run-receipt.json").read_bytes())["products"].items():
        data = (DIR / name).read_bytes()
        assert record == dict(bytes=len(data), sha256=sha256(data).hexdigest()), name


if __name__ == "__main__":
    (DIR / "RUNS.md").write_bytes(render())
    print("Wrote RUNS.md from run-receipt.json.")
