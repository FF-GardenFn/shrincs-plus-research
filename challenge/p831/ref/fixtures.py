"""Fixed public test inputs and deterministic JSON serialization (docs/SPEC.md:59-61)."""
import hashlib
import json
from pathlib import Path

VECTORS = Path(__file__).resolve().parent / "vectors"
INPUTS = {
    "zero": (bytes(32), bytes(32)),
    "ascending": (bytes(range(32)), bytes(reversed(range(32)))),
    "labelled": (hashlib.sha256(b"p831 ref key 2").digest(), hashlib.sha256(b"p831 ref message 2").digest()),
}


def fixture(name, obj, write, out=VECTORS):  # docs/SPEC.md:59-61, serialization only
    path = Path(out) / (name + ".json")
    data = json.dumps(obj, indent=2) + "\n"
    if write:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data, encoding="ascii")
    elif path.read_text(encoding="ascii") != data:
        raise AssertionError("fixture differs: " + str(path))
    return path
