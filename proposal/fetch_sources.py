"""Place the two pinned outside documents under proposal/spec/ and check their SHA-256 against sources.lock.json.

    python3 proposal/fetch_sources.py            download at the pinned revisions
    python3 proposal/fetch_sources.py --from DIR copy from a local directory instead

A file already present is checked and never overwritten.
"""
import hashlib
import json
import sys
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE.parent / "sources.lock.json").read_text())
WANT = [("SHRINCS.md", "shrincs_spec_proposal"), ("RULES.md", "challenge")]


def raw_url(entry, name):
    owner_repo = entry["url"].removesuffix(".git").split("github.com/")[1]
    return f"https://raw.githubusercontent.com/{owner_repo}/{entry['revision']}/{name}"


def main():
    local = Path(sys.argv[sys.argv.index("--from") + 1]) if "--from" in sys.argv else None
    dest = HERE / "spec"
    dest.mkdir(exist_ok=True)
    for name, key in WANT:
        entry = LOCK[key]
        expected = entry["file_sha256"][name]
        target = dest / name
        if target.exists():
            data = target.read_bytes()
        elif local is not None:
            data = (local / name).read_bytes()
        else:
            with urllib.request.urlopen(raw_url(entry, name), timeout=60) as response:
                data = response.read()
        if hashlib.sha256(data).hexdigest() != expected:
            raise SystemExit(f"{name}: SHA-256 differs from sources.lock.json; nothing was written")
        if not target.exists():
            target.write_bytes(data)
        print(f"{name}: {len(data)} bytes at {entry['revision'][:12]}, SHA-256 verified")


if __name__ == "__main__":
    main()
