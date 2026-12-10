"""Restore pinned outside sources under proposal/spec/. Check existing files without overwriting them."""
import argparse
import hashlib
import json
import shutil
import subprocess
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE.parent / "sources.lock.json").read_text())
WANT = [("SHRINCS.md", "shrincs_spec_proposal"), ("RULES.md", "challenge")]
PAUSE = 0.5  # seconds between downloads; vnprc's 107 files take about a minute


def raw_url(entry, name):
    repo = entry["url"].removesuffix(".git")
    name = urllib.parse.quote(name)
    if repo.startswith("https://gitlab.com/"):
        return f"{repo}/-/raw/{entry['revision']}/{name}"
    owner_repo = repo.removeprefix("https://github.com/")
    return f"https://raw.githubusercontent.com/{owner_repo}/{entry['revision']}/{name}"


def download(url, attempts=8):
    """Fetch one file politely: GitLab answers 429 to bursts, so wait as told (Retry-After) or back off, then retry."""
    for attempt in range(attempts):
        try:
            with urllib.request.urlopen(url, timeout=60) as response:
                return response.read()
        except urllib.error.HTTPError as error:
            if error.code not in (429, 503) or attempt == attempts - 1:
                raise
            wait = error.headers.get("Retry-After")
            time.sleep(min(float(wait), 120.0) if wait and wait.isdigit() else 2.0 ** attempt)


def restore(entry, name, dest, local, check):
    target = dest / name
    if target.is_file():
        data = target.read_bytes()
    elif check:
        raise SystemExit(f"{name}: missing; run proposal/fetch_sources.py first")
    elif local is not None:
        if not (local / name).is_file():
            raise SystemExit(f"{name}: missing from the local source")
        data = (local / name).read_bytes()
    else:
        data = download(raw_url(entry, name))
        time.sleep(PAUSE)
    if hashlib.sha256(data).hexdigest() != entry["file_sha256"][name]:
        raise SystemExit(f"{name}: SHA-256 differs from sources.lock.json; file not written")
    if not target.exists():
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    return len(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=("documents", "vnprc"), help="select one set of sources")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--from", dest="local", type=Path, metavar="DIR",
                      help="read the two documents from DIR, or the checkout with --only vnprc")
    mode.add_argument("--check", action="store_true", help="only check the cached files; never download")
    args = parser.parse_args()
    dest = HERE / "spec"
    # Preserve the original --from DIR interface for the draft and challenge rules.
    only = args.only or ("documents" if args.local is not None else None)
    if only != "vnprc":
        for name, key in WANT:
            entry = LOCK[key]
            size = restore(entry, name, dest, args.local, args.check)
            print(f"{name}: {size} bytes at {entry['revision'][:12]}, SHA-256 verified")
    if only != "documents":
        entry = LOCK["vnprc"]
        cache = dest / "vnprc"
        files = entry["file_sha256"]
        for path in cache.rglob("*"):
            if path.is_symlink() or (path.is_file() and path.relative_to(cache).as_posix() not in files):
                raise SystemExit(f"vnprc/{path.relative_to(cache)}: unexpected cached file")
        local = args.local
        with tempfile.TemporaryDirectory() as scratch:
            missing = [name for name in files if not (cache / name).is_file()]
            if missing and local is None and not args.check and shutil.which("git"):
                # One git clone at the pinned commit instead of one web request per file (GitLab rate-limits those).
                checkout = Path(scratch) / "vnprc"
                subprocess.run(["git", "clone", "--quiet", entry["url"], str(checkout)], check=True)
                subprocess.run(["git", "-C", str(checkout), "checkout", "--quiet", entry["revision"]], check=True)
                local = checkout
            for name in files:
                restore(entry, name, cache, local, args.check)
        print(f"vnprc: {len(files)} files at {entry['revision']}, SHA-256 verified")


if __name__ == "__main__":
    main()
