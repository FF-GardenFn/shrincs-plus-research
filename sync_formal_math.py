"""Restore the pinned full Formal Math working tree; never replace existing work."""
import json
import subprocess
from pathlib import Path

here = Path(__file__).resolve().parent
pin = json.loads((here / "sources.lock.json").read_text())["formal_math"]
dest = here / "upstream" / "formal-math"


def git(*args):
    return subprocess.check_output(["git", "-C", str(dest), *args])


if not dest.exists():
    dest.mkdir(parents=True)
    git("init", "--quiet")
    git("remote", "add", "origin", pin["url"])
    git("fetch", "--quiet", "--depth=1", "origin", pin["revision"])
    git("switch", "--quiet", "--detach", "FETCH_HEAD")

if not (dest / ".git").exists():
    raise SystemExit("existing directory is not the expected checkout")
for rev, expected in [("HEAD", pin["revision"]), ("HEAD^{tree}", pin["tree"])]:
    if git("rev-parse", rev).decode().strip() != expected:
        raise SystemExit("existing checkout differs from pin; nothing was overwritten")
if git("status", "--porcelain") or len(git("ls-files", "-z").split(b"\0")) - 1 != pin["tracked_files"]:
    raise SystemExit("checkout is dirty or incomplete; nothing was overwritten")
print(f"Verified {pin['tracked_files']} tracked paths at {pin['revision']}.")
