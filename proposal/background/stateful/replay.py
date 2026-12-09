"""Run the evidence scripts serially; check the run log, links, and resource limits."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
import resource
import runpy
import sys
import time

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
log = (HERE / "RUNS.md").read_text()
report = (HERE / "REPORT.md").read_text()
for name in ("baseline", "ranks", "prices", "wire", "examples"):
    buf = StringIO()
    start = time.process_time()
    with redirect_stdout(buf):
        runpy.run_path(str(HERE / (name + ".py")), run_name="__main__")
    elapsed = time.process_time() - start
    assert elapsed < 180
    assert buf.getvalue().rstrip() in log, f"{name}: stdout differs from RUNS.md"
    print(f"{name}: matches")

for src in (report, log):
    prose = re.sub(r"```.*?```|`[^`\n]*`", "", src, flags=re.S)
    for target in re.findall(r"\[[^\]\n]*\]\(([^)\s]+)\)", prose):
        path = target.split("#", 1)[0]
        if path and "://" not in path:
            assert (HERE / path).is_file(), f"missing link: {path}"
peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
peak_mib = peak / (1024**2 if sys.platform == "darwin" else 1024)
wire_kib = sum(p.stat().st_size for p in HERE.rglob("*") if p.is_file())/1024
words = sum(len(line.split()) for line in report.splitlines() if not line.startswith("|"))
assert peak_mib < 500 and wire_kib < 50 * 1024 and words <= 1250
print(f"prose words={words}; out={wire_kib:.1f} KiB; peak RSS={peak_mib:.1f} MiB; local links OK")
