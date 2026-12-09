"""Run the four reproducibility checks in order in this process (invoke with -B)."""
from pathlib import Path
import resource
import runpy
import sys
from time import perf_counter, process_time


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    for name in ("layout.py", "costs.py", "batches.py", "witness.py"):
        start, cpu = perf_counter(), process_time()
        print(name, flush=True)
        runpy.run_path(str(here / name), run_name="__main__")
        print(f"  {perf_counter()-start:.3f} s wall, {process_time()-cpu:.3f} s CPU")
    # getrusage reports bytes on macOS and KiB on Linux.
    divisor = 2**20 if sys.platform == "darwin" else 2**10
    print(f"peak RSS: {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/divisor:.1f} MiB")
