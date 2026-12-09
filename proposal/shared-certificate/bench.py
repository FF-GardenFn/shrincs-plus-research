"""Run one local entry point in this process; report wall time, CPU and peak RSS."""
import importlib
import resource
import sys
import time

if __name__ == '__main__':
    if sys.argv[1:] not in (['experiment'], ['ledger'], ['security'], ['audit']):
        raise SystemExit('choose experiment, ledger, security or audit')
    start, cpu = time.perf_counter(), time.process_time()
    importlib.import_module(sys.argv[1]).main()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss /= 2**20 if sys.platform == 'darwin' else 1024
    print(f'CHECKED observed wall={time.perf_counter()-start:.3f}s CPU={time.process_time()-cpu:.3f}s peak_RSS={rss:.2f} MiB')
