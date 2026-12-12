"""Select the chain, checkpoint whole flat files and join their sorted reductions."""
import hashlib
import multiprocessing
import shutil
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed

from .chain import index_files
from .join import exact_join
from .state import FORMAT, identity, load, new_directory, peak_rss, progress, save
from .wire import Invalid
from .worker import scan_file


def pilot_indices(total, n):
    if n is None or n >= total: return list(range(total))
    if n == 1: return [total//2]
    return [i*(total-1)//(n-1) for i in range(n)]


def pilot_report(rows, nfiles, workers, header_seconds):
    sums = Counter()
    for path,row in rows:
        counts = {k:row.get(k,0) for k in ("transactions","inputs","outputs","records","record_bytes")}
        counts.update(probes=row["pay_tested"]+row["show_tested"],bitmap_passes=row["pay_passed"]+row["show_passed"])
        sums.update(counts)
        sums["seconds"] += row["worker_wall_seconds"]
        progress(f"pilot {path.name}: "+" ".join(f"{k}={v}" for k,v in counts.items()) +
                 f" seconds={row['worker_wall_seconds']:.4f} peak_rss_bytes={row['worker_peak_rss_bytes']}")
    scale = nfiles/len(rows)
    fields = " ".join(f"{k}={round(v*scale)}" for k,v in sums.items() if k != "seconds")
    total = sums["seconds"]*scale
    progress(f"pilot extrapolation {len(rows)}/{nfiles} files: {fields} worker_seconds={total:.2f} "
             f"ideal_scan_seconds={total/min(nfiles,workers):.2f} header_seconds={header_seconds:.2f} "
             "(file-count expansion; join excluded)")


def scan(blocks, heights, work, workers, pilot=None, parts_dir=None):
    if workers < 1 or (pilot is not None and pilot < 1):
        raise Invalid("workers and pilot file count must be positive")
    snap, dest = work/"snapshot", work/"scan"
    meta = load(snap/"meta.json")
    if meta["params"]["format"] != FORMAT:
        raise Invalid("incompatible snapshot format; rebuild in a fresh work directory")
    base = bytes.fromhex(meta["base"])[::-1]
    def config_now():
        paths = sorted(blocks.glob("blk*.dat"))
        if (blocks/"xor.dat").exists(): paths.append(blocks/"xor.dat")
        return {"format":FORMAT,"snapshot":meta["params"],"base":meta["base"],
                "blocks":[identity(p) for p in paths],
                "heights_sha256":hashlib.sha256(heights.read_bytes()).hexdigest() if heights else None}
    config = config_now()
    if dest.exists():
        if load(dest/"config.json") != config:
            raise Invalid("scan state belongs to different inputs; use a fresh work directory")
        if pilot is not None:
            paths = sorted(blocks.glob("blk*.dat"))
            stored = load(dest/"file-stats.json")
            pilot_report([(paths[i],stored[i]) for i in pilot_indices(len(paths),pilot)],len(paths),workers,0)
        progress("scan already complete")
        return
    start = time.perf_counter()
    progress("scan: indexing block headers")
    jobs,times,key = index_files(blocks,heights,base)
    header_seconds = time.perf_counter()-start
    partial = work/"scan-parts" if parts_dir is None else parts_dir/("census-"+hashlib.sha256(bytes(work.resolve())).hexdigest()[:16])
    if not partial.exists():
        with new_directory(partial) as tmp: save(tmp/"config.json",config)
    if load(partial/"config.json") != config:
        raise Invalid("partial scan has different inputs; use a fresh work directory")
    paths = list(jobs)
    indices = pilot_indices(len(paths),pilot)
    parts = [partial/f"{i:06d}" for i in indices]
    pending = [(paths[i],jobs[paths[i]],key,snap,meta["params"]["bitmap_bits"],part)
               for i,part in zip(indices,parts) if not part.is_dir()]
    del jobs
    progress(f"scan: {len(times)} selected headers, {len(pending)}/{len(parts)} files to process, workers={workers}")
    if pending:
        ctx = multiprocessing.get_context("spawn")
        with ProcessPoolExecutor(max_workers=workers,mp_context=ctx) as pool:
            tasks = {pool.submit(scan_file,job):job[0].name for job in pending}
            for i,task in enumerate(as_completed(tasks),1):
                try:
                    counts = task.result()
                except Exception as e:
                    for future in tasks: future.cancel()
                    raise Invalid(f"{tasks[task]}: {e}") from e
                progress(f"scan: {i}/{len(tasks)} {tasks[task]}: {counts.get('transactions',0)} selected transactions")
    rows = []
    for i,p in zip(indices,parts):
        if load(p/"job.json") != config["blocks"][i]:
            raise Invalid(f"checkpoint does not belong to {paths[i].name}")
        rows.append(load(p/"stats.json"))
    if config_now() != config:
        raise Invalid("block corpus changed during scan")
    if pilot is not None:
        pilot_report([(paths[i],r) for i,r in zip(indices,rows)],len(paths),workers,header_seconds)
        return
    reused = len(parts)-len(pending)
    del pending
    stats = Counter()
    for row in rows: stats.update(row)
    stats["worker_peak_rss_bytes"] = max(r["worker_peak_rss_bytes"] for r in rows)
    if stats["blocks"] != len(times):
        raise Invalid("selected block count disagrees with worker counts")
    scan_seconds = time.perf_counter()-start
    with new_directory(dest) as tmp:
        t = time.perf_counter()
        matches = exact_join(parts,snap,tmp,times,stats)
        if config_now() != config:
            raise Invalid("block corpus changed during join")
        for event in ("pay","show"): stats[event+"_matched"] = matches[event]
        save(tmp/"config.json",config)
        save(tmp/"file-stats.json",rows)
        save(tmp/"stats.json",{"counts":dict(stats),"base_height":max(times),"xor":bool(key),"workers":workers,
                               "height_mode":"explicit" if heights else "linked","files":len(parts),
                               "reused_files":reused,"parent_peak_rss_bytes":peak_rss(),
                               "header_and_scan_seconds":scan_seconds,"join_seconds":time.perf_counter()-t})
    shutil.rmtree(partial)
    progress(f"scan complete: {stats['transactions']} transactions, {stats['inputs']} inputs, {stats['outputs']} outputs")
