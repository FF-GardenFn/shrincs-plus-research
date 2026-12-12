"""Aggregate-only result writer. All date conversion uses block header time in UTC."""
import csv
import filecmp
import tempfile
from array import array
from collections import Counter
from contextlib import closing, contextmanager
from itertools import groupby
from operator import itemgetter
from pathlib import Path

from .state import (AWAY, HASHED, KINDS, OWN, TYPES, FORMAT, attach, database, load,
                    new_directory, progress, save)
from .wire import Invalid

COLUMNS = {
    "by-type":("script_class",),
    "hashed-all":("script_class","exposed","year_created"),
    "exposed-hashed":("script_class","year_first_paid","kind_shown","route","year_created"),
    "p2pk":("year_created","coinbase","key_kind"),
}


def counts(n=0,sats=0):
    return {"coins":n,"satoshis":sats}


def add(table,key,n,s):
    c = table.get(key)
    if c is None:
        table[key] = counts(n,s)
    else:
        c["coins"] += n
        c["satoshis"] += s


def header_years(db, stats):
    rows = db.execute("SELECT h,year FROM times ORDER BY h")
    if stats["height_mode"] == "explicit":
        return dict(rows)  # Sparse test heights need not start at zero.
    years = array("H")  # Two bytes per linked header; no per-coin database probes.
    for height,year in rows:
        if height != len(years):
            raise Invalid("gap in linked header years")
        years.append(year)
    if len(years) != stats["base_height"]+1:
        raise Invalid("header years do not reach snapshot base")
    return years


@contextmanager
def result_directory(dest):
    if not dest.exists():
        with new_directory(dest) as tmp:
            yield tmp
        return
    # A replay can certify an existing release without overwriting any files.
    if not dest.is_dir():
        raise Invalid("tables destination is not a directory")
    with tempfile.TemporaryDirectory(dir=dest.parent,prefix=".tables-check-") as d:
        tmp=Path(d)
        yield tmp
        if ({p.name for p in dest.iterdir()} != {p.name for p in tmp.iterdir()}
                or not all((dest/p.name).is_file() and filecmp.cmp(p,dest/p.name,shallow=False) for p in tmp.iterdir())):
            raise Invalid("tables destination contains different results; choose a new directory")
    progress("tables already complete; all five files verified")


def write_tables(work, dest):
    snapshot, scan = work/"snapshot", work/"scan"
    meta, stats = load(snapshot/"meta.json"), load(scan/"stats.json")
    if meta["params"]["format"] != FORMAT:
        raise Invalid("incompatible snapshot format; use a fresh work directory")
    measured = Counter(stats["counts"])
    tables = {t:{} for t in COLUMNS}
    bytype, hashed, exposed, p2pk = (tables[n] for n in ("by-type","hashed-all","exposed-hashed","p2pk"))
    for c in TYPES: bytype[c,] = counts()
    routes = {c:{OWN:counts(),AWAY:counts()} for c in HASHED}
    shown_year = {}
    with closing(database(scan/"result.db")) as db:
        attach(db,snapshot/"coins.db","snap")
        years = header_years(db,stats)
        def year_at(h):
            try:
                return years[h]
            except (IndexError,KeyError):
                raise Invalid("missing header for table year") from None
        for cls,cb,kind,h,n,s in db.execute("SELECT cls,cb,kind,h,n,sats FROM snap.other ORDER BY cls,cb,kind,h"):
            add(bytype,(cls,),n,s)
            if cls == "p2pk": add(p2pk,(year_at(h),"yes" if cb else "no",kind),n,s)
        # Both cursors walk their primary key once. All coins sharing a script
        # reuse its observation, even when their creation heights differ.
        coins = db.execute("SELECT k,h,n,sats FROM snap.coin ORDER BY k,h")
        observed = db.execute("SELECT k,h,first,flags FROM observed ORDER BY k")
        for k,group in groupby(coins,itemgetter(0)):
            row = next(observed,None)
            if row is None or row[0] != k:
                raise Invalid("observations disagree with snapshot keys")
            _,h,first,flags = row
            cls = HASHED[k[0]]
            paid = year_at(h)
            if first is not None:
                shown = year_at(first >> 10)
                kind = KINDS[first % 1024]
                if flags not in (1,2,3): raise Invalid("publication without route")
                route = OWN if flags & 1 else AWAY
            for _,birth,n,s in group:
                year = year_at(birth)
                add(bytype,(cls,),n,s)
                add(hashed,(cls,"no" if first is None else "yes",year),n,s)
                if first is not None:
                    add(exposed,(cls,paid,kind,route,year),n,s)
                    add(routes[cls],route,n,s)
                    add(shown_year,(cls,shown),n,s)
        if next(observed,None) is not None:
            raise Invalid("extra observations after final snapshot key")
    def summed(cells):
        return counts(sum(c["coins"] for c in cells),sum(c["satoshis"] for c in cells))
    totals = summed(bytype.values())
    if totals != counts(meta["coins"],meta["satoshis"]):
        raise Invalid("table totals do not reconcile to snapshot")
    for cls in HASHED:
        if summed([v for k,v in hashed.items() if k[0]==cls]) != bytype[cls,]:
            raise Invalid("hashed-all class totals do not reconcile")
        if summed([v for k,v in exposed.items() if k[0]==cls]) != summed(
                [v for k,v in hashed.items() if k[:2]==(cls,"yes")]):
            raise Invalid("exposed class totals do not reconcile")
    candidates = {k:{"tested":measured[f"{e}_tested"],"prefilter_passed":measured[f"{e}_passed"],
                     "matched":measured[f"{e}_matched"]} for e,k in (("pay","payments"),("show","publications"))}
    for field in ("tested","prefilter_passed","matched"):
        candidates[field] = sum(candidates[k][field] for k in ("payments","publications"))
    summary = {"format_version":FORMAT,"base_hash":meta["base"],"base_height":stats["base_height"],"totals":totals,
               "by_type":{c:bytype[c,] for c in TYPES},"exposed_by_class_and_route":routes,
               "exposed_by_class":{c:summed(routes[c].values()) for c in HASHED},
               "exposed_by_first_shown_year":[dict(script_class=c,year_first_shown=y,**v)
                                              for (c,y),v in sorted(shown_year.items())],
               "distinct_hashed_scripts":meta["distinct_hashed"],"candidates":candidates,
               "scan":{k:measured[k] for k in ("blocks","discarded_frames","transactions","inputs","outputs","records","record_bytes")},
               "parameters":dict(network="mainnet",snapshot_version=2,bitmap_bits=meta["params"]["bitmap_bits"],
                                 reused_file_checkpoints=stats.get("reused_files",0),
                                 **{k:stats[k] for k in ("workers","files","height_mode","xor")}),
               "timing_seconds":{"snapshot":meta["seconds"],"join":stats["join_seconds"],
                                 "header_and_scan":stats["header_and_scan_seconds"],
                                 "worker_cpu_sum":measured["worker_cpu_seconds"],
                                 "worker_wall_sum":measured["worker_wall_seconds"]}}
    with result_directory(dest) as tmp:
        for name,columns in COLUMNS.items():
            with (tmp/(name+".csv")).open("w",newline="",encoding="utf-8") as f:
                writer = csv.writer(f,lineterminator="\n")
                writer.writerow((*columns,"coins","satoshis"))
                rows = tables[name]
                for key in ([(c,) for c in TYPES] if name=="by-type" else sorted(rows)):
                    v=rows[key]
                    writer.writerow((*key,v["coins"],v["satoshis"]))
        save(tmp/"summary.json",summary)
    progress(f"tables: {totals['coins']} coins, {totals['satoshis']} satoshis, {summed(exposed.values())['coins']} exposed hashed coins")
