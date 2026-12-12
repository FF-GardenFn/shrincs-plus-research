"""Join successive ranges of exact snapshot keys. No historical event index or merged spool."""
from collections import Counter
from contextlib import closing
from datetime import datetime, timezone
from itertools import islice

from .state import KINDS, attach, database, load, progress
from .wire import Invalid
from .worker import MISSING, NO_SHOW, RECORD

TILE = 65_536
READ_ROWS = 8192
BUFFER_BUDGET = 1 << 30  # Shared across all streams; larger slabs mean fewer network seeks.


def records(path, n, slab=READ_ROWS):
    fmt = RECORD[n]
    offset, prev = 0, b""
    while True:
        # Keep a small read-ahead per checkpoint, but no permanent descriptor.
        # Reopen only at the next contiguous slab, even across tile boundaries.
        with path.open("rb",buffering=0) as f:
            f.seek(offset)
            buf = f.read(fmt.size*slab)
        if not buf: return
        if len(buf)%fmt.size:
            raise Invalid("truncated checkpoint record")
        offset += len(buf)
        for row in fmt.iter_unpack(buf):
            k,p,h,info,np,ns = row
            if k <= prev:
                raise Invalid("checkpoint keys are not strictly sorted")
            if (not (k[0] < 3 if n==20 else k[0]==3) or
                (p!=MISSING) != bool(np) or (h!=MISSING) != bool(ns) or
                bool(info&3) != bool(ns) or not (np or ns) or
                (not ns and info) or (ns and not 0 < info >> 2 < len(KINDS))):
                raise Invalid("invalid checkpoint facts")
            prev = k
            yield row


def targets(db,times,n):
    lo, hi = (0,3) if n == 20 else (3,4)
    prev = None
    for k,h in db.execute("SELECT k,h FROM snap.coin WHERE k>=? AND k<? ORDER BY k,h",
                          (bytes([lo]),bytes([hi]))):
        if h not in times:
            raise Invalid("missing creation header for a snapshot coin")
        if k != prev:
            yield k,[h,MISSING,NO_SHOW,0]
            prev = k


def combine(row, pay, first, flags):
    row[1] = min(row[1],pay)
    row[2] = min(row[2],first)
    row[3] |= flags


def exact_join(parts, snap, dest, times, stats):
    # A retried checkpoint is one file job, including for diagnostic counters.
    # A freshly regenerated copy in another directory has the same job ID.
    jobs = {}
    for p in parts:
        jobs.setdefault(tuple(load(p/"job.json")),p)
    parts = list(jobs.values())
    matches = Counter()
    pays = shows = nrecords = nbytes = paid_hits = show_hits = 0
    with closing(database(dest/"result.db",build=True)) as db:
        attach(db,snap/"coins.db","snap")
        db.executescript("""
        CREATE TABLE observed(k BLOB PRIMARY KEY,h INTEGER,first INTEGER,flags INTEGER) WITHOUT ROWID;
        CREATE TABLE times(h INTEGER PRIMARY KEY,t INTEGER,year INTEGER);""")
        db.executemany("INSERT INTO times VALUES(?,?,?)",
                       ((h,t,datetime.fromtimestamp(t,timezone.utc).year) for h,t in times.items()))
        if any(h not in times for (h,) in db.execute("SELECT h FROM snap.other")):
            raise Invalid("missing creation header for a snapshot coin")
        for n in RECORD:
            slab = min(READ_ROWS,max(1,BUFFER_BUDGET//(RECORD[n].size*max(1,len(parts)))))
            streams = [records(p/f"records{n}",n,slab) for p in parts]
            heads = [next(stream,None) for stream in streams]
            keys = targets(db,times,n)
            while True:
                tile = dict(islice(keys,TILE))
                # The last, empty tile drains any false positives above the
                # last snapshot key. These still count toward the worker checks.
                end = next(reversed(tile)) if tile else None
                for i,stream in enumerate(streams):
                    item = heads[i]
                    while item is not None and (end is None or item[0] <= end):
                        key,p,h,info,np,ns = item
                        pays += np
                        shows += ns
                        nrecords += 1
                        nbytes += RECORD[n].size
                        row = tile.get(key)
                        if row is not None:
                            paid_hits += np
                            show_hits += ns
                            combine(row,p,(h << 10) | (info >> 2),info & 3)
                        item = next(stream,None)
                    heads[i] = item
                if not tile: break
                def checked_rows():
                    for k,(birth,p,first,flags) in tile.items():
                        if p > birth or p not in times:
                            raise Invalid("missing payment or header for a snapshot coin")
                        if flags and first >> 10 not in times:
                            raise Invalid("missing first-publication header")
                        yield k,p,first if flags else None,flags
                db.executemany("INSERT INTO observed VALUES(?,?,?,?)",checked_rows())
        if (nrecords != stats["records"] or nbytes != stats["record_bytes"] or
                pays != stats["pay_passed"] or shows != stats["show_passed"]):
            raise Invalid("checkpoint counts disagree with worker counters")
        db.commit()
    matches.update(pay=paid_hits,show=show_hits)
    progress(f"join: {nrecords} per-file records, {matches['pay']} payment and {matches['show']} publication matches")
    return matches
