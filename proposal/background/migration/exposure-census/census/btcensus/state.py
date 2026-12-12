"""Disk state shared by the three stages; no identifier-bearing result files."""
import json
import os
import resource
import sqlite3
import sys
import tempfile
import time
from contextlib import contextmanager, closing
from pathlib import Path

from .bitmap import sorted_positions, write_bitmap
from .sortcoins import load_coins, sorted_coins
from .snapshot import MAX_MONEY, coins, read_header
from .wire import Invalid

HASHED = ("p2pkh","p2wpkh","p2sh","p2wsh")
TYPES = ("p2wpkh","p2pkh","p2sh","p2wsh","p2pk","p2tr","nonstandard","multisig","witness_unknown","p2a")
TAG = {cls:bytes([i]) for i,cls in enumerate(HASHED)}
KINDS = ("", "compressed","uncompressed","hybrid","wrapped-p2wpkh","wrapped-p2wsh","other",
         *(f"multisig-{m}-of-{n}-{flag}" for n in range(1,21) for m in range(1,n+1)
           for flag in ("all-compressed","not-all-compressed")))
KIND_ID = {v:i for i,v in enumerate(KINDS)}
OWN = "its own script was spent before"
AWAY = "the key was shown elsewhere"
FORMAT = 2


def peak_rss():
    n = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return n if sys.platform == "darwin" else n*1024


def progress(msg):
    print(msg,file=sys.stderr,flush=True)


def load(p):
    return json.loads(p.read_bytes())


def save(p, obj):
    p.write_text(json.dumps(obj,indent=2,sort_keys=True,allow_nan=False)+"\n",encoding="utf-8")


def identity(p):
    st = p.stat()
    return [str(p.resolve()),st.st_size,st.st_mtime_ns]


@contextmanager
def new_directory(dest):
    if dest.exists():
        raise Invalid(f"destination already exists: {dest}")
    dest.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="."+dest.name+"-",dir=dest.parent) as tmp:
        yield Path(tmp)
        os.rename(tmp,dest)


def database(path, *, build=False):
    uri = path.resolve().as_uri() + ("?mode=rwc" if build else "?mode=ro&immutable=1")
    db = sqlite3.connect(uri,uri=True)
    db.execute("PRAGMA cache_size=-131072")
    db.execute("PRAGMA temp_store=FILE")
    if build:
        # Only for unpublished rebuildable databases; rename after close.
        db.execute("PRAGMA journal_mode=OFF")
        db.execute("PRAGMA synchronous=OFF")
    return db


def attach(db,path,alias):
    assert alias in ("snap","obs","aux")
    db.execute(f"ATTACH DATABASE ? AS {alias}",(path.resolve().as_uri()+"?mode=ro&immutable=1",))
    db.execute(f"PRAGMA {alias}.cache_size=-131072")


def make_snapshot(source, work, bits):
    dest = work/"snapshot"
    if not 3 <= bits <= 36:
        raise Invalid("bitmap bits must be in 3..36")
    params = {"source":identity(source),"bitmap_bits":bits,"format":FORMAT}
    if dest.exists():
        if load(dest/"meta.json")["params"] != params:
            raise Invalid("snapshot state is for different inputs or parameters; use a fresh work directory")
        progress("snapshot already complete")
        return
    start = time.perf_counter()
    with new_directory(dest) as tmp, source.open("rb",buffering=1<<20) as f:
        meta = read_header(f)
        total = amount = 0
        def checked():
            nonlocal total, amount
            for c in coins(f,meta):
                total += 1
                amount += c.amount
                yield c
                if total % 1_000_000 == 0: progress(f"snapshot: {total}/{meta.count} coins read")
            if total != meta.count or amount > MAX_MONEY:
                raise Invalid("snapshot count or total amount disagrees with money range")
        with closing(database(tmp/"coins.db",build=True)) as db:
            db.executescript("""
            CREATE TABLE coin(k BLOB, h INTEGER, n INTEGER, sats INTEGER, PRIMARY KEY(k,h)) WITHOUT ROWID;
            CREATE TABLE other(cls TEXT,cb INTEGER,kind TEXT,h INTEGER,n INTEGER,sats INTEGER,
                               PRIMARY KEY(cls,cb,kind,h)) WITHOUT ROWID;""")
            with tempfile.TemporaryDirectory(dir=tmp,prefix="sort-") as runs:
                distinct = load_coins(db,sorted_coins(checked(),Path(runs),TAG,TYPES),TYPES)
            db.commit()
            write_bitmap(tmp,bits,sorted_positions(db,bits))
        if identity(source) != params["source"]:
            raise Invalid("snapshot changed while reading")
        elapsed = time.perf_counter()-start
        save(tmp/"meta.json",{"params":params,"base":meta.base[::-1].hex(),"coins":total,
                              "satoshis":amount,"distinct_hashed":distinct,"seconds":elapsed,"peak_rss_bytes":peak_rss()})
    progress(f"snapshot: {total} coins, {distinct} distinct hashed scripts, {amount} satoshis")
