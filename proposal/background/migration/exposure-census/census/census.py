#!/usr/bin/env python3
"""Entry point supports python -I without installing a package."""
import argparse
import fcntl
import os
import sqlite3
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
from btcensus.report import write_tables
from btcensus.scan import scan
from btcensus.scripts import require_ripemd
from btcensus.state import make_snapshot
from btcensus.wire import Invalid


def main():
    require_ripemd()
    parser = argparse.ArgumentParser(description="Census of published preimages in a mainnet UTXO snapshot")
    commands = parser.add_subparsers(dest="step",required=True)
    snap = commands.add_parser("snapshot",help="read the snapshot and index target scripts")
    snap.add_argument("--snapshot",required=True,type=Path)
    snap.add_argument("--bitmap-bits",type=int,default=34,metavar="B",
                      help="use the leading B hash bits (3..36; default 34, zero words omitted)")
    chain = commands.add_parser("scan",help="scan the archive and join exact matches")
    chain.add_argument("--blocks",type=Path,required=True,help="directory containing blk*.dat")
    chain.add_argument("--workers",type=int,default=min(os.cpu_count() or 1,8))
    chain.add_argument("--pilot",type=int,metavar="N",help="sample N evenly spaced files; checkpoint without joining")
    chain.add_argument("--parts-dir",type=Path,help="optional parent directory for per-file checkpoints")
    chain.add_argument("--heights",type=Path,help="explicit sparse height,hash,time file for tests")
    tables = commands.add_parser("tables",help="write four CSV tables and summary.json")
    tables.add_argument("--out",type=Path,required=True,help="new directory for aggregate results")
    for p in (snap,chain,tables):
        p.add_argument("--work",required=True,type=Path,help="private reusable working directory")
    args = parser.parse_args()
    os.umask(0o077)
    work = args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    # Keep SQLite's external sort files with the private disk state.
    os.environ["SQLITE_TMPDIR"] = str(work)
    with (work/".lock").open("a+b") as lock:
        try:
            fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError as e:
            raise Invalid("another stage is using this work directory") from e
        if args.step=="snapshot":
            make_snapshot(args.snapshot,work,args.bitmap_bits)
        elif args.step=="scan":
            scan(args.blocks,args.heights,work,args.workers,args.pilot,args.parts_dir)
        else:
            write_tables(work,args.out)


if __name__ == "__main__":
    try:
        main()
    except (ValueError,OSError,sqlite3.Error) as e:
        sys.exit(f"census: {e}")
