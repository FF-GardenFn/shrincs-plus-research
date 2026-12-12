"""External sort for snapshot coins. Each run orders the full class/key, then creation height."""
import heapq
import struct
from contextlib import ExitStack

from .scripts import key_kind

ROW = struct.Struct(">33sIQ")  # padded tagged key, unsigned height and satoshis
CHUNK = 512_000
FAN_IN = 32
KEY_KINDS = ("","compressed","hybrid","uncompressed")


def merged(paths):
    with ExitStack() as stack:
        def records(path):
            f = stack.enter_context(path.open("rb",buffering=128<<10))
            return iter(lambda: f.read(ROW.size),b"")
        yield from heapq.merge(*(records(path) for path in paths))


def sorted_coins(source, folder, tag, types):
    class_tag = {c:4+i for i,c in enumerate(sorted(types))}
    chunk, runs = [], []
    serial = 0
    def write(rows):
        nonlocal serial
        serial += 1
        path = folder/f"run-{serial}"
        with path.open("wb",buffering=1<<20) as f:
            f.writelines(rows)
        return path
    for c in source:
        if c.cls in tag:
            k = tag[c.cls] + c.key
        else:
            # Non-hashed coins also load in primary key order. No script or
            # public key is needed in the non-hashed table.
            cb = int(c.cls == "p2pk" and c.coinbase)
            kind = KEY_KINDS.index(key_kind(c.key)) if c.cls == "p2pk" else 0
            k = bytes([class_tag[c.cls],cb,kind])
        chunk.append(ROW.pack(k,c.height,c.amount))
        if len(chunk) == CHUNK:
            chunk.sort()
            runs.append(write(chunk))
            chunk.clear()
    if chunk:
        chunk.sort()
        runs.append(write(chunk))
        chunk.clear()
    while len(runs) > FAN_IN:
        next_runs = []
        for i in range(0,len(runs),FAN_IN):
            group = runs[i:i+FAN_IN]
            if len(group) == 1:
                next_runs.extend(group)
                continue
            next_runs.append(write(merged(group)))
            for path in group: path.unlink()
        runs = next_runs
    yield from merged(runs)


def load_coins(db, rows, types):
    classes = sorted(types)
    previous = None
    n = sats = distinct = 0
    last_key = None
    hashed, other = [], []
    def flush():
        db.executemany("INSERT INTO coin VALUES(?,?,?,?)",hashed)
        db.executemany("INSERT INTO other VALUES(?,?,?,?,?,?)",other)
        hashed.clear()
        other.clear()
    def emit():
        nonlocal last_key, distinct
        k,h = previous
        tag = k[0]
        if tag < 4:
            key = k if tag == 3 else k[:21]
            hashed.append((key,h,n,sats))
            if key != last_key:
                distinct += 1
                last_key = key
        else:
            other.append((classes[tag-4],k[1],KEY_KINDS[k[2]],h,n,sats))
        if len(hashed)+len(other) >= 8192:
            flush()
    for raw in rows:
        k,h,amount = ROW.unpack(raw)
        group = k,h
        if group != previous:
            if previous is not None: emit()
            previous,n,sats = group,0,0
        n += 1
        sats += amount
    if previous is not None: emit()
    flush()
    return distinct
