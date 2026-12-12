"""Core flat-file framing and selection of the ancestry of a supplied base."""
import csv
from typing import NamedTuple

from .snapshot import MAIN
from .wire import Invalid, ZERO, U32, exact, header_from

INDEX_THREADS = 24
GENESIS = bytes.fromhex("000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f")[::-1]


def select_chain(headers, base, genesis=GENESIS):
    path = {}
    current = base
    while current != ZERO:
        if current in path:
            raise Invalid("cycle in block ancestry")
        if current not in headers:
            raise Invalid("missing ancestor or base block; a complete archive is required")
        path[current] = 0
        current = headers[current].prev
    if not path or next(reversed(path)) != genesis:
        raise Invalid("selected ancestry does not reach mainnet genesis")
    for height, h in enumerate(reversed(path)):
        path[h] = height
    return path


def sparse_chain(file, headers, base):
    heights, by_height = {}, {}
    with file.open(encoding="ascii") as f:
        for row in csv.reader(f):
            if len(row) == 1:
                row = row[0].split()
            if row == ["height","hash","time"]:
                continue
            if len(row) != 3:
                raise Invalid("heights file needs height,hash,time")
            height, h, t = int(row[0]), bytes.fromhex(row[1])[::-1], int(row[2])
            if not 0 <= height <= 0x7fffffff or h not in headers or headers[h].time != t:
                raise Invalid("heights file disagrees with block header or has a missing block")
            if h in heights or height in by_height:
                raise Invalid("duplicate height or hash in heights file")
            heights[h], by_height[height] = height, h
    if base not in heights or heights[base] != max(by_height):
        raise Invalid("heights file must end at snapshot base")
    for h,n in heights.items():
        if n-1 in by_height and headers[h].prev != by_height[n-1]:
            raise Invalid("adjacent heights do not link")
        if headers[h].prev in heights and heights[headers[h].prev] != n-1:
            raise Invalid("heights file misnumbers linked blocks")
    return heights


def read_key(folder):
    p = folder/"xor.dat"
    if not p.exists():
        return b""
    key = p.read_bytes()
    if len(key) != 8:
        raise Invalid("xor.dat must contain exactly eight bytes")
    return key if any(key) else b""


def unxor(data, key, pos):
    if not key:
        return data
    phase = pos % len(key)
    cycle = key[phase:] + key[:phase]
    mask = (cycle * ((len(data)+7)//8))[:len(data)]
    return (int.from_bytes(data,"little") ^ int.from_bytes(mask,"little")).to_bytes(len(data),"little")


class Frame(NamedTuple):
    offset: int  # start of payload, not start of magic
    size: int
    hash: bytes


def frames(path, key):
    size = path.stat().st_size
    with path.open("rb") as f:
        while (pos := f.tell()) < size:
            raw = f.read(8)
            prefix = unxor(raw,key,pos)
            if not any(raw) or not any(prefix):
                # Core may preallocate physical zeros. Also allow XORed logical
                # zeros, but never skip a hole or a damaged frame in the middle.
                encoded = bool(any(raw))
                while chunk := f.read(1 << 20):
                    if any(unxor(chunk,key,f.tell()-len(chunk)) if encoded else chunk):
                        raise Invalid(f"{path.name}: nonzero data after flat-file padding")
                return
            if len(prefix) != 8:
                raise Invalid(f"{path.name}: truncated frame")
            if prefix[:4] != MAIN:
                raise Invalid(f"{path.name}: unknown block network magic at offset {pos}")
            n = U32.unpack(prefix[4:])[0]
            if not 81 <= n <= 4_000_000 or pos+8+n > size:
                raise Invalid(f"{path.name}: invalid length or truncated block")
            header = header_from(unxor(exact(f,80),key,pos+8))
            yield Frame(pos+8,n,header.hash), header
            f.seek(pos+8+n)


def index_files(folder, heights_file, base):
    key = read_key(folder)
    files = sorted(folder.glob("blk*.dat"))
    if not files:
        raise Invalid("no blk*.dat files in block directory")
    headers, by_file = {}, {}
    # One small read per block at a new offset: on a network disk that is latency, not processor time, so the
    # files are read by threads (the read releases the interpreter lock). Results are taken in file order, so
    # the index is the same as the serial one. We read 146 headers a second serially on 2026-12-12.
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=INDEX_THREADS) as pool:
        for i,(p,found) in enumerate(zip(files,pool.map(lambda q: list(frames(q,key)),files)),1):
            items = []
            for frame, header in found:
                headers[header.hash] = header
                items.append(frame)
            by_file[p] = items
            if i%100 == 0:
                from .state import progress
                progress(f"headers: {i}/{len(files)} files, {len(headers)} distinct headers")
    heights = sparse_chain(heights_file,headers,base) if heights_file else select_chain(headers,base)
    times = {n:headers[h].time for h,n in heights.items()}
    remaining = heights.copy()
    jobs = {p:[(fr,remaining.pop(fr.hash,None)) for fr in items] for p,items in by_file.items()}
    return jobs, times, key
