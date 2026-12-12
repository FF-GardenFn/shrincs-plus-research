"""One exact, sorted reduction of the bitmap passes per Core flat file."""
import struct
import time
from collections import Counter

from .bitmap import Bitmap
from .chain import unxor
from .scripts import ELSEWHERE, classify, input_facts, output_candidates
from .state import KIND_ID, TAG, identity, new_directory, peak_rss, save
from .wire import Invalid, ZERO, exact, parse_block

# Tagged digest, minimum payment and publication heights, kind:flags,
# two multiplicities (for exact event counters, never used to count coins).
RECORD = {n:struct.Struct(f"<{n+1}sIIHII") for n in (20,32)}
MISSING = 0xffffffff
NO_SHOW = MISSING << 10


class FileFacts:
    def __init__(self, bitmap):
        self.bitmap = bitmap
        self.entries = {}
        self.pay_tested = self.show_tested = self.pay_passed = self.show_passed = 0

    def payment(self, cls, digest, height):
        self.pay_tested += 1
        if self.bitmap.contains(cls,digest):
            self.pay_passed += 1
            key = TAG[cls]+digest
            row = self.entries.get(key)
            if row is None:
                self.entries[key] = [height,NO_SHOW,0,1,0]
            else:
                row[0] = min(height,row[0])
                row[3] += 1

    def publication(self, cls, digest, kind, flags, height):
        self.show_tested += 1
        if self.bitmap.contains(cls,digest):
            self.show_passed += 1
            key = TAG[cls]+digest
            first = (height << 10) | KIND_ID[kind]
            row = self.entries.get(key)
            if row is None:
                self.entries[key] = [MISSING,first,flags,0,1]
            else:
                row[1] = min(first,row[1])
                row[2] |= flags
                row[4] += 1

    def write(self, dest, stats):
        with (dest/"records20").open("wb",buffering=1<<18) as short, (dest/"records32").open("wb",buffering=1<<18) as long:
            for k in sorted(self.entries):
                pay,first,flags,np,ns = self.entries[k]
                n = len(k)-1
                (short if n == 20 else long).write(RECORD[n].pack(
                    k,pay,first >> 10,(first & 1023) << 2 | flags,np,ns))
            stats["record_bytes"] = short.tell()+long.tell()
        stats.update(records=len(self.entries),pay_tested=self.pay_tested,show_tested=self.show_tested,
                     pay_passed=self.pay_passed,show_passed=self.show_passed)


def scan_file(job, *, profile=False):
    file, frames, key, snapshot, bits, dest = job
    cpu, wall = time.process_time(), time.perf_counter()
    stats = Counter()
    with new_directory(dest) as tmp, file.open("rb",buffering=1<<20) as raw, Bitmap(snapshot,bits) as bitmap:
        facts = FileFacts(bitmap)
        for fr,height in frames:
            raw.seek(fr.offset)
            header, txs = parse_block(unxor(exact(raw,fr.size),key,fr.offset))
            if header.hash != fr.hash:
                raise Invalid("block header changed during scan")
            if height is None:
                stats["discarded_frames"] += 1
            else:
                stats["blocks"] += 1
                stats["transactions"] += len(txs)
                # Separate traversals allow optional benchmark timers once per
                # block, not in the per-input or per-output hot path.
                if profile:
                    tested = facts.pay_tested+facts.show_tested
                    passed = facts.pay_passed+facts.show_passed
                    start = time.process_time()
                for tx in txs:
                    stats["outputs"] += len(tx.outputs)
                    for out in tx.outputs:
                        cls, target = classify(out.script)
                        if cls in TAG:
                            facts.payment(cls,target,height)
                        elif cls in ("p2pk","multisig"):
                            for c,d,k in output_candidates(out.script,cls,target):
                                facts.publication(c,d,k,ELSEWHERE,height)
                if profile:
                    now = time.process_time()
                    stats["output_cpu_seconds"] += now-start
                    after = facts.pay_tested+facts.show_tested
                    hits = facts.pay_passed+facts.show_passed
                    stats["output_probes"] += after-tested
                    stats["output_passes"] += hits-passed
                    start = time.process_time()
                for tx in txs:
                    stats["inputs"] += len(tx.inputs)
                    for vin in tx.inputs:
                        if vin.prev == ZERO and vin.index == 0xffffffff:
                            continue
                        for (c,d,k),flags in input_facts(vin.script,vin.witness).items():
                            facts.publication(c,d,k,flags,height)
                if profile:
                    stats["input_cpu_seconds"] += time.process_time()-start
                    stats["input_probes"] += facts.pay_tested+facts.show_tested-after
                    stats["input_passes"] += facts.pay_passed+facts.show_passed-hits
            del txs
        facts.write(tmp,stats)
        stats["worker_cpu_seconds"] = time.process_time()-cpu
        stats["worker_wall_seconds"] = time.perf_counter()-wall
        stats["worker_peak_rss_bytes"] = peak_rss()
        save(tmp/"job.json",identity(file))
        save(tmp/"stats.json",dict(stats))
    return dict(stats)
