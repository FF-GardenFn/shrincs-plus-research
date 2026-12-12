"""Offline scale measurement. Each measured stage runs in a fresh Python process."""
import argparse
import hashlib
import json
import os
import platform
import shutil
import sqlite3
import struct
import subprocess
import sys
import tempfile
import time
from collections import Counter
from contextlib import ExitStack, closing
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from btcensus.chain import frames, index_files
from btcensus.join import exact_join
from btcensus.report import write_tables
from btcensus.scripts import h160
from btcensus.sortcoins import FAN_IN, ROW, merged
from btcensus.state import KIND_ID, attach, database, load, make_snapshot, peak_rss, save
from btcensus.worker import FileFacts, MISSING, RECORD, scan_file
from tests.fixture import MAGIC, build, compact, compressed_sats, compressed_script, vi
from tests.test_linked import double, frame, genesis, mint, tx, vector
from tests.truth import MANIFEST

LIMIT = 1_500_000_000
BITS = 34
GROUP = 32
SHARDS = 16
HEADERS = 1_000_000
AMOUNTS = 2_000_000


def total_sats(n):
    cycles, last = divmod(n,AMOUNTS)
    return (cycles*AMOUNTS*(AMOUNTS+1) + last*(last+1))//2


def material(i):
    key = b"\x02"+hashlib.sha256(struct.pack("<Q",i)).digest()
    typ = i % 16
    if typ == 0:
        redeem = vector(key)+b"\xac"
        script = b"\0\x20"+hashlib.sha256(redeem).digest()
    else:
        digest = h160(key)
        redeem = b"\0\x14"+digest
        if typ <= 2: script = b"\xa9\x14"+h160(redeem)+b"\x87"
        elif typ <= 6: script = redeem
        else: script = b"\x76\xa9\x14"+digest+b"\x88\xac"
    return key,redeem,script


def source(root,n):
    path=root/"coins.dat"
    with path.open("wb",buffering=1<<20) as f:
        f.write(b"utxo\xff\x02\0"+MAGIC+b"B"*32+struct.pack("<Q",n))
        for start in range(0,n,GROUP):
            size=min(GROUP,n-start)
            f.write(start.to_bytes(32,"big")+compact(size))
            # Outputs of a transaction share a height, not necessarily near
            # the heights of adjacent transactions in snapshot order.
            code = vi(2*((start//GROUP*8191) % min(n,HEADERS)))
            for j in range(size):
                i=start+j
                f.write(bytes([j])+code+vi(compressed_sats(i%AMOUNTS+1))+compressed_script(material(i)[2]))
    return {"input_bytes":path.stat().st_size,"coins":n}


def snapshot(root,n):
    work=root/"work"
    make_snapshot(root/"coins.dat",work,BITS)
    snap=work/"snapshot"
    meta=load(snap/"meta.json")
    assert meta["distinct_hashed"]==meta["coins"]==n and meta["satoshis"]==total_sats(n)
    (root/"coins.dat").unlink()
    return {"seconds":meta["seconds"],"coins":n,"coins_per_second":n/meta["seconds"],
            "database_bytes":(snap/"coins.db").stat().st_size,
            "bitmap_bytes":sum(p.stat().st_size for p in snap.glob("prefix.*"))}


def extra_merge(root,n):
    # Five million coins fit in ten default sort runs. The full snapshot has
    # more than 32, so separately time one extra merge level at maximum fan-in.
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        paths=[]
        for shard in range(FAN_IN):
            path=Path(tmp)/f"run-{shard}"
            paths.append(path)
            with path.open("wb",buffering=1<<20) as f:
                for i in range(shard,n,FAN_IN):
                    f.write(ROW.pack(b"\0"+i.to_bytes(4,"big")+bytes(16),i % HEADERS,i+1))
        start=time.perf_counter()
        result=Path(tmp)/"merged"
        with result.open("wb",buffering=1<<20) as f:
            f.writelines(merged(paths))
        elapsed=time.perf_counter()-start
        assert result.stat().st_size==ROW.size*n
    return {"rows":n,"fan_in":FAN_IN,"seconds":elapsed,"rows_per_second":n/elapsed,
            "bytes_read_and_written":2*ROW.size*n}


def archives(root,n):
    build(root/"fixture")
    file=root/"synthetic.dat"
    # Near-Core-size file. Two inputs and two outputs per transaction.
    # Half of the opportunities refer to the target set; half of those cycle
    # through a small hot pool. Others probe new keys outside the set.
    goal=min(128 << 20,max(512 << 10,n*32))
    with file.open("wb",buffering=1<<20) as f:
        j=0
        while f.tell()<goal:
            group=[mint(struct.pack("<I",j),[b"\x51"])]
            for _ in range(1024):
                ins,outs=[],[]
                for v in range(2):
                    q=j*2+v
                    def choose(q):
                        # The choice of hit/miss is independent of the 16 script classes.
                        mode=(q//16)%4
                        index=(q*65537)%n if mode<3 else q%min(n,1024)
                        return n+q if mode<2 else index
                    idx=choose(q)
                    key,redeem,script=material(idx)
                    typ=idx%16
                    sig=b"s"*71
                    if typ==0: sigscript,wit=b"",(sig,redeem)
                    elif typ<=2: sigscript,wit=vector(redeem),(sig,key)
                    elif typ<=6: sigscript,wit=b"",(sig,key)
                    else: sigscript,wit=vector(sig)+vector(key),()
                    ins.append((q.to_bytes(32,"big"),0,sigscript,wit))
                    outs.append((1,material(choose(q+72001))[2]))
                group.append(tx(ins,outs))
                j+=1
            _,data=frame(b"F"*32,1293840000,j,group)
            f.write(data)
    return {"block_file_bytes":file.stat().st_size}


def worker(root,n,real):
    snap=root/"work/snapshot"
    if real:
        folder=root/"fixture/xor"
        jobs,_,key=index_files(folder,root/"fixture/heights.csv",bytes.fromhex(MANIFEST[-1]["hash"])[::-1])
    else:
        p=root/"synthetic.dat"; key=b""
        jobs={p:[(f,i) for i,(f,h) in enumerate(frames(p,key))]}
    counts=Counter(); per_file=[]
    for i,(p,fr) in enumerate(jobs.items()):
        part=root/"worker-part"
        stats=scan_file((p,fr,key,snap,BITS,part),profile=True)
        per_file.append(stats)
        counts.update(stats)
        shutil.rmtree(part)
    if real: shutil.rmtree(root/"fixture")
    else: (root/"synthetic.dat").unlink()
    counts.pop("worker_peak_rss_bytes")
    wall=counts["worker_wall_seconds"]
    return {"files":len(jobs),"counts":dict(counts),"file_measurements":per_file,
            "wall_rates":{k:counts[k]/wall for k in ("inputs","outputs","transactions")},
            "phase_cpu_rates":{k:counts[k]/counts[k[:-1]+"_cpu_seconds"] for k in ("inputs","outputs")}}


def prepare(root,n):
    parts=root/"parts";parts.mkdir()
    stats=Counter()
    with ExitStack() as opened, closing(database(root/"work/snapshot/coins.db")) as db:
        writers={}
        for i in range(SHARDS*4):
            p=parts/f"{i:03d}";p.mkdir()
            save(p/"job.json",[f"synthetic-{i}",0,0])
            for width in RECORD:
                writers[i,width]=opened.enter_context((p/f"records{width}").open("wb",buffering=65536))
        for k,h in db.execute("SELECT k,h FROM coin ORDER BY k,h"):
            width=len(k)-1; pack=RECORD[width].pack
            shard=k[-1]%SHARDS
            kind=KIND_ID[("compressed","compressed","wrapped-p2wpkh","other")[k[0]]]<<2
            writers[shard,width].write(pack(k,h//2,MISSING,0,2,0))
            writers[SHARDS+shard,width].write(pack(k,MISSING,h,kind|2,0,1))
            writers[2*SHARDS+shard,width].write(pack(k,h,h//3,kind|1,1,2))
            # Same 34-bit position and class, different full digest. Like all
            # other entries, the join must verify order and exact membership.
            bad=k[:-1]+bytes([k[-1]^128])
            writers[3*SHARDS+shard,width].write(pack(bad,0,MISSING,0,1,0))
        size=sum(w.tell() for w in writers.values())
    stats.update(records=4*n,record_bytes=size,pay_passed=4*n,show_passed=3*n,pay_tested=4*n,show_tested=3*n)
    save(root/"join-counts.json",dict(stats))
    return {"records":4*n,"checkpoint_bytes":size,"files":4*SHARDS}


def join(root,n):
    baseline=peak_rss()
    snap=root/"work/snapshot"; dest=root/"work/scan"; dest.mkdir()
    stats=Counter(load(root/"join-counts.json"));parts=sorted((root/"parts").iterdir())
    times={h:1231006505+600*h for h in range(min(HEADERS,n))}
    t=time.perf_counter()
    hits=exact_join(parts,snap,dest,times,stats)
    elapsed=time.perf_counter()-t
    assert hits["pay"]==hits["show"]==3*n
    for k in ("pay","show"): stats[k+"_matched"]=hits[k]
    save(dest/"stats.json",dict(counts=dict(stats),base_height=max(times),xor=False,workers=1,height_mode="linked",
                                files=len(parts),header_and_scan_seconds=0,join_seconds=elapsed))
    # Don't include a second SQLite connection used for verification in join RSS.
    join_rss=peak_rss()
    with closing(database(dest/"result.db")) as db:
        attach(db,snap/"coins.db","snap")
        check = """SELECT count(*) FROM snap.coin c CROSS JOIN observed o ON c.k=o.k
                   WHERE o.h=c.h/2 AND (o.first >> 10)=c.h/3 AND o.flags=3"""
        assert db.execute(check).fetchone()==(n,)
    return {"seconds":elapsed,"records":4*n,"records_per_second":4*n/elapsed,"matching_records":3*n,
            "headers":len(times),"join_peak_rss_bytes":join_rss,
            "payment_matches":hits["pay"],"publication_matches":hits["show"],"baseline_rss_bytes":baseline,
            "database_bytes":(dest/"result.db").stat().st_size}


def tables(root,n):
    start=time.perf_counter()
    write_tables(root/"work",root/"tables")
    elapsed=time.perf_counter()-start
    s=load(root/"tables/summary.json")
    assert s["totals"]=={"coins":n,"satoshis":total_sats(n)}
    assert sum(v["coins"] for v in s["exposed_by_class"].values())==n
    return {"seconds":elapsed,"coin_groups":n,"satoshis":total_sats(n),"groups_per_second":n/elapsed}


def headers(root,n):
    # Header-index RSS, independent of the worker. Only the framing and headers
    # are read; these synthetic descendants are not used as valid transactions.
    count=min(HEADERS,n)
    folder=root/"headers";folder.mkdir()
    base,data=genesis()
    for start in range(0,count,170):
        with (folder/f"blk{start//170:05d}.dat").open("wb") as f:
            if start == 0: f.write(data)
            for i in range(max(start,1),min(start+170,count)):
                head=b"\1\0\0\0"+base+b"H"*32+struct.pack("<III",1262304000,0,i)
                base=double(head)
                f.write(MAGIC+struct.pack("<I",81)+head+b"\0")
    baseline=peak_rss()
    start=time.perf_counter()
    jobs,times,key=index_files(folder,None,base)
    seconds=time.perf_counter()-start
    assert len(times)==count==sum(len(x) for x in jobs.values())
    shutil.rmtree(folder)
    return {"headers":count,"files":len(jobs),"seconds":seconds,"baseline_rss_bytes":baseline}


def aggregation(root,n):
    # Isolate private dictionary + sort memory from the shared mapped bitmap.
    # Real worker measurements above include parsing, filtering and sorting.
    class Pass:
        def contains(self,cls,k): return True
    facts=FileFacts(Pass())
    count=min(1_000_000,n)
    base=peak_rss()
    for i in range(count):
        k=hashlib.sha256(struct.pack("<Q",i)).digest()[:20]
        h=i % HEADERS
        facts.payment("p2pkh",k,h)
        facts.publication("p2pkh",k,"compressed",1,h)
    stats=Counter()
    facts.write(root,stats)
    assert stats["records"]==count
    for width in RECORD: (root/f"records{width}").unlink()
    return {"distinct_in_file":count,"record_bytes":stats["record_bytes"],"baseline_rss_bytes":base,
            "private_growth_bytes_per_key":(peak_rss()-base)/count}


PHASES={"source":source,"snapshot":snapshot,"extra_merge":extra_merge,"archives":archives,"worker_real":lambda r,n:worker(r,n,True),
        "worker_synthetic":lambda r,n:worker(r,n,False),"aggregation":aggregation,
        "prepare":prepare,"join":join,"tables":tables,"headers":headers}


def usage(root):
    logical=allocated=0
    for base,dirs,names in os.walk(root):
        for name in names:
            try: st=os.stat(os.path.join(base,name))
            except FileNotFoundError: continue
            logical+=st.st_size
            allocated+=st.st_blocks*512
    return logical,allocated


def measure_phase(phase,root,n):
    cmd=[sys.executable,"-I","-B",str(Path(__file__).resolve()),"--phase",phase,"--targets",str(n),"--root",str(root)]
    maximum=[0,0]
    with subprocess.Popen(cmd) as child:
        try:
            while True:
                maximum=list(map(max,maximum,usage(root)))
                if max(maximum)>LIMIT: raise RuntimeError("benchmark disk cap exceeded")
                if child.poll() is not None: break
                time.sleep(0.10)
        except BaseException:
            child.kill();raise
        if child.returncode: raise SystemExit(f"{phase} exited {child.returncode}")
    result=load(root/"measurement.json")
    result.update(peak_logical_bytes=maximum[0],peak_allocated_bytes=maximum[1])
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report",type=Path)
    parser.add_argument("--targets",type=int,default=5_000_000)
    parser.add_argument("--phase",choices=PHASES,help=argparse.SUPPRESS)
    parser.add_argument("--root",type=Path,help=argparse.SUPPRESS)
    args=parser.parse_args()
    if not 1 <= args.targets <= 5_000_000: parser.error("targets must be 1..5000000")
    if args.phase:
        os.environ["SQLITE_TMPDIR"]=str(args.root)
        before=peak_rss()
        result=PHASES[args.phase](args.root,args.targets)
        result.update(peak_rss_bytes=peak_rss(),initial_rss_bytes=before)
        save(args.root/"measurement.json",result)
        return
    if args.report is None: parser.error("--report is required")
    scratch=ROOT.parent/".test-scratch";scratch.mkdir(exist_ok=True)
    report={"python":platform.python_version(),"sqlite":sqlite3.sqlite_version,"system":platform.system(),
            "machine":platform.machine(),"cpus":os.cpu_count(),"targets":args.targets,"bitmap_bits":BITS}
    with tempfile.TemporaryDirectory(dir=scratch) as td:
        root=Path(td)
        for phase in PHASES:
            if phase=="tables": shutil.rmtree(root/"parts")  # As in a completed scan.
            report[phase]=result=measure_phase(phase,root,args.targets)
            print(phase,json.dumps({k:v for k,v in result.items() if k not in ("counts","file_measurements")}),flush=True)
        report["peak_work_bytes"]=max(max(report[p]["peak_logical_bytes"],report[p]["peak_allocated_bytes"]) for p in PHASES)
    save(args.report,report)


if __name__=="__main__": main()
