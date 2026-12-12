"""Position, reduction, restart and scale invariants that need more than fixture totals."""
import hashlib
import sqlite3
import tempfile
import unittest
from collections import Counter
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

from btcensus.bitmap import Bitmap, bitpos, write_bitmap
from btcensus.chain import index_files
from btcensus.join import combine, exact_join, records
from btcensus.scan import pilot_indices
from btcensus.scripts import ELSEWHERE, OWN_SHAPE, input_facts
from btcensus.snapshot import Coin
from btcensus.sortcoins import ROW, sorted_coins
from btcensus.state import HASHED, KIND_ID, TAG, TYPES, load, make_snapshot
from btcensus.worker import FileFacts, RECORD, scan_file
from btcensus.wire import Invalid
from .fixture import build
from .test_formats import X, Y, ODD_Y
from .test_linked import make_linked, vector
from .test_pipeline import cli
from .truth import h160


class Positions(unittest.TestCase):
    def test_second_push_and_witness_items(self):
        a,b,c = (bytes([2])+bytes([x])*32 for x in range(3))
        script = vector(a)+vector(b)+vector(c)
        facts = input_facts(script,())
        for key,flag in [(a,ELSEWHERE),(b,ELSEWHERE),(c,OWN_SHAPE)]:
            self.assertEqual(facts["p2pkh",h160(key),"compressed"],flag)
        witness = input_facts(b"", (a,b,c))
        for key in (a,b,c):
            self.assertEqual(witness["p2wpkh",h160(key),"compressed"],ELSEWHERE)
        both = input_facts(vector(a)+vector(a),())
        self.assertEqual(both["p2pkh",h160(a),"compressed"],OWN_SHAPE|ELSEWHERE)

    def test_non_multisig_and_reencoding(self):
        for y in (Y,ODD_Y):
            parity = y[-1]%2
            raw,hybrid,compressed = b"\x04"+X+y,bytes([6+parity])+X+y,bytes([2+parity])+X
            for given in (raw,hybrid):
                script = b"\x75"+vector(given)+b"\xac"
                for sig,wit,own in [(vector(script),(),"p2sh"),(b"",(script,),"p2wsh")]:
                    facts = input_facts(sig,wit)
                    self.assertEqual({c for (c,_,_),f in facts.items() if f & OWN_SHAPE},{own})
                    for form,kind in [(raw,"uncompressed"),(hybrid,"hybrid"),(compressed,"compressed")]:
                        self.assertEqual(facts["p2pkh",h160(form),kind],ELSEWHERE)
                direct = input_facts(b"",(b"sig",given))
                self.assertEqual(direct["p2wpkh",h160(compressed),"compressed"],ELSEWHERE)
            self.assertNotIn(("p2wpkh",h160(raw),"uncompressed"),input_facts(b"",(b"s",compressed)))

    def test_wrapped_is_own_only_if_actually_pushed(self):
        key = b"\x02"+X
        prog = b"\0\x14"+h160(key)
        alias = "p2sh",h160(prog),"wrapped-p2wpkh"
        self.assertEqual(input_facts(b"",(b"sig",key))[alias],ELSEWHERE)
        nested = input_facts(vector(prog),(b"sig",key))
        self.assertEqual(nested[alias],OWN_SHAPE|ELSEWHERE)
        self.assertEqual(nested["p2wpkh",h160(key),"compressed"],ELSEWHERE)

    def test_hash_each_preimage_once_in_input(self):
        key = b"\x04"+X+Y
        witness_script = vector(key)*2+b"\xac"
        sha,ripe = hashlib.sha256,hashlib.new
        with patch("hashlib.sha256",wraps=sha) as a, patch("hashlib.new",wraps=ripe) as b:
            input_facts(vector(key)+vector(witness_script),(key,key,witness_script))
        for mock in (a,b):
            values = [c.args[-1] for c in mock.call_args_list]
            self.assertGreater(len(values),1)
            self.assertEqual(len(values),len(set(values)))


class Storage(unittest.TestCase):
    def test_bitmap_fifth_byte(self):
        values = [bytes.fromhex(s)+bytes(15) for s in ("fedcba9870","fedcba9890","0000000000","123456789a")]
        for bits in (3,12,34,35,36):
            with self.subTest(bits=bits), tempfile.TemporaryDirectory() as td:
                root = Path(td)
                expected = [int.from_bytes(v,"big") >> (160-bits) for v in values]
                self.assertEqual([bitpos("p2pkh",v,bits) for v in values],expected)
                write_bitmap(root,bits,sorted(expected))
                with Bitmap(root,bits) as m:
                    for k in values: self.assertTrue(m.contains("p2pkh",k))
                    for k in (b"\x40"*20,b"\xe0"*20):
                        self.assertEqual(bool(m.contains("p2pkh",k)),bitpos("p2pkh",k,bits) in expected)

    def test_sorted_checkpoint_minima_and_replay(self):
        class All:
            def contains(self,*args): return True
        keys = [bytes([n])*20 for n in (3,1,4,2)]
        facts = FileFacts(All())
        for key in keys:
            for h in (11,3,19):
                facts.payment("p2sh",key,h)
                facts.publication("p2sh",key,"other" if h!=3 else "wrapped-p2wpkh",1 if h==19 else 2,h)
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)
            stats=Counter()
            facts.write(p,stats)
            self.assertEqual(stats["records"],4)
            items = list(records(p/"records20",20))
            self.assertEqual(items,[(TAG["p2sh"]+k,3,3,KIND_ID["wrapped-p2wpkh"]*4+3,3,3) for k in sorted(keys)])
            raw = (p/"records20").read_bytes()
            width = RECORD[20].size
            (p/"records20").write_bytes(raw[width:2*width]+raw[:width]+raw[2*width:])
            with self.assertRaisesRegex(Invalid,"sorted"): list(records(p/"records20",20))
        # Reduction itself is idempotent even when a whole set of observations is replayed.
        dst=[22,20,15_000,0]
        for _ in range(2):
            combine(dst,7,3200,1)
            combine(dst,10,3100,2)
            self.assertEqual(dst,[22,7,3100,3])

    def test_reprocess_file_and_exact_join(self):
        with tempfile.TemporaryDirectory() as td:
            root=Path(td); folder=make_linked(root)
            make_snapshot(root/"coins.dat",root,8)
            snap=root/"snapshot"
            jobs,times,key=index_files(folder,None,bytes.fromhex(load(snap/"meta.json")["base"])[::-1])
            parts=[]; stats=Counter()
            for i,(p,frames) in enumerate(jobs.items()):
                part=root/f"p{i}"
                args=(p,frames,key,snap,8)
                stats.update(scan_file((*args,part)))
                if i==0:
                    repeat=root/"repeat"
                    scan_file((*args,repeat))
                    for n in RECORD:
                        self.assertEqual((repeat/f"records{n}").read_bytes(),(part/f"records{n}").read_bytes())
                parts.append(part)
            results=[]
            for i,order in enumerate((parts,[parts[1],repeat,parts[0],repeat])):
                dest=root/f"j{i}";dest.mkdir()
                with patch("btcensus.join.TILE",2), patch("btcensus.join.READ_ROWS",1):
                    hits=exact_join(order,snap,dest,times,stats)
                with closing(sqlite3.connect(dest/"result.db")) as db:
                    results.append((hits,list(db.execute("SELECT * FROM observed ORDER BY k"))))
            self.assertEqual(*results)
            self.assertTrue(any(r[-1]==3 for r in results[0][1]))

    def test_external_sort_loads_in_order(self):
        # Distinct keys with identical 35-bit prefixes, both widths, and the
        # same key at several heights. Inspect the stream *before* SQLite could
        # mask an unordered (random-insert) loader.
        given = []
        for i in (9,0,8,3,5,1,7,4,6,2,0,9):
            cls = HASHED[i%4]
            width = 32 if cls=="p2wsh" else 20
            digest = bytes(width-1)+bytes([i])
            h = 12-len(given)
            given.append(Coin(b"",0,h,False,200+i,cls,digest))
        with tempfile.TemporaryDirectory() as td, patch("btcensus.sortcoins.CHUNK",2), patch("btcensus.sortcoins.FAN_IN",2):
            rows = [ROW.unpack(r) for r in sorted_coins(given,Path(td),TAG,TYPES)]
        expected = sorted(((TAG[c.cls]+c.key).ljust(33,bytes(1)),c.height,c.amount) for c in given)
        self.assertEqual(rows,expected)

    def test_multiple_sort_runs_group_repeated_coins(self):
        with tempfile.TemporaryDirectory() as td:
            root=Path(td); make_linked(root)
            with patch("btcensus.sortcoins.CHUNK",1), patch("btcensus.sortcoins.FAN_IN",2):
                make_snapshot(root/"repeated.dat",root,35)
            snap=root/"snapshot"
            with closing(sqlite3.connect(snap/"coins.db")) as db, Bitmap(snap,35) as bitmap:
                rows=list(db.execute("SELECT k,h,n,sats FROM coin ORDER BY h"))
                self.assertEqual([(h,n,s) for k,h,n,s in rows],[(1,1,3),(2,1,20),(3,2,7)])
                for k,_,_,_ in rows: self.assertTrue(bitmap.contains(HASHED[k[0]],k[1:]))
            self.assertFalse(list(snap.glob("sort-*")))

    def test_pilot_reuses_evenly_spaced_checkpoints(self):
        self.assertEqual(pilot_indices(10,1),[5])
        self.assertEqual(pilot_indices(10,4),[0,3,6,9])
        with tempfile.TemporaryDirectory() as td:
            root=Path(td); src=root/"fixture"; build(src)
            work=root/"w"
            cli("snapshot","--work",work,"--snapshot",src/"utxo.dat","--bitmap-bits",8)
            cmd=("scan","--work",work,"--blocks",src/"plain","--heights",src/"heights.csv","--workers",2,"--parts-dir",root/"slow")
            first=cli(*cmd,"--pilot",2)
            self.assertIn("pilot blk00000.dat:",first)
            self.assertIn("pilot blk00002.dat:",first)
            self.assertNotIn("pilot blk00001.dat:",first)
            for field in ("transactions","inputs","outputs","probes","bitmap_passes","record_bytes","seconds"):
                self.assertIn(field+"=",first)
            self.assertIn("extrapolation 2/3",first)
            self.assertFalse((work/"scan").exists())
            self.assertIn("0/2 files to process",cli(*cmd,"--pilot",2))
            job = next((root/"slow").rglob("job.json"))
            orig = job.read_bytes()
            job.write_text('["misplaced",0,0]')
            self.assertIn("checkpoint does not belong",cli(*cmd,"--pilot",2,success=False))
            job.write_bytes(orig)
            self.assertIn("1/3 files to process",cli(*cmd))
            self.assertEqual(load(work/"scan/stats.json")["reused_files"],2)
