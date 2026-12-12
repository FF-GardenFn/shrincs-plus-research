import csv
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from .fixture import build
from .oracle import tables, TYPES, OWN, AWAY
from .truth import MANIFEST

ROOT = Path(__file__).resolve().parents[1]
COLS = {"exposed-hashed":"script_class,year_first_paid,kind_shown,route,year_created,coins,satoshis",
        "hashed-all":"script_class,exposed,year_created,coins,satoshis",
        "p2pk":"year_created,coinbase,key_kind,coins,satoshis","by-type":"script_class,coins,satoshis"}


def cli(*args, success=True):
    result = subprocess.run([sys.executable,"-I","-B",str(ROOT/"census.py"),*map(str,args)],
                            capture_output=True,text=True)
    if (result.returncode == 0) != success:
        raise AssertionError(f"exit {result.returncode}: {result.stderr}")
    return result.stderr


class EndToEnd(unittest.TestCase):
    def test_reuse_file_checkpoints_after_join_interruption(self):
        from btcensus.scan import scan
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); src=root/"fixtures"; work=root/"state"
            build(src)
            cli("snapshot","--snapshot",src/"utxo.dat","--work",work,"--bitmap-bits",8)
            with patch("btcensus.scan.exact_join",side_effect=OSError("join interrupted")):
                with self.assertRaisesRegex(OSError,"join interrupted"):
                    scan(src/"xor",src/"heights.csv",work,1)
            self.assertFalse((work/"scan").exists())
            log = cli("scan","--blocks",src/"xor","--heights",src/"heights.csv","--work",work,"--workers",2)
            self.assertIn("0/3 files to process",log)
            cli("tables","--work",work,"--out",root/"results")

    def test_plain_and_xor(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            chosen = build(root/"fixtures")
            oracle = tables(chosen)
            self.assertTrue(any(k[3] == OWN for k in oracle["exposed-hashed"]))
            self.assertTrue(any(k[3] == AWAY for k in oracle["exposed-hashed"]))
            self.assertTrue(any(k[1] != k[4] for k in oracle["exposed-hashed"]))
            for mode in ("plain","xor"):
                with self.subTest(mode=mode):
                    src, work, out = root/"fixtures", root/(mode+"-state"), root/(mode+"-tables")
                    cli("snapshot","--snapshot",src/"utxo.dat","--work",work,"--bitmap-bits",8)
                    scan = ("scan","--blocks",src/mode,"--work",work,"--workers",2,"--heights",src/"heights.csv")
                    cli(*scan)
                    self.assertIn("complete",cli(*scan))
                    cli("tables","--work",work,"--out",out)
                    self.assertIn("already complete",cli("tables","--work",work,"--out",out))
                    self.assertEqual(sorted(p.name for p in out.iterdir()),sorted(["summary.json",*(k+".csv" for k in COLS)]))
                    for name,expected in oracle.items():
                        with (out/(name+".csv")).open() as f:
                            rows=list(csv.reader(f))
                        self.assertEqual(rows[0],COLS[name].split(","))
                        self.assertEqual(len(rows)-1,len(expected),name)
                        self.assertEqual({tuple(r[:-2]):list(map(int,r[-2:])) for r in rows[1:]},expected,name)
                        if name=="by-type":
                            self.assertEqual([r[0] for r in rows[1:]],TYPES)
                        else:
                            self.assertEqual(rows[1:], sorted(rows[1:],key=lambda r:r[:-2]),name)
                    s=json.loads((out/"summary.json").read_bytes())
                    self.assertEqual(s["base_hash"],MANIFEST[-1]["hash"])
                    self.assertEqual(s["base_height"],800000)
                    self.assertEqual(s["totals"]["coins"],len(chosen))
                    self.assertEqual(s["scan"]["transactions"],sum(r["tx_count"] for r in MANIFEST))
                    self.assertEqual((s["scan"]["blocks"],s["scan"]["discarded_frames"]),(9,2))
                    self.assertEqual(s["parameters"]["xor"],mode=="xor")
                    self.assertLess(s["candidates"]["matched"],s["candidates"]["prefilter_passed"])
                    for (c,), (n,v) in oracle["by-type"].items():
                        self.assertEqual(s["by_type"][c],{"coins":n,"satoshis":v})
                    for c in ("p2pkh","p2wpkh","p2sh","p2wsh"):
                        for route in (OWN,AWAY):
                            sub=[x for k,x in oracle["exposed-hashed"].items() if k[0]==c and k[3]==route]
                            self.assertEqual(s["exposed_by_class_and_route"][c][route],
                                             {"coins":sum(x[0] for x in sub),"satoshis":sum(x[1] for x in sub)})
                    if mode=="plain":
                        plain={n:(out/(n+".csv")).read_bytes() for n in COLS}
                    else:
                        self.assertEqual(plain,{n:(out/(n+".csv")).read_bytes() for n in COLS})

    def test_cli_rejects_damage(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            build(root/"f")
            src=root/"f"
            work=root/"w"
            bad=root/"bad.dat"
            good=(src/"utxo.dat").read_bytes()
            bad.write_bytes(good+b"!")
            self.assertIn("count",cli("snapshot","--snapshot",bad,"--work",work,"--bitmap-bits",8,success=False))
            cli("snapshot","--snapshot",src/"utxo.dat","--work",work,"--bitmap-bits",8)
            p=src/"plain/blk00001.dat"
            raw=p.read_bytes()
            scan=("scan","--blocks",src/"plain","--heights",src/"heights.csv","--work",work,"--workers",1)
            for broken,word in [(b"?"+raw[1:],"magic"),(raw[:90],"truncated")]:
                p.write_bytes(broken)
                self.assertIn(word,cli(*scan,success=False))
            p.write_bytes(raw)
            # Change a transaction byte, leaving the header hash/mapping intact.
            b=bytearray(raw); b[8+80+3+4+1+32+4+1+2] ^= 1
            p.write_bytes(b)
            self.assertIn("merkle",cli(*scan,success=False))
