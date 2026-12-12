"""A linked mainnet-genesis fixture; descendants are wire examples, not mined blocks."""
import csv
import hashlib
import json
import struct
import tempfile
import unittest
from pathlib import Path
from .fixture import MAGIC, compact, write_snapshot
from .oracle import AWAY, OWN
from .test_pipeline import cli
from .truth import h160


def double(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def vector(s):
    return compact(len(s))+s


def tx(inputs, outputs):
    version = bytes.fromhex("01000000")
    lock = bytes(4)
    body = compact(len(inputs))+b"".join(t+struct.pack("<I",i)+vector(s)+b"\xff"*4 for t,i,s,w in inputs)
    body += compact(len(outputs))+b"".join(struct.pack("<Q",amount)+vector(s) for amount,s in outputs)
    plain = version+body+lock
    tid = double(plain)
    raw = plain
    if any(v[3] for v in inputs):
        witness = b"".join(compact(len(w))+b"".join(vector(x) for x in w) for _,_,_,w in inputs)
        raw = version+b"\0\x01"+body+witness+lock
    doc = {"txid":tid[::-1].hex(),"vin":[{"is_coinbase":inputs[0][0]==bytes(32)}],
           "vout":[{"value":amount,"scriptpubkey":s.hex()} for amount,s in outputs]}
    return tid,raw,doc


def mint(label, scripts):
    return tx([(bytes(32),0xffffffff,vector(label),())],[(i+1,s) for i,s in enumerate(scripts)])


def frame(prev, t, nonce, transactions):
    layer = [a[0] for a in transactions]
    while len(layer)>1:
        if len(layer)%2: layer += layer[-1:]
        layer = [double(a+b) for a,b in zip(layer[::2],layer[1::2])]
    head = bytes.fromhex("01000000")+prev+layer[0]+struct.pack("<III",t,0x1d00ffff,nonce)
    raw = head+compact(len(transactions))+b"".join(x[1] for x in transactions)
    return double(head),MAGIC+struct.pack("<I",len(raw))+raw


def genesis():
    msg = b"The Times 03/Jan/2009 Chancellor on brink of second bailout for banks"
    script = bytes.fromhex("04ffff001d0104")+vector(msg)
    pub = bytes.fromhex("04678afdb0fe5548271967f1a67130b7105cd6a828e03909a67962e0ea1f61deb6"
                        "49f6bc3f4cef38c4f35504e51ec112de5c384df7ba0b8d578a4c702b6bf11d5f")
    origin = tx([(bytes(32),0xffffffff,script,())],[(5_000_000_000,vector(pub)+b"\xac")])
    return frame(bytes(32),1231006505,2083236893,[origin])


def make_linked(root):
    folder=root/"blocks"
    folder.mkdir()
    g,fg=genesis()
    k,other,hidden=b"\x06"+b"K"*64,b"\x02"+b"C"*32,b"\x03"+b"D"*32
    kh=lambda k:b"\x76\xa9\x14"+h160(k)+b"\x88\xac"
    sh=lambda s:b"\xa9\x14"+h160(s)+b"\x87"
    ms=b"\x52"+vector(k)+vector(other)+b"\x52\xae"
    ws=b"\0\x20"+hashlib.sha256(ms).digest()
    wk=b"\0\x14"+h160(k)
    # The lookalike actually spends DROP DROP TRUE; the route is now by shape.
    funding=mint(b"fund",[b"\x75\x75\x51",ws,kh(k),wk,sh(ws),kh(hidden),sh(ms),
                          b"\x51\x02Ns",b"\x52\x02Ns",b"\x51",b"\x51\x20"+b"T"*32])
    one,f1=frame(g,1262304000,1,[funding])  # 2010
    spend=tx([(funding[0],0,vector(b"sig")+vector(k),()),(funding[0],1,b"",(b"",b"s",ms)),
              (funding[0],6,b"\0\x4c"+vector(ms),())],
             [(20,kh(k)),(21,sh(wk)),(22,sh(ms)),(23,ws)])
    two,f2=frame(one,1293840000,2,[mint(b"two",[b"\x51"]),spend])  # 2011
    late=mint(b"late",[vector(k)+b"\xac",ms,kh(k),kh(k)])
    base,f3=frame(two,1325376000,3,[late])  # 2012, repeat publication
    stale=mint(b"stale",[vector(hidden)+b"\xac"])
    a,fa=frame(one,1330000000,4,[stale])
    b,fb=frame(a,1340000000,5,[mint(b"fork-three",[b"\x51"])])
    _,fc=frame(b,1350000000,6,[mint(b"fork-four",[b"\x51"])])
    (folder/"blk00000.dat").write_bytes(fg+f1+f2+fa)
    (folder/"blk00001.dat").write_bytes(fb+fc+f3+f1)
    (folder/"xor.dat").write_bytes(bytes(8))
    chosen = [(1,funding[2],i) for i in (3,4,5,7,8,9,10)]
    chosen += [(2,spend[2],i) for i in range(4)]+[(3,late[2],i) for i in range(2)]
    write_snapshot(root/"coins.dat",base,chosen)
    write_snapshot(root/"repeated.dat",base,[(1,funding[2],2),(2,spend[2],0),(3,late[2],2),(3,late[2],3)])
    write_snapshot(root/"sparse.dat",base,[(2,spend[2],3)])
    (root/"sparse.csv").write_text(f"height,hash,time\n2,{two[::-1].hex()},1293840000\n3,{base[::-1].hex()},1325376000\n")
    return folder


class Linked(unittest.TestCase):
    def test_repeated_coins_share_one_observation(self):
        with tempfile.TemporaryDirectory() as td:
            root=Path(td); folder=make_linked(root)
            cli("snapshot","--work",root/"w","--snapshot",root/"repeated.dat","--bitmap-bits",8)
            cli("scan","--work",root/"w","--blocks",folder,"--workers",1)
            cli("tables","--work",root/"w","--out",root/"result")
            s=json.loads((root/"result/summary.json").read_bytes())
            self.assertEqual(s["distinct_hashed_scripts"],1)
            self.assertEqual(s["exposed_by_class"]["p2pkh"],{"coins":4,"satoshis":30})
            with (root/"result/exposed-hashed.csv").open() as f:
                rows=list(csv.DictReader(f))
            self.assertEqual([(r["year_first_paid"],r["year_created"],r["coins"],r["satoshis"]) for r in rows],
                             [("2010","2010","1","3"),("2010","2011","1","20"),("2010","2012","2","7")])

    def test_duplicated_odd_merkle_leaf(self):
        from btcensus.wire import Invalid, parse_block
        txs=[mint(bytes([i]),[b"\x51"]) for i in range(3)]
        _,framed=frame(bytes(32),1262304000,1,txs)
        self.assertEqual(len(parse_block(framed[8:])[1]),3)
        raw=framed[8:88]+b"\x04"+framed[89:]+txs[-1][1]
        with self.assertRaisesRegex(Invalid,"mutated merkle"):
            parse_block(raw)

    def test_sparse_own_shape_needs_no_source(self):
        with tempfile.TemporaryDirectory() as td:
            root=Path(td); folder=make_linked(root)
            cli("snapshot","--work",root/"w","--snapshot",root/"sparse.dat","--bitmap-bits",8)
            cli("scan","--work",root/"w","--blocks",folder,"--heights",root/"sparse.csv","--workers",1)
            cli("tables","--work",root/"w","--out",root/"result")
            with (root/"result/exposed-hashed.csv").open() as f:
                row,=list(csv.DictReader(f))
            self.assertEqual((row["route"],row["script_class"],row["satoshis"]),
                             (OWN,"p2wsh","23"))

    def test_actual_branch_and_routes(self):
        with tempfile.TemporaryDirectory() as td:
            root=Path(td); folder=make_linked(root)
            work=root/"state"; out=root/"results"
            cli("snapshot","--work",work,"--snapshot",root/"coins.dat","--bitmap-bits",3)
            cli("scan","--work",work,"--blocks",folder,"--workers",2)
            cli("tables","--work",work,"--out",out)
            summary=json.loads((out/"summary.json").read_bytes())
            self.assertEqual((summary["base_height"],summary["scan"]["blocks"],summary["scan"]["discarded_frames"]),(3,4,4))
            self.assertEqual(summary["parameters"]["height_mode"],"linked")
            multi="multisig-2-of-2-not-all-compressed"
            with (out/"exposed-hashed.csv").open() as f:
                rows=[tuple(x) for x in list(csv.reader(f))[1:]]
            self.assertCountEqual(rows,[
                ("p2pkh","2010","hybrid",OWN,"2011","1","20"),
                ("p2wpkh","2010","hybrid",AWAY,"2010","1","4"),
                ("p2sh","2010","wrapped-p2wsh",AWAY,"2010","1","5"),
                ("p2sh","2011","wrapped-p2wpkh",AWAY,"2011","1","21"),
                ("p2sh","2010",multi,OWN,"2011","1","22"),
                ("p2wsh","2010",multi,OWN,"2011","1","23")])
            self.assertEqual({r["year_first_shown"] for r in summary["exposed_by_first_shown_year"]},{2011})
            self.assertEqual(summary["exposed_by_class"]["p2pkh"],{"coins":1,"satoshis":20})
            for c in ("p2pk","multisig","p2tr","nonstandard","witness_unknown","p2a"):
                self.assertEqual(summary["by_type"][c]["coins"],1)
            self.assertEqual(summary["totals"]["coins"],13)
