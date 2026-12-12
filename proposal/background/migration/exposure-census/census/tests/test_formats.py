import io
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from btcensus.chain import select_chain
from btcensus.scripts import classify, h160, input_candidates, output_candidates, require_ripemd
from btcensus.snapshot import read_header, coins
from btcensus.wire import Header, Invalid, ZERO, parse_block
from tests.truth import INPUTS

MAIN = bytes.fromhex("f9beb4d9")
X = bytes.fromhex("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")
Y = bytes.fromhex("483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8")
ODD_Y = ((2**256 - 2**32 - 977) - int.from_bytes(Y, "big")).to_bytes(32, "big")


def hand(count, group):
    return b"utxo\xff\x02\0" + MAIN + b"B"*32 + count.to_bytes(8, "little") + b"T"*32 + group


class SnapshotFormat(unittest.TestCase):
    def check_file(self, data, expected):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)/"hand.dat"
            p.write_bytes(data)
            with p.open("rb") as f:
                meta = read_header(f)
                self.assertEqual((meta.base, meta.count), (b"B"*32, len(expected)))
                self.assertEqual([(c.index, c.height, c.coinbase, c.amount, c.cls, c.key)
                                  for c in coins(f, meta)], expected)

    def test_key_hash_and_script_hash(self):
        # vout 260 is CompactSize fd 04 01; height*2+coinbase=201 is VARINT 80 49.
        data = hand(2, b"\x02\x00\x80\x49\x00\x00" + b"A"*20
                    + b"\xfd\x04\x01\x80\x49\x65\x01" + b"S"*20)
        self.check_file(data, [(0,100,True,0,"p2pkh",b"A"*20),(260,100,True,12,"p2sh",b"S"*20)])

    def test_special_pubkeys(self):
        data = hand(4, b"\x04" + b"".join(bytes([i, 10, code, i+2])+X
                                             for i,code in enumerate((1,2,10,50))))
        self.check_file(data, [(0,5,False,1,"p2pk",b"\x02"+X), (1,5,False,10,"p2pk",b"\x03"+X),
                              (2,5,False,10**9,"p2pk",b"\x04"+X+Y),
                              (3,5,False,5*10**9,"p2pk",b"\x04"+X+ODD_Y)])

    def test_raw_and_exponents(self):
        # Codes 1..10 are 10**0 .. 10**9, plus a multi-byte amount: d5 5d = 11101 -> 1234.
        group = b"\x0b" + b"".join(bytes([i,0,i+1,28,0,20])+b"W"*20 for i in range(10))
        group += bytes.fromhex("0a00d55d0751")
        expected = [(i,0,False,10**i,"p2wpkh",b"W"*20) for i in range(10)]
        self.check_file(hand(11,group),expected + [(10,0,False,1234,"nonstandard",None)])

    def test_damage(self):
        good = hand(1, bytes.fromhex("0100000006"))
        def decode(buf):
            f = io.BytesIO(buf)
            list(coins(f, read_header(f)))
        for bad in [b"?", b"X"+good[1:], good[:7]+bytes(4)+good[11:],
                    good[:5]+b"\x03"+good[6:], good[:-1], good+b"\x00",
                    hand(2,b"\x01\0\0\0\x06"), hand(1,b"\x02"), hand(1,b"\x00"),
                    hand(1,b"\xfd\x01\0"), hand(1,b"\x01\0"+b"\xff"*12)]:
            with self.subTest(size=len(bad)), self.assertRaises(Invalid):
                decode(bad)


class ChainAndScripts(unittest.TestCase):
    def test_fork_and_gap(self):
        def h(k,p,t): return Header(bytes([k])*32, bytes([p])*32, ZERO, t)
        root, a, b, other, longer = h(1,0,5), h(2,1,9), h(3,2,7), h(4,1,6), h(5,4,8)
        headers = {x.hash:x for x in (longer,other,b,root,a)}
        self.assertEqual(select_chain(headers,b.hash,root.hash), {root.hash:0,a.hash:1,b.hash:2})
        del headers[a.hash]
        with self.assertRaisesRegex(Invalid, "missing"):
            select_chain(headers,b.hash,root.hash)

    def test_merkle_corruption(self):
        block = bytearray((INPUTS/"blocks/100000.bin").read_bytes())
        block[36] ^= 1
        with self.assertRaisesRegex(Invalid, "merkle"):
            parse_block(bytes(block))
        with self.assertRaisesRegex(Invalid, "truncated"):
            parse_block(bytes(block[:-1]))

    def test_publication_positions(self):
        import hashlib
        ks = [b"\x06"+X+Y, b"\x07"+X+ODD_Y]
        script = b"\x51" + b"".join(b"A"+k for k in ks) + b"\x52\xae"
        target = "p2wsh", hashlib.sha256(script).digest(), "multisig-1-of-2-not-all-compressed"
        got = set(input_candidates(b"", (b"x",script,b"\x50annex")))
        self.assertIn(target,got)
        for k in ks:
            self.assertIn(("p2wpkh",h160(k),"hybrid"),got)
            self.assertIn(("p2sh",h160(b"\x00\x14"+h160(k)),"wrapped-p2wpkh"),got)
            self.assertIn(("p2pkh",h160(k),"hybrid"),set(output_candidates(script,*classify(script))))
        # Exclude annex bytes themselves; a single stack item is never an annex.
        literal = ("p2wsh",hashlib.sha256(b"\x50annex").digest(),"other")
        self.assertNotIn(literal,got)
        self.assertIn(literal,set(input_candidates(b"",(b"\x50annex",))))
        for prefix in (b"\x41", b"\x4c\x41", b"\x4d\x41\0", b"\x4e\x41\0\0\0"):
            self.assertIn(("p2pkh",h160(ks[0]),"hybrid"),set(input_candidates(prefix+ks[0],())))
        self.assertFalse(list(input_candidates(b"\x4d\x41",())))
        from btcensus.scripts import input_facts, ELSEWHERE
        for tail in (b"\x02x",b"\xac"):
            facts = input_facts(b"\x41"+ks[0]+tail,())
            self.assertEqual(facts["p2pkh",h160(ks[0]),"hybrid"],ELSEWHERE)
            self.assertNotIn(("p2sh",h160(ks[0]),"other"),facts)
        facts = input_facts(b"",(b"x",b"y",ks[0]))
        self.assertEqual(facts["p2pkh",h160(ks[0]),"hybrid"],ELSEWHERE)

    def test_script_classes(self):
        self.assertEqual(classify(b"\x51\x02Ns")[0], "p2a")
        self.assertEqual(classify(b"\x52\x02Ns")[0], "witness_unknown")
        self.assertEqual(classify(b"\0\x02Ns")[0], "nonstandard")
        # Core's solver accepts key pushes using PUSHDATA and script numbers up to 20.
        piece = b"\x4c\x21\x02"+X
        script = b"\x01\x11"+piece*20+b"\x01\x14\xae"
        self.assertEqual(classify(script)[0], "multisig")
        self.assertIn(("p2sh",h160(script),"multisig-17-of-20-all-compressed"),
                      set(input_candidates(b"\x4d"+len(script).to_bytes(2,"little")+script,())))

    def test_ripemd_diagnostic(self):
        with patch("hashlib.new",side_effect=ValueError("unsupported")):
            with self.assertRaisesRegex(ValueError, "RIPEMD-160"):
                require_ripemd()
