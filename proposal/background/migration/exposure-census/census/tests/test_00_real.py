import collections
import hashlib
import json
import unittest

from btcensus.wire import parse_block
from btcensus.scripts import input_candidates, input_facts, OWN_SHAPE
from tests.truth import INPUTS, MANIFEST, previous


class RealBlocks(unittest.TestCase):
    def test_real_blocks_and_sampled_inputs(self):
        for row in MANIFEST:
            height = row["height"]
            with self.subTest(height=height):
                raw = (INPUTS / f"blocks/{height}.bin").read_bytes()
                doc = json.loads((INPUTS / f"txjson/{height}.json").read_bytes())
                self.assertEqual(len(raw), row["raw_bytes"])
                self.assertEqual(hashlib.sha256(raw).hexdigest(), row["raw_sha256"])
                header, txs = parse_block(raw)
                self.assertEqual(header.hash[::-1].hex(), row["hash"])
                self.assertEqual(header.hash[::-1].hex(), doc["hash"])
                self.assertEqual(header.time, row["time"])
                self.assertEqual(len(txs), row["tx_count"])
                self.assertEqual(len(txs), doc["tx_count"])
                # Separate tree reduction from the production validator. TXIDs use
                # stripped serialization even for transactions carrying a witness.
                layer = [tx.txid for tx in txs]
                while len(layer) > 1:
                    if len(layer) % 2:
                        layer.append(layer[-1])
                    layer = [hashlib.sha256(hashlib.sha256(a + b).digest()).digest()
                             for a, b in zip(layer[::2], layer[1::2])]
                self.assertEqual(layer[0], raw[36:68])
                by_id = {tx.txid[::-1].hex(): tx for tx in txs}
                self.assertEqual(len(by_id), len(txs))
                counts = collections.Counter()
                missed = []
                disagreements = []
                kinds = set()
                for index, ref in enumerate(doc["txs"]):
                    tx = by_id[ref["txid"]]
                    self.assertEqual(len(tx.inputs), len(ref["vin"]))
                    self.assertEqual([(o.amount, o.script.hex()) for o in tx.outputs],
                                     [(o["value"], o["scriptpubkey"]) for o in ref["vout"]])
                    for n, (vin, obs) in enumerate(zip(tx.inputs, ref["vin"])):
                        if not obs["is_coinbase"]:
                            self.assertEqual((vin.prev[::-1].hex(),vin.index),(obs["txid"],obs["vout"]))
                        self.assertEqual(vin.script.hex(), obs["scriptsig"])
                        self.assertEqual([b.hex() for b in vin.witness], obs.get("witness", []))
                        target = previous(obs)
                        if target is None:
                            continue
                        own = {k for k,flags in input_facts(vin.script,vin.witness).items() if flags & OWN_SHAPE}
                        if own != {target}:
                            disagreements.append((index,n,target[0], sorted(k[0] for k in own)))
                        if target not in set(input_candidates(vin.script, vin.witness)):
                            missed.append((index, n, target[0], target[2]))
                        else:
                            counts[target[0]] += 1
                            kinds.add(target[2])
                print(f"{height}: txs={len(txs)} sampled={len(doc['txs'])} covered="
                      + " ".join(f"{k}:{counts[k]}" for k in ("p2pkh","p2wpkh","p2sh","p2wsh"))
                      + f" missed={len(missed)} own_disagreements={len(disagreements)}", flush=True)
                self.assertEqual(missed, [], "misses by sample index, input index, class, expected kind")
                self.assertEqual(disagreements, [], "sample/input index, spent class, own classes")
                if height == 100000:
                    self.assertEqual(kinds, {"uncompressed"})
                if height == 481824:
                    self.assertIn("wrapped-p2wpkh", kinds)
