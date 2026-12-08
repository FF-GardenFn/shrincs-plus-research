"""Exact arithmetic connecting the independent allocation certificate to a conditional signing-cost floor.

The three accounting premises in the receipt are assumptions about a changed signer.
This script does not prove them for every scheme. It never uses a parent cost upper bound as a lower bound.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tarfile
from fractions import Fraction
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
def sha(b):
    return hashlib.sha256(b).hexdigest()
def check():
    pin=json.loads((ROOT/"sources/PROMOTION-2892-338.json").read_text())
    arc=ROOT/"sources"/pin["archive"]
    assert sha(arc.read_bytes())==pin["archive_sha256"]
    with tarfile.open(arc) as t:
        root="shrincs.golf-"+pin["promoted"]+"/submission/ShrincsGolfCandidate/Bgs4/"
        files={n:t.extractfile(root+n).read() for n in ("Params.lean","Scheme.lean","Codebook.lean")}
    pars,scheme,book=(files[n].decode() for n in files)
    def const(n):
        return int(re.search(r"^def "+n+r"\s*:\s*Nat\s*:=\s*(\d+)",pars,re.M)[1])
    forest,bits,cut=map(const,["BGS_SIGN_BLOCKS","GATE_BITS","T_GATE"])
    assert (forest,bits,cut)==(680366,40,15441834)
    assert "compBlocks h (bgsSignFtsM skSeed gd) = BGS_SIGN_BLOCKS" in scheme
    assert "let (children, fts) ← bgsSignFtsM skSeed gd" in scheme
    assert "def decodeHMsg (ans : BitVec 256) : Option GoodDigest :=" in book and "if h : gate40 ans < T_GATE ∧" in book
    indep=ROOT.parent/"review-dec05"/"allocation.py"
    out=subprocess.check_output([sys.executable,"-B",indep],text=True,timeout=30)
    limits={k:int(v) for k,v in re.findall(r"^(early|third|top) (\d+)$",out,re.M)}
    assert limits=={"early":3042000,"third":3015600,"top":3169600}
    # q is a lower bound on joint success, so failures/truncated searches earn no required work.
    q=1-Fraction(1,2**128)
    gate=Fraction(2**bits,cut)
    # Charge a conservative skip of 1,868 target-chain steps even where the supplied cap is 1,867.
    floors={}
    for case,base in limits.items():
        b=q*(base+forest-1868+gate)
        floors[case]={"relaxed_allocation_floor":base,"expected_blocks_gt":b.numerator//b.denominator,
                      "excess_over_signing_budget_gt":(b-3744996).__floor__()}
        assert b>3744996 and b.denominator>1
    return dict(command="python3 -B research/allocation_bridge.py",parent_revision=pin["promoted"],parent_archive_sha256=pin["archive_sha256"],
                source_sha256={n:sha(v) for n,v in files.items()},allocation_source_sha256=sha(indep.read_bytes()),
                allocation_check_helper_sha256=sha(indep.with_name("check.py").read_bytes()),
                exact_forest_blocks_per_completed_call=forest,gate_inverse_probability=str(gate),
                success_probability_lower_bound="1-2^-128",maximum_debited_chain_steps=1868,conditional_floors=floors,
                premises=[
                    "The cited width/allocation assumptions, budget, and leaf counts apply to the changed machine.",
                    "Across a successful signing execution, disjoint work costs at least one exact parent forest call and sum(n_i*B_i)-1868 chain steps. No saved work is charged twice; a changed forest or pruned materialization needs a new count.",
                    "Success witnesses at least one fresh accepted H_msg answer and one fresh fixed-target WOTS hit for each layer across the whole execution. Conditional fresh hit probabilities are at most T_GATE/2^40 and W_i/2^127. Reuse of an answer cannot create a hit for a new, retrospectively chosen target. These charges are disjoint from the preceding work."],
                official_score=None,scope="Conditional expected-cost obstruction for one-chain deletion in the specified full-tree shape. Does not exclude Enum15, all reallocated signers, or changes to the forest.")
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    a=p.parse_args();r=check();f=ROOT/"evidence/allocation-bridge-338.json"
    if a.record:f.write_text(json.dumps(r,indent=2)+"\n")
    else:assert json.loads(f.read_text())==r
    print(r["conditional_floors"])
