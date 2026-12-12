"""Run the whole unmodified test suite against independent single-line edits."""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUTS = Path(os.environ.get("CENSUS_INPUTS",ROOT.parents[1]/"inputs")).resolve()
CASES = [
    ("hybrid omitted","scripts.py","key[0] in (4, 6, 7)","key[0] in (4,)","test_publication_positions"),
    ("XOR stops at byte eight","chain.py","(cycle * ((len(data)+7)//8))[:len(data)]",
     'cycle[:len(data)].ljust(len(data),bytes(1))',"test_plain_and_xor"),
    ("last payment in a file","worker.py","row[0] = min(height,row[0])","row[0] = height",
     "test_sorted_checkpoint_minima_and_replay"),
    ("later publication overwrites first","join.py","row[2] = min(row[2],first)","row[2] = first",
     "test_actual_branch_and_routes"),
    ("wrong witness program prefix","scripts.py",r'self.hash160(b"\0\x14" + digest)',r'self.hash160(b"\0\x20" + digest)',
     "test_publication_positions"),
    ("wrong coinbase bit","snapshot.py","bool(code & 1)","bool(code & 2)","test_key_hash_and_script_hash"),
    ("duplicate block retained","chain.py","remaining.pop(fr.hash,None)","heights.get(fr.hash)","test_plain_and_xor"),
    ("annex used as script","scripts.py","pubs.script(witness[tail],","pubs.script(witness[-1],",
     "test_publication_positions"),
    ("amount exponent nine off by one","snapshot.py","n = digits + 1","n = digits + 2","test_special_pubkeys"),
    ("all input revelations called own","scripts.py","self.facts.get(k, 0) | flag","self.facts.get(k, 0) | OWN_SHAPE",
     "test_actual_branch_and_routes"),
    ("match only the class byte","join.py","row = tile.get(key)","row = next((v for k,v in tile.items() if k[0]==key[0]),None)",
     "test_plain_and_xor"),
    ("second pushed key skipped","scripts.py","if last and key_kind(last):","if last and key_kind(last) and not pubs.facts:",
     "test_second_push_and_witness_items"),
    ("skip keys in non-multisig script","scripts.py","if len(s) >= 34:","if multi and len(s) >= 34:",
     "test_non_multisig_and_reencoding"),
    ("kind of source instead of encoding","scripts.py","kind = key_kind(encoded)","kind = key_kind(k)",
     "test_non_multisig_and_reencoding"),
    ("derived wrapper called own","scripts.py",'"wrapped-p2wpkh", ELSEWHERE)', '"wrapped-p2wpkh", OWN_SHAPE)',
     "test_wrapped_is_own_only_if_actually_pushed"),
    ("only four bytes for wide bitmap","bitmap.py",'int.from_bytes(digest[:5],"big")','(int.from_bytes(digest[:4],"big") << 8)',
     "test_bitmap_fifth_byte"),
    ("orphan pilot checkpoints","scan.py",'partial/f"{i:06d}"','partial/(("pilot-" if pilot else "")+f"{i:06d}")',
     "test_pilot_reuses_evenly_spaced_checkpoints"),
    ("records emitted in arrival order","worker.py","for k in sorted(self.entries):","for k in self.entries:",
     "test_sorted_checkpoint_minima_and_replay"),
    ("last publication in a file","worker.py","row[1] = min(first,row[1])","row[1] = first",
     "test_sorted_checkpoint_minima_and_replay"),
    ("merkle check bypassed","wire.py","if header.merkle != layer[0]:","if False:","test_merkle_corruption"),
]


def suite(path):
    return subprocess.run([sys.executable,"-I","-B","-m","unittest"],cwd=path,
                          env={**os.environ,"CENSUS_INPUTS":str(INPUTS)},text=True,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT)


def main():
    baseline = suite(ROOT)
    if baseline.returncode:
        sys.exit("unmodified suite failed:\n"+baseline.stdout)
    print("baseline: "+re.search(r"Ran \d+ tests?",baseline.stdout).group()+", exit 0",flush=True)
    scratch=ROOT.parent/".test-scratch"
    scratch.mkdir(exist_ok=True)
    for label,file,old,new,expected in CASES:
        with tempfile.TemporaryDirectory(dir=scratch) as tmp:
            dest=Path(tmp)/"census"
            shutil.copytree(ROOT,dest,ignore=shutil.ignore_patterns("__pycache__","*.pyc"))
            path=dest/"btcensus"/file
            source=path.read_text()
            if source.count(old)!=1 or "\n" in old+new:
                sys.exit(f"not a single-line edit: {label}")
            path.write_text(source.replace(old,new))
            result=suite(dest)
            if result.returncode!=1 or not re.search(r"^(FAIL|ERROR): "+expected+r"\b",result.stdout,re.M):
                sys.exit(f"mutant survived or wrong test failed: {label}\n{result.stdout}")
            print(f"killed: {label}; {expected}; suite exit {result.returncode}",flush=True)
    print(f"{len(CASES)}/{len(CASES)} mutants killed")


if __name__=="__main__":
    main()
