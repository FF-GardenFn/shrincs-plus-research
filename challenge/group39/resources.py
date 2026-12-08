"""Exact control/bit audit on the loader; price the one changed recovery mask against pinned #156."""
import argparse,json,struct,tarfile
from pathlib import Path
from design import HERE,ROOT,REV,ARCH,PIN,sha,grouped_originals
from paths import audit

def check():
    ws,_=grouped_originals()
    raw=(HERE/"images/verify.code").read_bytes();words=list(struct.unpack(f"<{len(raw)//4}I",raw))
    parent=ws["verify"];diff=[i for i,v in enumerate(parent) if v!=words[i]];assert diff==[0,529]
    assert (words[529]>>20,words[538]>>20)==(255,63)
    paths=[audit(raw,r,True) for r in range(1024)]
    assert {c for c,t in paths[979:]}=={14} and words[1:5]==[0x4d048493,0x0184b303,0x03e35313,0x0e031e63]
    # The expanded high padding bits are zero, so the original BNE at word 4 falls through to word 5.
    cycles=[c for c,t in paths[:979]]
    with tarfile.open(ARCH) as tf:
        def source(n):
            return tf.extractfile(f"shrincs.golf-{REV}/submission/ShrincsGolfCandidate/BigRung/{n}.lean").read()
        dig=source("M/Grouped/DigestRetry");core=source("M/Grouped/VerifyOf")
        assert b"376*fuel" in dig and b"c \xe2\x89\xa4 493025" in core
    # Include all new loader cycles and all 4 post-handoff words; keeping the parent's
    # original 60 loader cycles too is conservative. Runtime proofs still need porting.
    cap=493025+192*376+max(cycles)+4
    result=dict(parent=REV,official_checker=False,verifier_sha256=sha(raw),source_archive_sha256=PIN,
        patched_parent_verifier_words=diff,unchanged_layer_mask_word=538,rank_count=979,reserved_ranks=45,
        symbolic_payload_bits=206,extra_bits_beyond_wire_ignored=40,loader_cycles_to_word_1=[min(cycles),max(cycles)],
        reserved_cycles_through_halt=14,post_loader_ordinary_words_assumed=4,
        message_steps_per_probe_from_parent=376,extra_message_probes=192,parent_total_cycle_bound=493025,
        derived_cycle_bound=cap,cycle_limit=200*3307,derived_compression_bound=2185+255+4*63,
        compression_limit=4121*3307//5024,extra_compression_margin=(4121*3307//5024)-(2185+255+4*63),
        source_theorems_sha256={"DigestRetry":sha(dig),"VerifyOf":sha(core)},
        scope="Actual loader path and symbol audit; full-program ceilings require re-elaborating the 256-trial induction, identical core fetches and loader contract. Neither ceiling is a full machine certificate.")
    assert cap==565407 and result["compression_limit"]==2712
    return result
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--receipt",type=Path);a=p.parse_args();r=check()
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps(r))
