"""Exact integer arithmetic and the associated public source anchors; not certification."""
from pathlib import Path
import argparse,json,tarfile
from images import ARCH,PIN,LOCAL,originals
from source import get,sha
def check():
    assert sha(ARCH.read_bytes())==PIN
    with tarfile.open(ARCH) as t:
        texts={}
        def evidence(f,fragments):
            s=get(t,f).decode()
            refs={}
            for x in fragments:
                assert x in s,(f,x);refs[x]=s[:s.index(x)].count('\n')+1
            texts[f]={'sha256':sha(s.encode()),'first_lines':refs}
        evidence('Wct5/Machine/VerifyProof.lean',['private theorem verify_simRun_aux','(verifyIdeal (msg, pk, sig)) 80345','theorem verify_compressions','cost.cycles ≤ 458000','hPreHM : Steps verifyImage s₀ 30 30 s6','SimRun.steps_then hPreHM (SimRun.of_hash'])
        evidence('Wct5/Machine/SignProof.lean',['private theorem sign_simRun_aux','1 + kBwc <= 12601','Steps signImage s2 21 21','c.cycles ≤ 26000000000'])
        evidence('Wct5/Machine/Helpers.lean',['def SimRun','c.steps ≤ maxSteps','theorem SimRun.halt'])
        evidence('Wct5/Scheme.lean',['theorem compBlocks_verifyIdeal_le','theorem evalWithAnswerFn_searchLoop_some'])
        evidence('Wct5/Params.lean',['M_FTS  : Nat := 20000000','M_WOTS : Nat := 16000000','VERIFY_MAX_BLOCKS  : Nat := 2924'])
        evidence('ShrincsGolf/Riscv.lean',['def instructionCycles','ORACLE_QUERY_RISCV_CYCLES * input.blocks','cycles := 1, compressions := 0'])
    ws=originals();assert all(not ((w&127 in (0x33,0x3b)) and w>>25==1) for vals in ws.values() for w in vals)
    manifest=json.loads((LOCAL/'images/manifest.json').read_text());assert manifest['algorithm_bytes']==5472
    S=3598;A=5472;blocks=1+5*(21+2+11)+2+5*(1+535+6)+41;C=80345+1+130*blocks+14;sign=12601+21+130+26000000000+1+11
    assert blocks==2924 and C==460480 and 5024*blocks<=S*4121 and C<=200*S and sign<2**36
    tup=(1<<(128+221*129))*20000000*16000000**5
    assert (tup-1).bit_length()==28781 and 2**(8*3597)<tup<=2**(8*3598)
    return {'official_checker':False,'proof_dependencies':'Original WCT5 bounds; exact compact adapter and full-program handoff required. Cycles are theoretical upper bounds, not sampled maxima or official claims.','source':texts,'signature_bytes':S,'algorithm_bytes':A,'arithmetic_score':(S<<26)|A,'verify':{'blocks':blocks,'allowed_floor_blocks':S*4121//5024,'steps_before_HALT_original':80345,'adapter_extra':14,'derived_cycle_max':C,'source_tail_cycle_ceiling':458000,'independent_cycle_ceiling':30+130+458000+1+14,'allowed_cycles':200*S,'compression_cross_product_left':5024*blocks,'compression_cross_product_right':S*4121},'sign':{'extra_success_cycles':11,'derived_cycle_upper_bound':sign,'strict_ceiling':2**36},'keygen':{'compression_count':326911,'image_identical':True},'field_only_limit':{'assumptions':'independent arbitrary nonce, 221 nodes and six counters over entire honest cutoff ranges; does not claim every tuple occurs for the actual signer','binary_bits_needed':(tup-1).bit_length(),'bytes_needed':((tup-1).bit_length()+7)//8,'min_single_field_multiplicity_at_3597':(tup+(1<<(8*3597))-1)//(1<<(8*3597)),'extra_blocks_at_3597':3597*4121//5024-blocks}}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);a=p.parse_args();r=check()
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({k:r[k] for k in ['verify','sign','field_only_limit']}))
