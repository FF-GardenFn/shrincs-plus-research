"""Cross-check counter encodings and seed bit order; no key material from outside this fixture."""
from seedwire import *
from entropy import group
import json,random,hashlib
from pathlib import Path

def check():
    rng=random.Random(0x2951256);prefix=rng.randbytes(PREFIX);flags=(2**41-1,2**44-1,2**55-1)
    rs=[0,1,COUNT-2,COUNT-1]+[rng.randrange(COUNT) for _ in range(2000)]
    accepted=0;rejected=0
    for r in rs:
        h=unrank(r); assert rank(h)==r
        for extreme in [0,1]:
            gs=(extreme*(FG-1),*(z*v+extreme*(z-1) for v,z in zip(h,RAD,strict=True)))
            cs=tuple(13*g+extreme*12 for g in gs)
            if not groups_ok(gs):
                rejected+=1;continue
            long=full(prefix,flags,cs);sig=pack(long)
            assert len(sig)==2941 and bases(sig)==(prefix,flags,tuple(13*g for g in gs))
            assert recover(sig,lambda i,prev,c:prev==cs[:i] and c==cs[i])==long
            accepted+=1
    def fixture(a,b):return prefix+join((*flags,a,b),SHORT_WIDTH).to_bytes(29,'little')
    for a,b in [(A_LIMIT,0),(0,B_LIMIT),(2**47-1,2**45-1)]:assert bases(fixture(a,b)) is None
    for f in [FG*13,2**25-1]:assert pack(full(prefix,flags,(f,0,0,0,0))) is None
    for i,k in enumerate(BITS[1:]):
        cs=[0]*5;cs[i+1]=(1<<k)-1;assert pack(full(prefix,flags,cs)) is None
    cs=(0,61*13*RAD[0],0,0,0);assert pack(full(prefix,flags,cs)) is None
    sig=fixture(0,0);assert full_parts(recover(sig,lambda i,prev,c:c in (1,12)))[2]==(1,)*5
    for missing in range(5):assert recover(sig,lambda i,prev,c:i!=missing and c==12) is None
    checks=0;seed=bytes(range(16));domains=set()
    for kind,levels in [('bgs',8),('wots',4)]:
        for l in range(levels):
            queries=[];answers=[]
            def ans(q):
                assert len(q)==64 and q not in domains;domains.add(q);queries.append(q)
                x=hashlib.sha256(q).digest();answers.append(x);return x
            seeds=group(kind,l,0,123,seed,ans)
            bit=lambda i:(answers[i//256][i%256//8]>>(i%8))&1
            assert all(value==sum(bit(i*129+b)<<b for b in range(129)) for i,value in enumerate(seeds))
            assert len(queries)==(129*len(seeds)+255)//256 and all(q[0] in (65,69) and q[16:32]==seed for q in queries)
            checks+=len(seeds)
    return dict(sampled_rank_instances=len(rs),accepted_corners=accepted,excluded_out_of_range_corners=rejected,independently_reconstructed_129_bit_seeds=checks,distinct_test_seed_block_addresses=len(domains))
if __name__=='__main__':print(json.dumps(check()))
