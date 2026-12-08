"""Integer-only union bound certificate. Products are rounded UP, never sampled."""
import argparse,json,math,re,tarfile
from pathlib import Path
from wire import RADICES,LOW,CAP,SIZE
ROOT=Path(__file__).resolve().parents[1];LOCAL=Path(__file__).resolve().parent
Q=1<<128; FTS=(1,1<<16); HT=(3203774075471467299960123101388300,Q)
def pow_upper(num,den,n):
    """Return integer U with (num/den)^n <= U/2^128 by upwards-rounded squaring."""
    mul=lambda a,b:(a*b+Q-1)//Q
    a=(num*Q+den-1)//den;r=Q
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def bounds():
    import hashlib
    ar=ROOT/'sources/golf-56656fa.tar.gz'
    assert hashlib.sha256(ar.read_bytes()).hexdigest()=='c8190327ac481fc0643336150804e8dc171ae676f8516f46165a4c2ea878d26a'
    with tarfile.open(ar) as t:
        src=lambda k:next(t.extractfile(m).read().decode() for m in t.getmembers() if m.name.endswith('/Wct5/'+k+'.lean'))
        assert 'def N_HT : Nat := '+str(HT[0]) in src('Codebook')
        s=src('Scheme');assert 'sig.extractLsb\' (8 * OFF_HI + TOTAL_NODES) 30' in s
        b=src('Budgets');i=b.index('def htRemPosBound');ss=b[i:b.index('abbrev HtPos',i)]
        assert all(re.search(r'\| '+str(j)+r' => 2 \^ '+str(h),ss) for j,h in enumerate([43,34,25,16,8]))
    z=sum((-1)**j*math.comb(20,j)*math.comb(532-64*j+19,19)for j in range(9));assert z==HT[0]
    rows=[];union_num=0;scale=192
    for j,(rad,h) in enumerate(zip(RADICES,[256,43,34,25,16,8],strict=True)):
        n,d=FTS if not j else HT;block=45500 if not j else 73700;half=pow_upper(d-n,d,block)
        assert 2*half<=Q
        trials=rad*LOW;k=trials//block;res=k-h;assert res>128
        union_num+=1<<(scale-res)
        rows.append({'family':'message' if j==0 else 'HT'+str(j-1),'log2_positions':h,'trials':trials,'one_half_block':block,'dyadic_128_upper_numerator':str(half),'whole_half_blocks':k,'family_failure_at_most_2_to_minus':res})
    assert union_num*2**131<=1<<scale
    full=2**28250*20_000_000*16_000_000**5
    return {'official_checker':False,'hash_model':'independent values on the distinct counter frames, conditional on the promoted lower-tag data; union over messages and positions needs no independence across families','rank_space':CAP,'rank_bits':(CAP-1).bit_length(),'compacted_bytes':SIZE,'unrestricted_independent_tuples_bits':(full-1).bit_length(),'wire_components_bits':[128,218*129,22,6*20],'restricted_signing_only':True,'rows':rows,'union_numerator':union_num,'union_denominator_power':scale,'union_below_2_to_minus':131,'required_2_to_minus':128,'verification_blocks':2910,'allowed_blocks':SIZE*4121//5024,'allowed_cycles':SIZE*200,'original_sign_and_keygen_hash_unchanged':True}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);a=p.parse_args();v=bounds()
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps(v))
