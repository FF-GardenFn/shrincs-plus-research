"""Integer-only union bound certificate. Products are rounded UP, never sampled."""
import argparse,json,math,re,tarfile
from pathlib import Path
from wire import RADICES,LOW,CAP,SIZE
ROOT=Path(__file__).resolve().parents[1];LOCAL=Path(__file__).resolve().parent
Q=1<<128; FTS=(82076**5,1<<(14+17*5)); HT=(5191276401416281133349136497102760,Q)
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
    ar=ROOT/'sources/golf-407df77.tar.gz'
    assert hashlib.sha256(ar.read_bytes()).hexdigest()=='f89a4638dea34fe98d882b16610952a5fa1901c4b3c81c15c7d19e83e019fdfa'
    with tarfile.open(ar) as t:
        src=lambda k:next(t.extractfile(m).read().decode() for m in t.getmembers() if m.name.endswith('/Wct5/'+k+'.lean'))
        assert 'def N_HT : Nat := '+str(HT[0]) in src('Codebook')
        s=src('Scheme');assert 'sig.extractLsb\' OFF_CTR_FTS_BIT 28' in s
        b=src('Budgets');i=b.index('def htRemPosBound');ss=b[i:b.index('abbrev HtPos',i)]
        assert all(re.search(r'\| '+str(j)+r' => 2 \^ '+str(h),ss) for j,h in enumerate([42,33,24,16,8]))
    z=sum((-1)**j*math.comb(20,j)*math.comb(504-72*j+19,19)for j in range(8));assert z==HT[0]
    rows=[];union_num=0;scale=192
    for j,(rad,h) in enumerate(zip(RADICES,[256,42,33,24,16,8],strict=True)):
        n,d=FTS if not j else HT;block=118000 if not j else 45500;half=pow_upper(d-n,d,block)
        assert 2*half<=Q
        trials=rad*LOW;k=trials//block;res=k-h;assert res>128
        union_num+=1<<(scale-res)
        rows.append({'family':'message' if j==0 else 'HT'+str(j-1),'log2_positions':h,'trials':trials,'one_half_block':block,'dyadic_128_upper_numerator':str(half),'whole_half_blocks':k,'family_failure_at_most_2_to_minus':res})
    assert union_num*2**135<=1<<scale
    full=2**27476*55_000_000*10_000_000**5
    return {'official_checker':False,'hash_model':'independent values on the distinct counter frames, conditional on the promoted lower-tag data; union over messages and positions needs no independence across families','rank_space':CAP,'rank_bits':(CAP-1).bit_length(),'compacted_bytes':SIZE,'unrestricted_independent_tuples_bits':(full-1).bit_length(),'wire_components_bits':[128,212*129,20,6*20],'restricted_signing_only':True,'rows':rows,'union_numerator':union_num,'union_denominator_power':scale,'union_below_2_to_minus':135,'required_2_to_minus':128,'verification_blocks':2830,'allowed_blocks':SIZE*4121//5024,'allowed_cycles':SIZE*200,'original_sign_and_keygen_hash_unchanged':True}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);a=p.parse_args();v=bounds()
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps(v))
