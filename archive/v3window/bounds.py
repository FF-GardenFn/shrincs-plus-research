"""Conservative *conditional* cycle bound for the generated verifier regions; no timing samples."""
import argparse,json,struct,tarfile
from assemble import HERE,ROOT,orig,tail,probe
from screen import IMG,REV,sha
from codec import WINDOW

def signed(x,n):return x-(1<<n) if x&(1<<(n-1)) else x
def ordinary(w):
    if w==0x73:return 0                 # account for HASH and HALT separately
    return 4 if w&127 in (51,59) and w>>25==1 else 1
def backedges(words):
    out=[]
    for i,w in enumerate(words):
        op=w&127
        if op==0x63:
            off=signed(((w>>31)<<12)|(((w>>7)&1)<<11)|(((w>>25)&63)<<5)|(((w>>8)&15)<<1),13)
        elif op==0x6f:
            off=signed(((w>>31)<<20)|(w&0xff000)|(((w>>20)&1)<<11)|(((w>>21)&1023)<<1),21)
        else:
            assert op!=0x67,'unaccounted indirect jump';continue
        target=i+off//4
        if 0<=target<=i:out.append((i,target))
    return out
def result():
    parent=orig()['verify'];t=tail('verify',parent)
    f=probe(t.start+len(t.w),'fts',76);w=probe(f.start+len(f.w),'wots',773)
    literal=(HERE/'images/verify.code').read_bytes()
    for a in (t,f,w):
        assert struct.pack('<%dI'%len(a.w),*a.w)==literal[4*a.start:4*(a.start+len(a.w))]
    ts,fs,ws=(backedges(a.w) for a in (t,f,w))
    assert [b for _,b in ts]==[t.labels['bar'+str(k)] for k in (4,3,2,1)]
    assert [b for _,b in fs]==[f.labels['try']]
    assert [b for _,b in ws]==[w.labels['digits'],w.labels['try']]
    def cost(a):return sum(ordinary(s) for s in a.w)
    def span(a,edge):j,i=edge;return sum(map(ordinary,a.w[i:j+1]))
    # At b=k-1 the binomial is zero, hence the successful branch is compulsory.
    # Between tests the candidate decrements b on each failed test and once per selected bar.
    # Recompute all 3,876 possible ranks, independent of the signer / random oracle.
    from math import comb
    worst=0
    for rank in range(3876):
        n=18;failed=0
        for k in (4,3,2,1):
            while comb(n,k)>rank:n-=1;failed+=1
            assert n>=k-1
            rank-=comb(n,k);n-=1
        assert rank==0;worst=max(worst,failed)
    assert worst==15
    pre=1+cost(t)+worst*max(span(t,e) for e in ts)+1 # entry jump; include one potential failure HALT
    fts=WINDOW[0]*cost(f)
    attempts=sum(WINDOW[1:]);maxdigits=11
    digits=span(w,ws[0])
    wots=attempts*(cost(w)+(maxdigits-1)*digits)
    extra=130*sum(k-1 for k in WINDOW)
    supplement=pre+fts+wots+extra
    with tarfile.open(IMG) as tar:
        buf=tar.extractfile(next(m for m in tar.getmembers() if m.name.endswith('/V3/Compact2943/VerifyTight.lean'))).read()
    assert b'c + 1 \xe2\x89\xa4 542000' in buf
    bound=542000+supplement
    assert bound<=588400
    return dict(parent=REV,verify_sha256=sha(literal),parent_tight_proof_sha256=sha(buf),source_sha256=sha((HERE/'bounds.py').read_bytes()),command='python3 -B v3window/bounds.py --receipt v3window/bounds.json',
        static_words={k:len(a.w) for k,a in [('entry',t),('fts',f),('wots',w)]},internal_backward_edges={k:[(a.start+i,a.start+j) for i,j in ee] for k,a,ee in [('entry',t,ts),('fts',f,fs),('wots',w,ws)]},all_ranks=3876,maximum_failed_bar_tests=worst,per_digit_loop_cycles=digits,
        region_budgets=dict(entry_including_jump_and_possible_halt=pre,fts_ordinary=fts,wots_ordinary=wots,extra_hash_cycles=extra),supplement=supplement,old_core_upper=542000,conditional_upper=bound,limit=588400,
        assumptions=['Exact changed core traversal, after erasing inserted work, costs at most 542000. Parent theorem is for 746, not 762.',
        'First-hit bounds (8,8,4,4,4), radix arithmetic and both digest limits hold at the literal loop entries. Each WOTS half has at most 11 base-w digits; at least one division per iteration until both halves are zero.',
        'Saved registers and scratch are disjoint from live core; each successful digest is reused. Parent HASH for one attempt per visited site is already included in core cycles.'],
        scope='Upper arithmetic under the enumerated bridge obligations. The full machine-to-model bridge and official worst-case proof are open.',official_checker=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=__import__('pathlib').Path);a=p.parse_args();r=result()
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({k:r[k] for k in ('region_budgets','supplement','old_core_upper','conditional_upper','limit')}))
