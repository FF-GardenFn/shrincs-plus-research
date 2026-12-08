"""Local raw RV control and memory audit. The original WCT tree-core proof must still be re-elaborated."""
import argparse,json,struct
from functools import lru_cache
from pathlib import Path
from codec import HERE,ROOT,V,SIZE
from images import originals,sha,I,R,S,B,J
from adapter_solver import branch,jump
from arithmetic import run as numbers
def words(mode):return [i[0]for i in struct.iter_unpack('<I',(HERE/'images'/(mode+'.code')).read_bytes())]
def price(w):return 4 if (w&127,w>>25)==(51,1) else 1
def wire_paths(ws,old,mode):
    hole=0 if mode=='verify'else 208
    @lru_cache(None)
    def visit(i):
        if mode=='verify' and i==1:return {'handoff':0}
        w=ws[i];op=w&127
        if w==115:
            assert ws[i-2:i]==[0x100293,0x100513] or mode=='sign'
            return {'reject'if ws[i-2:i]==[0x100293,0x100513]else 'success':1}
        targets=([i+jump(w)//4]if op==111 else ([i+1,i+branch(w)//4]if op==99 else [i+1]))
        assert all(t==1 or t>i for t in targets);out={}
        for t in targets:
            for n,v in visit(t).items():out[n]=max(out.get(n,0),price(w)+v)
        return out
    return visit(hole)
def helper_cost(ws,start,stop,loop=None):
    # Control pass: conditional branches may take either path, except the audited ten-iteration
    # loop whose sole induction update is ADDI x29,x29,1 with test signed x29<10.
    @lru_cache(None)
    def calc(i,t):
        assert start<=i<stop
        w=ws[i];o=w&127;c=price(w)
        if w==0x8067:return c
        if o==99:
            dest=i+branch(w)//4
            if dest<=i:
                assert loop and (dest,i)==loop
                return c+calc(dest,t+1) if t<10 else c+calc(i+1,t)
            return c+max(calc(dest,t),calc(i+1,t))
        assert o not in (111,115,103)
        return c+calc(i+1,t)
    return calc(start,1)
def retry(ws,site,start,setup,helper,entry,shift):
    base=6 if shift==24 else 7
    assert ws[site]==J(0,4*(entry-site))
    exp=[B(0,10,0,8),J(0,4*(site+1-entry-1)),(1<<12)|(base<<7)|55,I(3,3,28,base,0),
         I(19,5,29,28,shift),I(19,7,29,29,7),I(19,0,30,0,7),B(0,29,30,4*(179-(entry+7))),
         I(19,0,30,0,1),I(19,1,30,30,shift),R(0,0,28,28,30),S(3,base,28,0),J(0,4*(setup-entry-12))]
    assert ws[entry:entry+13]==exp
    assert ws[site-2]==115 and ws[site-1]==J(1,4*(start-(site-1)))
    warm=ws[setup:site-2];assert all(x&127 in (19,55)for x in warm)
    # Extra failed pass: saved hash boot (no ECALL yet), HASH, original JAL+gate, replaced
    # conditional at site and 12 retry words. Per stage add a final 2-cycle branch redirection.
    # Stop-on-eighth-failure jumps to the original reject from inside the same bound.
    return {'helper_worst_cycles':helper,'setup':len(warm),'failed_extra_cycle_ceiling':len(warm)+130+1+helper+1+12,'success_or_terminal_surcharge':12,'window':8}
def audit():
    stats=numbers();old=originals();im=words('verify');sg=words('sign');k=words('keygen')
    assert k==old['keygen'] and [(i,w) for i,w in enumerate(im[:len(old['verify'])]) if w!=old['verify'][i]]==[(i,im[i])for i in [0,29,161,453]]
    assert [i for i,w in enumerate(sg[:len(old['sign'])]) if w!=old['sign'][i]]==[208,332]
    assert sg[332]==im[453]==I(19,0,30,0,V)
    assert im[439]==I(19,0,29,0,0) and im[440]==I(19,0,30,0,10) and im[451]==I(19,0,29,29,1) and im[452]==B(4,29,30,-40)
    # The loop body writes its index only at word 451; consumes two 64-bit words with exactly 10 digits each.
    assert all((w&127) in (35,99) or (w>>7&31)not in (29,30)for w in im[441:451])
    f=retry(im,29,459,22,helper_cost(im,459,488),29+jump(im[29])//4,32)
    h=retry(im,161,425,154,helper_cost(im,425,459,(442,452)),161+jump(im[161])//4,24)
    vw=wire_paths(im,old['verify'],'verify');sw=wire_paths(sg,old['sign'],'sign')
    prior=27+130+510000+1
    C=prior+(vw['handoff']-1)+7*(f['failed_extra_cycle_ceiling']+5*h['failed_extra_cycle_ceiling'])+6*12
    assert C<690000 and sw['success']<200
    A=4*(len(sg)+len(im)+len(k));score=(SIZE<<26)+A
    return {'official_checker':False,'S':SIZE,'A':A,'C_declared':690000,'arithmetic_score':score,'image_bytes':[4*len(x)for x in (k,sg,im)],'wire_sign':sw,'wire_verify':vw,'message_retry':f,'wots_retry':h,'max_verifier_blocks':stats['max_blocks'],'allowed_blocks':stats['allowed_blocks'],'core_cycle_anchor':prior,'derived_verification_cycle_upper':C,'sign_cycle_upper':1+52500+21+130+46000000000+1+max(sw.values())-1,'keygen_image_identical':True,'scope':'Local resource derivation: exact sizes, acyclic wire paths and prices, bounded hash gates including ten digit iterations and eight probes, based on literal retry targets and headers. The source parent budgets its valid WOTS tree loop by total chain steps (495≤504). Core bounds, early failures, calls and continuation transfer at the new code addresses still require a full official Lean proof.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);a=p.parse_args();v=audit()
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps(v))
