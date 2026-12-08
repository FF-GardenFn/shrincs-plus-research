"""Cross-check independent mathematical signing, verification, and full oracle transcripts."""
import argparse,hashlib,json
from pathlib import Path
import reference as r
from codec import pack,expand
D=Path(__file__).resolve().parent;V=D/'vectors'
def check(write,verify_only):
    vectors=json.loads((V/'receipt.json').read_text())['vectors'];out={}
    def agree(h,t):
        assert (h.calls,h.blocks,h.trace.hexdigest())==(t['calls'],t['compressions'],t['ordered_query_sha256'])
        return {'calls':h.calls,'compressions':h.blocks,'ordered_query_sha256':h.trace.hexdigest()}
    for n,p in vectors.items():
        sk,pk,m=[bytes.fromhex(p[k]) for k in ('synthetic_secret','public_key','message')]
        x=(V/(n+'.sig')).read_bytes();y=(V/(n+'.wct5.sig')).read_bytes()
        t=p['traces'];a={}
        if not verify_only:
            h=r.Oracle();assert r.keygen(h,sk)==pk;a['keygen']=agree(h,t['keygen'])
            h=r.Oracle();yy=r.base_sign(h,sk,m);assert yy==y and pack(yy)==x;a['sign']=agree(h,t['sign'])
        def ver(nm,pub,msg,sg,want,digest=None):
            h=r.Oracle(digest);assert r.verify(h,pub,msg,sg)==want
            a[nm]=agree(h,t[nm])
        ver('valid',pk,m,x,True)
        def flip(b,i,k):return b[:i]+bytes([b[i]^k])+b[i+1:]
        ver('bad_pk',flip(pk,1,128),m,x,False);ver('bad_message',pk,flip(m,8,128),x,False)
        for idx,mask in [(0,128),(16,1),(3552,1),(3579,32),(3579,64),(3579,128),(3583,128),(3597,128)]:
            ver('changed_%d_%d'%(idx,mask),pk,m,flip(x,idx,mask),False)
        for name,byte in [('ones',255),('zero',0)]:ver(name,pk,m,x,False,lambda q:bytes([byte])*32)
        for bad in [x[:-1],x+b'z']:assert not r.verify(r.Oracle(),pk,m,bad)
        assert expand(x)==y;out[n]=a
    res={'official_checker':False,'full_mathematical_signer':not verify_only,'sha256_source':hashlib.sha256((D/'reference.py').read_bytes()).hexdigest(),'matches':out}
    if write and not verify_only:(V/'reference.json').write_text(json.dumps(res,indent=2)+'\n')
    if not write and not verify_only:assert json.loads((V/'reference.json').read_text())==res
    print(json.dumps({'full_signer':not verify_only,'verified_vectors':len(out),'matched_sha256_traces':sum(len(t) for t in out.values())}))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--write',action='store_true');ap.add_argument('--verify-only',action='store_true');a=ap.parse_args();check(a.write,a.verify_only)
