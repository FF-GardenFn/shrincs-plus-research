"""Check actual patched CodeAt witnesses and complete original polymorphic BuildTreeLayout."""
import argparse,json,os,re,subprocess,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import decl,get,sha
N='ShrincsGolfCandidate.WctCompact';U='ShrincsGolfCandidate.Wct5.Machine'
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args();lean=str(a.lean.resolve());c=ROOT/'.cache/wct-machine-proof';env=dict(os.environ,LEAN_PATH=str(c))
    assert sha(ARCH.read_bytes())==PIN and sha((LOCAL/'Core.lean').read_bytes())==json.loads((LOCAL/'evidence/core.json').read_text())['source_sha256']
    with tarfile.open(ARCH) as t:rv,im,he,bt,vt=[get(t,'Wct5/Machine/'+f+'.lean').decode() for f in ('Rv','Images','Helpers','BuildTree','VerTree')]
    pieces={};mods={};facts={};op='open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 '+U+'.Rv '+U+'.Images\n'
    def take(s,n):
        x=decl(s,n);pieces[n]=sha(x.encode());return x
    rs=(LOCAL/'Routines.lean').read_text();codes='runChainCode writeSigNodeCode buildWctCntCode wctUnrankCode decodeWotsCode readSigNodeCode'.split()
    text='import '+N+'.Core\nset_option maxRecDepth 8192\nnamespace '+U+'.Images\n'
    for n in sorted(set(re.findall(r'(?:SG|VR)_PC_\w+',rs))):text+=take(im,n)
    text+='end '+U+'.Images\nnamespace '+U+'.Rv\n'+op+take(rv,'getElem?_of_prefix_drop')+take(rv,'CodeAt.fetch')+'end '+U+'.Rv\nnamespace '+U+'.Helpers\n'+op
    for n in ['CodeAt.of_take','Steps.of_jal_ra']+codes+sorted(set(re.findall(r'codeAt_\w+_(?:sign|verify)',rs)) - {'codeAt_verTree_verify'}):text+=take(he,n)
    text+='end '+U+'.Helpers\nnamespace '+U+'.VerTree\n'+op+'open '+U+'.Helpers\n'
    a0=vt.index('def verTreeCode :');v=vt[a0:vt.index('\n]',a0)+2]+'\n';pieces['verTreeCode']=sha(v.encode());text+=v
    for n in ('verTreeCode_len','verTreeCode_take_eq','codeAt_verTree_verify'):text+=take(vt,n)
    text+='end '+U+'.VerTree\nnamespace '+U+'.BuildTree\n'+op+'open '+U+'.Helpers\n'
    for n in ['btSeg'+str(i) for i in range(4)]+['BuildTreeLayout','Steps.of_jal_ra_at','buildTreeLayout_sign']:text+=take(bt,n)
    text+='end '+U+'.BuildTree\n'
    for mod,data,record in [('NativeRoutines',text,False),(N+'.Routines','import NativeRoutines\n'+rs[rs.index('namespace '+N):],True)]:
        mods[mod]=sha(data.encode());names=re.findall(r'^theorem (\w+)',data,re.M) if record else []
        f=c/(mod.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_text(data+'\nset_option format.width 260\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in names))
        r=subprocess.run([lean,'-j','1','-M','600','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,text=True,capture_output=True,timeout=38)
        if r.returncode or r.stderr or 'warning:' in r.stdout:raise RuntimeError(r.stdout+r.stderr)
        for n in names:
            row=next(l for l in r.stdout.splitlines() if "'"+N+'.'+n+"'" in l);axs=row.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in row else [];assert set(axs)<={'propext','Classical.choice','Quot.sound'};facts[n]=axs
    res={'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),'official_checker':False,'original_declaration_sha256':pieces,'native_module_sha256':mods,'theorems':facts,'scope':'Exact upstream subroutine PC constants, arrays, actual CodeAt witnesses and all eleven fields of the original BuildTreeLayout structure for the compact signer, including its five call instructions. Verifier tree segment and shared helpers use exact original words. This allows reuse of polymorphic proofs but is not a full master-program certificate.'}
    if a.receipt:a.receipt.write_text(json.dumps(res,indent=2)+'\n')
    print(json.dumps({'native_routine_facts':len(facts),'original_declarations':len(pieces),'official_checker':False}))
if __name__=='__main__':main()
