"""Check branchwise honest-signing equality on the genuine VCVio HashSpec free oracle tree."""
import argparse,json,os,re,subprocess,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import sha,decl,get
from interaction_proof import N
W='ShrincsGolfCandidate.Wct5'
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');ap.add_argument('--receipt',type=Path);a=ap.parse_args()
    c=ROOT/'.cache/wct-wire-proof';lean=str(a.lean.resolve());env=dict(os.environ,LEAN_PATH=str(c));assert sha(ARCH.read_bytes())==PIN
    with tarfile.open(ARCH) as t:s,pa,co=[get(t,'Wct5/'+x+'.lean').decode() for x in ('Scheme','Params','Codebook')]
    items={};mods={};facts={}
    def dd(x,n):
        v=decl(x,n);items[n]=sha(v.encode());return v
    t='import '+N+'.Fields\nimport '+N+'.Counted\nnamespace '+W+'\n'+dd(pa,'WCT_K')+dd(pa,'ansNode')+'end '+W+'\nnamespace '+W+'.Codebook\n'
    for n in ('GoodDigest','extractWctCoord','decodeHMsg'):t+=dd(co,n)
    t+='end '+W+'.Codebook\nopen ShrincsGolf OracleSpec '+W+'\n'
    t+=r'''
class NativeSignStages where
  prf : BitVec 128 → Message → Query
  hmsg : Nat → BitVec 128 → Message → Query
  forest : Nat → List Node → Query
  wct : BitVec 128 → Nat → (Fin 5 → Fin 2048 × Fin 8192) → Nat → List Node → List Node → OracleComp HashSpec (List Node × List Node)
  ht : BitVec 128 → Nat → Nat → Node → List Node → List (BitVec 24) → OracleComp HashSpec (Option (List Node × List (BitVec 24)))
namespace ShrincsGolfCandidate.Wct5.Wire
abbrev wirePrfMsg [NativeSignStages] := NativeSignStages.prf
abbrev wireHMsg [NativeSignStages] := NativeSignStages.hmsg
abbrev wireForestRoot [NativeSignStages] := NativeSignStages.forest
end ShrincsGolfCandidate.Wct5.Wire
namespace ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Wire ShrincsGolfCandidate.Wct5.Codebook
def signWctLoop [NativeSignStages] := NativeSignStages.wct
def signHtLoop [NativeSignStages] := NativeSignStages.ht
'''
    for n in ('hQuery','skPrfOf','skSeedOf','searchLoop'):t+=dd(s,n)
    t+='variable [NativeSignStages]\n'+dd(s,'signIdeal')+'end '+W+'.Scheme\n'
    src=(LOCAL/'Leaves.lean').read_text();ts='import NativeSignTree\n'+src[src.index('namespace '+N):].replace('theorem signed_leaves','variable [NativeSignStages]\ntheorem signed_leaves')
    for mod,txt,names in [('NativeSignTree',t,[]),(N+'.Leaves',ts,re.findall(r'^theorem (\w+)',src,re.M))]:
        mods[mod]=sha(txt.encode());f=c/(mod.replace('.','/')+'.lean');f.write_text(txt+'\nset_option format.width 260\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in names))
        v=subprocess.run([lean,'-j','1','-M','520','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=35)
        if v.returncode or v.stderr or 'warning:' in v.stdout:raise RuntimeError(v.stdout+v.stderr)
        for n in names:
            l=next(z for z in v.stdout.splitlines() if "'"+N+'.'+n+"'" in z);ax=l.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in l else [];assert set(ax)<={'propext','Classical.choice','Quot.sound'};facts[n]=ax
    out={'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),'official_checker':False,'native_module_sha256':mods,'source_sha256':sha(src.encode()),'original_declarations_sha256':items,'theorems':facts,'scope':'Actual VCVio free OracleComp HashSpec, real primitive hQuery, verbatim original bounded search, successful signer control, digest decoder and signature encoder. All hash-frame values and both entire forest/HT effect trees are universally quantified. Checks equality of entire honest sign-then-verify trees for every continuation on the expanded compact encoding, including failure; no fixed-oracle consistency restriction is needed.'}
    if a.receipt:a.receipt.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'native_all_branch_facts':len(facts),'official_checker':False}))
if __name__=='__main__':main()
