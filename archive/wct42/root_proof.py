"""Recheck actual chain/leaf/tree/forest code and canonical-path completeness in native Lean.
The public table split stays in the original names; frame constructors and choice of bounded
codewords are generalized, never the tree builder, forest or honest signer.
"""
import argparse,json,os,re,subprocess,sys,tarfile
from pathlib import Path
from images import ROOT,HERE,AR,PIN,sha
sys.path.append(str(ROOT/'wct'));from source import get,decl
N='ShrincsGolfCandidate.CounterRank';W='ShrincsGolfCandidate.Wct5'
def parent_roots():
    with tarfile.open(AR)as t:b=get(t,'Wct5/Budgets.lean').decode()
    names='evalWithAnswerFn_treehashM_fst_eq_root canonWctRoot_eq canonForestRoot_eq canonHtTreeRoot_eq canonHtCurRoot_zero canonHtCurRoot_succ list_step_helper evalWithAnswerFn_bind_treehash evalWithAnswerFn_signWctLoop_roots evalWithAnswerFn_keygenIdeal_exists'
    s='import '+W+'.Budgets\nnamespace '+N+'.ParentRoots\nopen ShrincsGolf OracleComp '+W+' '+W+'.Codebook '+W+'.Wire '+W+'.Scheme '+W+'.Budgets\n'
    for k in names.split():s+=decl(b,k).replace('private theorem ','theorem ',1)
    return s+'end '+N+'.ParentRoots\n'
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');ap.add_argument('--receipt',type=Path);a=ap.parse_args();lean=str(a.lean.resolve())
    assert sha(AR.read_bytes())==PIN
    c=ROOT/'.cache/rank42-concrete';walk=ROOT/'.cache/rank42-walk';share=ROOT/'.cache/wct-wire-proof';c.mkdir(exist_ok=True)
    for name in ('Rank','Fields'):
        f=c/N.replace('.','/')/(name+'.olean');src=walk/N.replace('.','/')/(name+'.olean')
        f.parent.mkdir(parents=True,exist_ok=True)
        if not f.exists():f.symlink_to(src)
        assert f.resolve()==src.resolve()
    for name in ('Wct5','WctCompact'):
        f=c/'ShrincsGolfCandidate'/name;src=share/'ShrincsGolfCandidate'/name
        if not f.exists():f.symlink_to(src,target_is_directory=True)
        assert f.resolve()==src.resolve()
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[c,walk,share])));orig={};mods={};facts={}
    def ds(s,names):
        out=''
        for n in names.split():x=decl(s,n);orig[n]=sha(x.encode());out+=x
        return out
    def build(n,s,names=(),qual=''):
        f=c/(n.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);mods[n]=sha(s.encode());f.write_text(s+'\nset_option format.width 300\n'+''.join('#print axioms '+qual+'.'+k+'\n'for k in names))
        r=subprocess.run([lean,'-j','1','-M','560','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=42)
        if r.returncode or r.stderr or 'warning:'in r.stdout:raise RuntimeError(r.stdout+r.stderr)
        for k in names:
            l=next(z for z in r.stdout.splitlines()if "'"+qual+'.'+k+"'"in z);xs=l.split('axioms: [',1)[1][:-1].split(', ')if 'axioms: ['in l else [];assert set(xs)<={'propext','Classical.choice','Quot.sound'};facts[qual+'.'+k]=xs
    with tarfile.open(AR) as t:
        pa,sc,co,bd=[get(t,'Wct5/'+n+'.lean').decode()for n in ('Params','Scheme','Codebook','Budgets')]
    origWalk=(walk/'NativeRankWalk.lean').read_text();s=origWalk[:origWalk.index('class NativeStageOps')]
    s+='namespace '+W+'\n'+ds(pa,'HT_W WCT_HC WCT_LC WCT_WC mkNode seedNode')+'end '+W+'\nnamespace '+W+'.Codebook\n'+ds(co,'WctDigits')+'end '+W+'.Codebook\n'
    s+='''
class NativeFrames42 where
  wireF : Bool → Nat → Nat → Nat → Nat → Nat → Node → Query
  wireH : Bool → Nat → Nat → Nat → Nat → Node → Node → Query
  wirePrf : Bool → Nat → Nat → Nat → Nat → BitVec 128 → Query
  wireWctLeaf : Nat → Nat → Nat → List Node → Query
  wireWotsLeaf : Nat → Nat → Nat → List Node → Query
  wireHWots : Nat → Nat → Nat → Nat → Node → Query
  wirePrfMsg : BitVec 128 → Message → Query
  wireHMsg : Nat → BitVec 128 → Message → Query
  wireForestRoot : Nat → List Node → Query
  decodeWots : BitVec 256 → Option WotsDigits
  wctUnrank : Fin WCT_M → WctDigits
namespace ShrincsGolfCandidate.Wct5.Wire
'''
    for k in 'wireF wireH wirePrf wireWctLeaf wireWotsLeaf wireHWots wirePrfMsg wireHMsg wireForestRoot'.split():s+='abbrev '+k+' [NativeFrames42] := NativeFrames42.'+k+'\n'
    s+='end '+W+'.Wire\nnamespace '+W+'.Codebook\n'
    for k in ('decodeWots','wctUnrank'):s+='abbrev '+k+' [NativeFrames42] := NativeFrames42.'+k+'\n'
    s+='end '+W+'.Codebook\nnamespace '+W+'.Scheme\nopen '+W+'.Wire\n'
    s+=ds(sc,'hQuery')+'theorem evalWithAnswerFn_hQuery (h : Hash) (q : Query) : evalWithAnswerFn h (hQuery q)=h q := rfl\n'+ds(sc,'searchLoop skPrfOf skSeedOf validSaveV')+'variable [NativeFrames42]\n'
    s+=ds(sc,'chainM chainM_add chainWithSave leafM treehashM authClimbM verifyTreeM keygenIdeal signWctLoop signHtLoop signIdeal')+'end '+W+'.Scheme\n';build('NativeActualTrees',s)
    s='import NativeActualTrees\nnamespace '+W+'.Scheme\nopen ShrincsGolf OracleComp '+W+' '+W+'.Codebook '+W+'.Wire\nvariable [NativeFrames42]\nset_option maxHeartbeats 850000\n'
    for k in 'evalWithAnswerFn_authClimbM_append evalWithAnswerFn_goChains_append evalWithAnswerFn_goChains_rev evalWithAnswerFn_leafM_spec evalWithAnswerFn_treehashM_spec'.split():s+=ds(sc,k)
    # Core-only equivalents of Mathlib's local tactics. Eval-pure is a simp
    # theorem in the full imports. All logical statements remain unchanged.
    s=s.replace('set_option maxHeartbeats 850000','set_option maxHeartbeats 850000\nattribute [local simp] evalWithAnswerFn_pure')
    s=re.sub(r'^( +)set ',r'\1let ',s,flags=re.M).replace('pow_succ','Nat.pow_succ').replace('pow_zero','Nat.pow_zero').replace('; ring]', '; ac_rfl]')
    s=s.replace('List.reverse_reverse, he0]','List.reverse_reverse, mid0, e0, he0]').replace('List.reverse_reverse, he1]','List.reverse_reverse, mid1, e1, he1]')
    s=s.replace('(by simp [heq])','(by simp [heq,s0,s1,ans])')
    s=s.replace('evalWithAnswerFn_pure, heq, true_and]','evalWithAnswerFn_pure, heq, s0, ans, true_and]')
    s=s.replace('dsimp only; split_ifs <;> rfl','by_cases a : tl / 2^height = 2*base <;> by_cases b : tl / 2^height = 2*base+1 <;> simp [a,b]')
    s=s.replace('attribute [local simp] evalWithAnswerFn_pure','attribute [local simp] evalWithAnswerFn_pure\nset_option linter.unusedSimpArgs false')
    s=s.replace('evalWithAnswerFn_pure, heq, s0, ans, true_and]','evalWithAnswerFn_pure, heq, true_and]',1)
    s=s.replace('· rw [hfst]\n      simp only [evalWithAnswerFn_pure, root]', '· refine hfst.trans ?_\n      simp only [evalWithAnswerFn_pure, root,resL,resR]')
    build('NativeTreeCorrect',s+'end '+W+'.Scheme\n',['evalWithAnswerFn_leafM_spec','evalWithAnswerFn_treehashM_spec'],W+'.Scheme')
    s='import NativeTreeCorrect\nnamespace '+W+'.Budgets\nopen ShrincsGolf OracleComp '+W+' '+W+'.Codebook '+W+'.Wire '+W+'.Scheme\n'+ds(bd,'htRemPosBound HtPos')+'variable [NativeFrames42]\n'+ds(bd,'treehashRoot canonWctRoot canonForestRoot canonHtTreeRoot canonHtCurRoot')+'end '+W+'.Budgets\n';build('NativeRootDefs',s)
    p=parent_roots().replace('import '+W+'.Budgets','import NativeRootDefs').replace('theorem evalWithAnswerFn_treehashM_fst_eq_root','variable [NativeFrames42]\ntheorem evalWithAnswerFn_treehashM_fst_eq_root',1)
    p=p.replace('variable [NativeFrames42]','variable [NativeFrames42]\nattribute [local simp] evalWithAnswerFn_pure').replace('theorem list_step_helper','omit [NativeFrames42] in\ntheorem list_step_helper')
    build(N+'.ParentRoots',p,['evalWithAnswerFn_signWctLoop_roots','evalWithAnswerFn_treehashM_fst_eq_root','evalWithAnswerFn_keygenIdeal_exists'],N+'.ParentRoots')
    for n in ['Search','SignGood','CanonicalCore','Canonical']:
        s=(HERE/(n+'.lean')).read_text();s=s.replace('import '+W+'.Budgets','import NativeRootDefs');s='import NativeRootDefs\n'+s
        if n=='Search':s=s.replace('def frame42','variable [NativeFrames42]\ndef frame42',1)
        if n=='SignGood':s=s.replace('def nonce42','variable [NativeFrames42]\ndef nonce42',1)
        if n=='CanonicalCore':s=s.replace('/-- Six finite','variable [NativeFrames42]\n/-- Six finite',1)
        if n=='Canonical':s=s.replace('theorem forest_parent42','variable [NativeFrames42]\ntheorem forest_parent42',1)
        build(N+'.'+n,s,re.findall(r'^theorem (\w+)',s,re.M),N)
    v={'official_checker':False,'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),'original_declarations_sha256':orig,'module_sources_sha256':mods,'theorems':facts,'scope':'Actual recursive chain, keygen tree, optional saved chain, Merkle traversal, forest signer and full signIdeal from #117. Frame constructors and bounded codeword extraction are universal; original leaf/tree correctness proof checked. For every fixed oracle, success in the stated finite canonical families implies an original honest signature which packs. Global table probability and machine linkage are separate.'}
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps({'native_canonical_tree_facts':len(facts),'official_checker':False}))
if __name__=='__main__':main()
