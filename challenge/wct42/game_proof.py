"""Kernel-check the exact ranked/public-game coupling using the source-pinned VCVio projections."""
import argparse,hashlib,json,os,re,subprocess,sys,tarfile
from pathlib import Path
from images import HERE,ROOT,AR,sha
sys.path.append(str(ROOT/'wct'));from source import get,decl
NS='ShrincsGolfCandidate.CounterRank';OLD='ShrincsGolfCandidate.WctCompact'
def main():
    q=argparse.ArgumentParser();q.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');q.add_argument('--receipt',type=Path);a=q.parse_args()
    old=ROOT/'.cache/wct-wire-proof';c=ROOT/'.cache/rank42-lean';lean=str(a.lean.resolve());env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[c,old])))
    assert (old/'NativeOrganizer.olean').exists() and (c/(NS.replace('.','/')+'/Rank.olean')).exists(),'Run the shared VCVio and rank prerequisites first'
    for d in ['Wct5','WctCompact']:
        dest=c/'ShrincsGolfCandidate'/d;target=old/'ShrincsGolfCandidate'/d
        if not dest.exists():dest.symlink_to(target,target_is_directory=True)
        assert dest.resolve()==target.resolve()
    with tarfile.open(ROOT/'sources/golf-15a012a.tar.gz')as b,tarfile.open(AR)as n:
        exact={}
        for f,names in [('Wct5/Security/FiniteTable.lean','Programs signingOracle interact checkForgery game signingOracle_run count experiment IdealSecure security_of_ideal'),('ShrincsGolf/Security.lean','SigningSpec SigningLog Contains WithinLifetime Forgery Adversary')]:
            src,dst=get(b,f).decode(),get(n,f).decode()
            for name in names.split():
                x=decl(src,name);assert x==decl(dst,name);exact[name]=sha(x.encode())
    allnames={};mods={}
    def build(n,s,qual,ns):
        names=re.findall(r'^theorem (\w+)',s,re.M) if ns is None else ns
        m=c/(n.replace('.','/')+'.lean');m.parent.mkdir(parents=True,exist_ok=True);mods[n]=sha(s.encode());m.write_text(s+'\nset_option format.width 300\n'+''.join('#print axioms '+qual+'.'+k+'\n' for k in names))
        v=subprocess.run([lean,'-j','1','-M','545','-R',str(c),'-o',str(m.with_suffix('.olean')),str(m)],env=env,capture_output=True,text=True,timeout=32)
        if v.returncode or v.stderr or 'warning:' in v.stdout:raise RuntimeError(v.stdout+v.stderr)
        for k in names:
            l=next(z for z in v.stdout.splitlines() if "'"+qual+'.'+k+"'" in z);ax=l.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in l else [];assert set(ax)<={'propext','Classical.choice','Quot.sound'};allnames[k]=ax
    source=lambda n:(HERE/(n+'.lean')).read_text()
    build(NS+'.Game',source('Game'),NS+'.Protocol',None)
    src=source('Authority');src='import NativeOrganizer\n'+src[src.index('namespace '+OLD):];src=src.replace('abbrev secretDraw :','variable [NativeDraw]\nabbrev secretDraw :');src=src.replace('theorem official_handlers','omit [NativeDraw] in\ntheorem official_handlers');build(NS+'.Authority',src,OLD,None)
    p=source('PublicGame');p=p[:p.index('/-- The observer')].replace('variable [Codec42]','variable [Codec42] [NativeDraw]')+'end '+NS+'.Protocol\n'
    # rankedOf42 itself does not use the draw. The live organizer uses the actual uniform tape.
    build(NS+'.PublicGame',p,NS+'.Protocol',None)
    s=source('Secure').replace('open ShrincsGolf ShrincsGolfCandidate.Wct5.Scheme ', 'open ShrincsGolf ').replace('import ShrincsGolfCandidate.Wct5.Security.BlindBound\n','');s=s[:s.index('theorem actual_secure42')].replace('theorem actual_game42','variable [NativeDraw] in\ntheorem actual_game42')+'end '+NS+'\n';build(NS+'.Secure',s,NS,None)
    r={'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),'official_checker':False,'original_declarations_sha256':exact,'modules_sha256':mods,'theorems':allnames,'scope':'Exact WCT5-H42 game and logging definitions, actual VCVio free effect tree and Mathlib writer semantics (shared source projections), any common secret draw. Complete concrete 3,452-byte game equals reduced 3,453-byte game as an effect tree; any observation thereof, including an arbitrary cache and counter, therefore agrees. Full-project IdealSecure instantiation and image linkage remain separate.'}
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'native_facts':len(allnames),'official_checker':False}))
if __name__=='__main__':main()
