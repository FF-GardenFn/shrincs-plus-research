"""Emit a reviewable organizer-format source tree. An unfinished Certificate is never exported."""
import argparse,json,re,tarfile
from pathlib import Path
from codec import HERE,ROOT
from images import AR,PIN,sha
from image_window import image_source
from prove_window import N,O,combinatorial,numbers
from arithmetic import run as arithmetic
from security_source import occupancy,blind

def review_sources():
    assert sha(AR.read_bytes())==PIN;files={}
    def mod(k,s): files[k.replace('.','/')+'.lean']=s
    names=['Params','Codebook','Wire','Scheme','Machine/Images','Machine/Rv','WctTriples','Security/FiniteTable','Security/Circuit','Security/WctOccupancy','Security/BlindGame','Security/BlindBound']
    with tarfile.open(AR)as t:
        for name in names:
            k='ShrincsGolfCandidate/Wct5/'+name+'.lean'
            m,=[m for m in t if m.isfile() and m.name.endswith('/submission/'+k)]
            s=t.extractfile(m).read().decode()
            if name=='Params':
                for a,b in [('V = 504','V = 495'),('Nat := 504','Nat := 495'),('Nat := 2830','Nat := 2785')]:
                    assert a in s;s=s.replace(a,b)
            if name=='Codebook':
                old='5191276401416281133349136497102760';assert s.count(old)>=2
                s=s.replace(old,str(arithmetic()['HT_accepted_128bit_words'])).replace('V = 504','V = 495').replace('dpWotsFast_20_504','dpWotsFast_20_495')
            if name=='Scheme':
                assert '519 * rem' in s and '519 * (rem + 1)' in s
                s=s.replace('519 * rem','510 * rem').replace('519 * (rem + 1)','510 * (rem + 1)')
            if name=='Security/WctOccupancy':s=occupancy(s)
            if name=='Security/BlindBound':s=blind(s)
            # Only the byte-identical key generator is used from the parent Images file.
            files[k]=s
    for n in ('Rank','Tail'):mod(O+'.'+n,(ROOT/'wct42'/(n+'.lean')).read_text())
    mod(N+'.First',(ROOT/'packed/FirstSuccess.lean').read_text().split('#print axioms')[0].removeprefix('prelude\n'))
    for n in ('Wire','Recovery','Ideal','Lift','Submission'):mod(N+'.'+n,(HERE/(n+'.lean')).read_text())
    mod(N+'.Images',image_source());mod(N+'.Numbers',numbers())
    # Include exactly the kernel-checked gate modules in the review tree.
    for path in [HERE/'Retry.lean',HERE/'CounterStep.lean',*sorted((HERE/'retry_sources').glob('*.lean'))]:
        mod(N+'.'+path.stem,path.read_text())
    core,raw=combinatorial().split('private def row0',1);C=N+'.CodebookCheck';prev=N+'.Codebase'
    mod(prev,core+'end '+C+'\n')
    row_src,final=('private def row0'+raw).split('theorem changed_codebook',1)
    for j,t in enumerate(x for x in re.split(r'(?=private def row\d+ :?)',row_src) if x.strip()):
        name=N+'.CodeRow'+str(j)
        mod(name,'import '+prev+'\nnamespace '+C+'\nset_option maxRecDepth 8192\nset_option maxHeartbeats 1000000\n'+t.replace('private def ','def ').replace('private theorem ','theorem ')+'end '+C+'\n');prev=name
    mod(C,'import '+prev+'\nnamespace '+C+'\nset_option maxRecDepth 8192\ntheorem changed_codebook'+final)
    mod('Solution','''import ShrincsGolfCandidate.Window42.Submission
import ShrincsGolfCandidate.Window42.Retry
import ShrincsGolfCandidate.Window42.Lift
import ShrincsGolfCandidate.Wct5.Security.BlindBound
import ShrincsGolfCandidate.Window42.Recovery
import ShrincsGolfCandidate.Window42.Numbers
namespace ShrincsGolf.Challenge
def submission : ShrincsGolf.Submission := ShrincsGolfCandidate.Window42.submission
theorem signature_bytes : submission.sizes.signature=3450 := ShrincsGolfCandidate.Window42.signature_bytes
theorem layout_offsets : submission.layout={message:=48,secretKey:=0,publicKey:=32,signature:=80} := ShrincsGolfCandidate.Window42.layout_offsets
theorem algorithm_bytes : (submission.image .keygen).byteSize+(submission.image .sign).byteSize+
    (submission.image .verify).byteSize=7040 := ShrincsGolfCandidate.Window42.algorithm_bytes
theorem admission : submission.Admission := ShrincsGolfCandidate.Window42.admission
theorem cycleLimit : 690000 ≤ submission.sizes.signature*VERIFICATION_CYCLES_PER_BYTE := ShrincsGolfCandidate.Window42.cycle_limit
end ShrincsGolf.Challenge
''')
    claim={'S':3450,'A':7040,'C':690000,'layout':{'message':48,'secret_key':0,'public_key':32,'signature':80}}
    files['claim.json']=json.dumps(claim,separators=(',',':'))+'\n'
    return files,claim
def write(dest):
    files,claim=review_sources();dest.mkdir(parents=True,exist_ok=True)
    assert not dest.is_symlink()
    for f in dest.rglob('*'):
        assert not f.is_symlink() and (not f.is_file() or f.relative_to(dest).as_posix() in files),f
    for k,v in files.items():
        f=dest/k;f.parent.mkdir(parents=True,exist_ok=True);f.write_text(v)
    return {'source_files':len(files),'claim':claim,'certificate_export':False,'official_checker':False,
            'parent_archive_sha256':PIN,'sha256':{k:sha(v.encode())for k,v in files.items()}}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,default=ROOT/'.cache/window42-submission');p.add_argument('--receipt',type=Path);a=p.parse_args();v=write(a.out)
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps({k:v[k]for k in ['source_files','claim','certificate_export']}))
