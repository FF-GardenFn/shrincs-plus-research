"""Run the pinned file policy and host preflight; never treat them as compilation."""
import argparse,json,platform,subprocess,sys,tarfile,tempfile
from pathlib import Path
from images import ROOT,AR,PIN,sha
from overlay import write
def extract(archive,pin,dest):
    assert sha(archive.read_bytes())==pin
    with tarfile.open(archive)as t:
        for m in t:
            if m.isdir():continue
            assert m.isfile() and not m.name.startswith('/') and '..' not in Path(m.name).parts
            name=m.name.split('/',1)[1];p=dest/name;p.parent.mkdir(exist_ok=True,parents=True)
            buf=t.extractfile(m).read()
            if p.exists():assert p.read_bytes()==buf,p
            else:p.write_bytes(buf)
    return dest
def run():
    up=extract(AR,PIN,ROOT/'.cache/shrincs.golf-407df772d59e7586c6afce77e397b6d68ee1a542');dest=ROOT/'.cache/rank42-submission';o=write(dest)
    v=subprocess.run([sys.executable,'-B',str(up/'verifier/check_submission.py'),str(dest)],capture_output=True,text=True);report=json.loads(v.stdout)
    assert v.returncode==0 and report['ok'] and not report['errors'] and report['claim']==o['claim']
    ls=['verifier/check_submission.py','scripts/run.py','verifier/promotion.py'];out={'source_policy':report,'source_policy_exit':v.returncode,'certificate_export':False,'official_checker':False,'official_score':None,'host':platform.system(),'trusted_driver_sha256':{k:sha((up/k).read_bytes()) for k in ls}}
    if sys.platform=='darwin':
        with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as wd:
            p=subprocess.run([sys.executable,'-B',str(up/'scripts/run.py')],cwd=wd,capture_output=True,text=True)
            assert p.returncode and 'Official verification requires Linux' in p.stderr
            out.update(driver_exit=p.returncode,driver_diagnostic=p.stderr.strip())
    return out
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);a=p.parse_args();r=run()
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(r))
