"""Run unmodified organizer file checks. On macOS record the actual verification-driver refusal."""
import argparse,json,platform,subprocess,sys,tempfile
from pathlib import Path
from codec import ROOT
from images import sha
from preflight import extract
from overlay_window import write
def run(policy_only=False):
    lock=json.loads((ROOT/'sources/PROMOTION-3312.json').read_bytes());ar=ROOT/'sources'/lock['archive']
    up=extract(ar,lock['archive_sha256'],ROOT/'.cache'/('shrincs.golf-'+lock['promoted']))
    d=ROOT/'.cache/window42-submission';o=write(d)
    r=subprocess.run([sys.executable,'-B',str(up/'verifier/check_submission.py'),str(d)],text=True,capture_output=True)
    if r.returncode:raise RuntimeError(r.stdout+r.stderr)
    report=json.loads(r.stdout);assert report['ok'] and not report['errors'] and report['claim']==o['claim']
    out={'source_policy':report,'source_policy_exit':r.returncode,'certificate_export':False,'official_checker':False,'official_score':None,'host':platform.system(),'organizer_revision':lock['promoted'],'driver_attempted':False,
         'trusted_driver_sha256':{k:sha((up/k).read_bytes())for k in ['verifier/check_submission.py','scripts/run.py','verifier/promotion.py']}}
    if sys.platform=='darwin' and not policy_only:
        with tempfile.TemporaryDirectory(dir=ROOT/'.cache')as td:
            v=subprocess.run([sys.executable,'-B',str(up/'scripts/run.py')],cwd=td,capture_output=True,text=True)
            assert v.returncode and 'Official verification requires Linux' in v.stderr
            out.update(driver_attempted=True,driver_exit=v.returncode,driver_diagnostic=v.stderr.strip())
    return out
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);p.add_argument('--policy-only',action='store_true');a=p.parse_args();r=run(a.policy_only)
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(r))
