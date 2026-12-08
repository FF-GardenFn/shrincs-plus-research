"""Run only the pinned source policy and host preflight. Never synthesize a checker score."""
import argparse,json,platform,subprocess,sys,tarfile,tempfile
from pathlib import Path
from images import ROOT,ARCH
from source import get,sha
from overlay import write
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--receipt',type=Path);a=ap.parse_args()
    up=ROOT/'.cache/shrincs.golf-15a012a61b44310584e650c10585b4470f0c2621';trusted={}
    with tarfile.open(ARCH) as t:
        for n in ('verifier/check_submission.py','verifier/promotion.py','scripts/run.py'):
            b=get(t,n);assert (up/n).read_bytes()==b;trusted[n]=sha(b)
    sub=ROOT/'.cache/wct-submission';overlay=write(sub)
    p=subprocess.run([sys.executable,'-B',str(up/'verifier/check_submission.py'),str(sub)],capture_output=True,text=True);policy=json.loads(p.stdout)
    assert p.returncode==0 and policy['ok'] and not policy['errors'] and policy['claim']==overlay['claim']
    r={'host':platform.system(),'source_format':policy,'source_format_exit':p.returncode,'trusted_tools_sha256':trusted,'missing_exports':overlay['missing_exports'],'official_checker':False,'kernel_certificate_checked':False}
    if sys.platform=='darwin':
        with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as wd:
            v=subprocess.run([sys.executable,'-B',str(up/'scripts/run.py')],cwd=wd,capture_output=True,text=True)
            assert v.returncode!=0 and 'Official verification requires Linux' in v.stderr
            r.update(official_driver_exit=v.returncode,official_driver_diagnostic=v.stderr.strip())
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(r))
if __name__=='__main__':main()
