"""Record genuine source-policy and supported-host preflight, never substitute a local acceptance."""
from pathlib import Path
import argparse,hashlib,json,platform,subprocess,sys,tarfile,tempfile
import overlay
ROOT=Path(__file__).resolve().parents[1]
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--receipt',type=Path);a=ap.parse_args()
    up=ROOT/'.cache/shrincs.golf-42da92d6184cd277bb7800518eb042e8e748e4b5'
    with tarfile.open(overlay.ARCH) as t:
        for name in ('verifier/check_submission.py','verifier/promotion.py','scripts/run.py'):
            m=next(p for p in t if p.isfile() and p.name.endswith('/'+name))
            assert (up/name).read_bytes()==t.extractfile(m).read()
    sub=ROOT/'.cache/sparse-submission';report=overlay.write(sub)
    cmd=[sys.executable,'-B',str(up/'verifier/check_submission.py'),str(sub)]
    response=subprocess.run(cmd,capture_output=True,text=True);assert response.returncode==0,(response.stdout,response.stderr)
    policy=json.loads(response.stdout);assert policy['ok'] and not policy['errors'] and policy['claim']==report['claim']
    r={'source_policy_exit':response.returncode,'source_policy':policy,'host':platform.system(),'official_checker':False,
       'official_kernel_build_run':False,'candidate_certificate_exported':False,'overlay_sha256':report['source_sha256']}
    if sys.platform=='darwin':
        # The upstream driver first unlinks a relative score.json. Give it an empty, private working directory.
        with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as tmp:
            p=subprocess.run([sys.executable,'-B',str(up/'scripts/run.py')],cwd=tmp,capture_output=True,text=True)
            assert p.returncode!=0 and 'Official verification requires Linux' in p.stderr
            r['official_driver_exit']=p.returncode;r['official_driver_diagnostic']=p.stderr.strip()
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(r,indent=2))
if __name__=='__main__':main()
