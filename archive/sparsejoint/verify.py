"""Public reference: Python decoder then the original, unmodified #270 verification image."""
import argparse,tempfile
from pathlib import Path
from parent import ROOT,get_images,save
from lab import runner,run
from wire import expand

def verify(pk,msg,sig):
    if len(pk)!=16 or len(msg)!=32:return False
    wide=expand(sig)
    if wide is None:return False
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td:
        d=Path(td);im=save(d/'parent',{'verify':get_images()['verify']});ex=runner(d)
        r,_,_=run(ex,im,'verify',pk+msg+wide,2928)
        return r['exit']==0
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('public_key');p.add_argument('message');p.add_argument('signature',type=Path)
    a=p.parse_args();ok=verify(bytes.fromhex(a.public_key),bytes.fromhex(a.message),a.signature.read_bytes())
    print('accept' if ok else 'reject');raise SystemExit(not ok)
