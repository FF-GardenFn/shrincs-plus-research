"""Project the pinned signer's original cycle formula to a safe upper bound.

A straight-line pathRun over this RV64I image never consumes more than its fuel:
ECALL ends a path, and every ordinary instruction in the image costs exactly one.
Replace each path .res.steps/.res.cycles by its literal fuel. Keep all dependent
resource definitions and their arithmetic from the pinned public source.
"""
from pathlib import Path
import argparse,json,hashlib,tarfile,re,struct
from base_images import ROOT,ARCH,PIN,strip,image_words
def project(dest,archive=ARCH,pin=PIN,lengths=(168,623,402),extra=55291):
    assert hashlib.sha256(archive.read_bytes()).hexdigest()==pin
    signer=image_words(archive,pin,lengths)['sign'];assert not any(w&127 in (0x33,0x3b) and w>>25==1 for w in signer)
    ds={};fuel={}
    with tarfile.open(archive) as tar:
        for m in tar:
            if not m.isfile() or not ('/W2/Ref/' in m.name or m.name.endswith('/W2/Spec/Params.lean')):continue
            src=strip(tar.extractfile(m).read().decode());ln=src.splitlines()
            for block,v in re.findall(r'^shrincs_block (\w+) :=\s*pathRun \w+ signImage \(pcAt \w+\) (\d+)',src,re.M):fuel[block]=int(v)
            for i,line in enumerate(ln):
                d=re.match(r'^def (\w+)\b',line)
                if not d:continue
                n=d[1];j=i+1
                while j<len(ln) and (not ln[j].strip() or ln[j][0].isspace()): j+=1
                ds[n]='\n'.join(ln[i:j]).strip()
    ds['ORACLE_QUERY_RISCV_CYCLES']='def ORACLE_QUERY_RISCV_CYCLES : Nat := 130'
    out=[];seen=set();used={}
    def rec(name):
        if name in seen:return
        seen.add(name);src=ds[name]
        def bound(m):
            bl=m[1];used[bl]=fuel[bl];return str(fuel[bl])
        src=re.sub(r'(blk\w+)\.res\.(?:steps|cycles)',bound,src)
        rhs=src.split(':=',1)[-1] if ':=' in src else '\n'.join(src.splitlines()[1:])
        for key in re.findall(r'\b[A-Z][A-Z0-9_]*\b',rhs):
            if key!=name:rec(key)
        # All formulas in this closure are sums, products, max and primitive recurrences. No subtractions.
        assert '-' not in src and '/' not in src and 'if ' not in src and 'blk' not in src
        out.append(src)
    rec('C_SIGN_TOTAL')
    src='prelude\nimport Init.Data.Nat.Basic\nnamespace PackedSignerFuel\n'+'\n\n'.join(out)
    src+='\n\n#reduce C_SIGN_TOTAL\ntheorem sign_with_encoder_lt : C_SIGN_TOTAL + 55291 < 2^36 := by decide\nend PackedSignerFuel\n#print axioms PackedSignerFuel.sign_with_encoder_lt\n'
    src=src.replace('C_SIGN_TOTAL + 55291','C_SIGN_TOTAL + '+str(extra));dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(src)
    return dict(archive_sha256=pin,non_M_sign_words=len(signer),block_fuel_upper_bounds=used,source_formulas=len(out),projected_sha256=hashlib.sha256(src.encode()).hexdigest())
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,default=ROOT/'.cache/SignerCeiling.lean');ap.add_argument('--receipt',type=Path);o=ap.parse_args();r=project(o.out)
    if o.receipt:o.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({k:v for k,v in r.items() if k!='block_fuel_upper_bounds'}))
