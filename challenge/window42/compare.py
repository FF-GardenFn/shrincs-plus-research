"""Rebuild the accepted #124 comparator's literal programs and replay the same two test inputs."""
import argparse,json,re,struct,tempfile,tarfile
from pathlib import Path
from codec import ROOT,HERE,AT,base_fields
from images import sha
from evaluate import build_runner,run
def official_encode(y):
    cs=base_fields(y);assert cs[0]<702*65536 and all(c<120*65536 for c in cs[1:])
    rank=cs[0]>>16
    for c in cs[:0:-1]:rank=rank*120+(c>>16)
    out=(y[AT]&15)|(rank<<4)
    for k,c in enumerate(cs):out|=(c&65535)<<(48+16*k)
    return y[:AT]+out.to_bytes(18,'little')
def replay():
    lock=json.loads((ROOT/'sources/PROMOTION-3452.json').read_bytes());ar=ROOT/'sources'/lock['archive'];assert sha(ar.read_bytes())==lock['archive_sha256']
    with tarfile.open(ar)as t:
        src=next(t.extractfile(m).read().decode() for m in t if m.name.endswith('/Wct5/Machine/Images.lean'))
    ims={};rs={};ex=build_runner()
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache')as tmp:
        d=Path(tmp)
        for n in ['keygen','sign','verify']:
            spec=src.split('def '+n+'Code : List (BitVec 32) := [',1)[1].split(']',1)[0];assert re.fullmatch(r'(?:\s*0x[0-9a-fA-F]{8}#32\s*,?)+\s*',spec)
            ws=[int(v,16)for v in re.findall(r'0x([0-9a-fA-F]{8})#32',spec)];b=struct.pack('<%dI'%len(ws),*ws)
            (d/(n+'.code')).write_bytes(b);(d/(n+'.data')).write_bytes(b'');ims[n]={'words':len(ws),'bytes':len(b),'sha256':sha(b)}
        assert sum(i['bytes']for i in ims.values())==lock['claim']['A']
        old=json.loads((ROOT/'wct42/vectors/receipt.json').read_bytes())['normal_vectors']
        for name,v in old.items():
            sk=bytes.fromhex(v['synthetic_secret']);m=bytes.fromhex(v['message']);y=(ROOT/'wct42/vectors'/(name+'.wct5.sig')).read_bytes()
            k,pk=run(ex,d,d,'keygen','rank3452',sk);s,x=run(ex,d,d,'sign','rank3452',sk+m)
            ver,_=run(ex,d,d,'verify','rank3452',pk+m+x);assert pk.hex()==v['public_key'] and x==official_encode(y) and k['exit']==s['exit']==ver['exit']==0
            assert len(x)==3452 and s['ordered_query_sha256']==v['sign']['ordered_query_sha256'] and ver['compressions']==2830
            rs[name]={'sig_sha256':sha(x),'pk':pk.hex(),'sign':s,'verify':ver}
    return {'official_candidate_checker':False,'baseline_is_organizer_verified':True,'official_receipt':lock['receipt_url'],'archive_sha256':lock['archive_sha256'],'images':ims,'local_replays':rs,'scope':'Same keys and messages as Window42; these are local observations on the actual #124 machine words, separately compared with the radix-120 codec. The linked organizer attestation applies only to #124.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);a=p.parse_args();r=replay()
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({k:(v['verify']['cycles'],v['verify']['compressions'])for k,v in r['local_replays'].items()}))
