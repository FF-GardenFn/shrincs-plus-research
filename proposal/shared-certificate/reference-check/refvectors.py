"""Sanity check: regenerate the reference repository's own test vectors at one commit, outside its checkout,
compare them with the committed fingerprints, and verify the reference's stateless vector with our code.

Usage, from the repository root:

    python3 -I -B proposal/shared-certificate/reference-check/refvectors.py \\
        <reference checkout> <our directory> <scratch output directory>

<reference checkout> is a checkout of SHRINCS/shrincs-bip; its `gen_test_vectors.py` runs with the scratch output
directory as working directory and writes `test_vectors/` there, nothing in the checkout. <our directory> holds our
`stateless.py` (proposal/shared-certificate). Exit status 0 only if every comparison holds.
"""
import csv
import hashlib
import os
import runpy
import sys
from pathlib import Path

if len(sys.argv) != 4:
    sys.exit(__doc__)
wt, OURS, outdir = (Path(a).resolve() for a in sys.argv[1:4])
outdir.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(OURS))
sys.path.insert(0, str(wt))
os.chdir(outdir)  # gen_test_vectors writes test_vectors/ relative to the cwd
runpy.run_path(str(wt / 'gen_test_vectors.py'), run_name='__main__')
import impl.shrincs as ref  # the module gen_test_vectors already loaded
import stateless as ours
assert Path(ref.__file__).resolve().is_relative_to(wt), 'impl.shrincs was not imported from the reference checkout'
assert Path(ours.__file__).resolve().is_relative_to(OURS), 'stateless was not imported from our directory'

ok = True
for name in ('keygen.csv', 'signatures_valid.csv'):
    got = (outdir / 'test_vectors' / (name + '.fp')).read_text().strip()
    want = (wt / 'test_vectors' / (name + '.fp')).read_text().strip()
    print(f'{name}: regenerated fp {got} committed fp {want} match={got == want}')
    ok &= got == want

rows = list(csv.DictReader(open(outdir / 'test_vectors' / 'signatures_valid.csv', encoding='utf-8')))
for n, r in enumerate(rows, 1):
    if r['state_ctr'] != '':
        continue
    pub, msg, ctx, sig = (bytes.fromhex(r[k]) for k in ('pubkey', 'message', 'ctx', 'signature'))
    mine, blocks = ours.verify(pub, msg, sig, ctx)
    theirs = ref.shrincs_verify(msg, sig, ctx, pub)
    print(f'stateless vector #{n}: len={len(sig)} sha256={hashlib.sha256(sig).hexdigest()} '
          f'ours.verify={mine} (blocks {blocks}) ref.verify={theirs}')
    ok &= mine and theirs
    # Our signer, from the same seckey fields (sk_seed, sk_prf, pk_seed; the sf_root comes from the key).
    sk = bytes.fromhex(r['seckey'])
    s = ours.Signer.__new__(ours.Signer)
    from hmac import new as mac
    s.secret, s.random_key, s.tweak = sk[0:16], mac(sk[16:32], digestmod='sha256'), ours.Tweak(sk[32:48])
    s.pub = sk[32:64] + sk[66:82]
    assert s.pub == pub
    o = s.sign(msg, ctx, None if r['opt_rand'] == '' else bytes.fromhex(r['opt_rand']))
    print(f'stateless vector #{n}: our signer reproduces the reference bytes: {o == sig}')
    ok &= o == sig
sys.exit(0 if ok else 3)
