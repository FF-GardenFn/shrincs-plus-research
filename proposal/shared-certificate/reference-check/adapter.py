"""Cross-check our independent SHRINCS stateless implementation against the draft's reference code.

Usage, from the repository root:

    python3 -I -B proposal/shared-certificate/reference-check/adapter.py \\
        <reference checkout> <our directory> <vectors directory> <label> <out.json> [--reproduce all|first|none]

<reference checkout> is a checkout of SHRINCS/shrincs-bip at the revision to test; its `impl/shrincs.py` is
imported from there and never copied. <our directory> holds our `stateless.py` and `group.py`
(proposal/shared-certificate). <vectors directory> holds the nine test signatures and their manifest
(proposal/shared-certificate/vectors). Writes nothing except <out.json>, which records the reference commit and
file hashes but no path of the machine it ran on. Exit status 0 only if every comparison holds.
"""
import hashlib
import importlib
import json
import platform
import subprocess
import sys
import time
from pathlib import Path

args = sys.argv[1:]
reproduce = 'all'
if '--reproduce' in args:
    i = args.index('--reproduce')
    reproduce = args[i + 1]
    del args[i:i + 2]
if len(args) != 5 or reproduce not in ('all', 'first', 'none'):
    sys.exit(__doc__)
wt, OURS, VEC = (Path(a).resolve() for a in args[:3])
label = args[3]
out_path = Path(args[4])

# Reference first, ours second; no other entry can supply `impl` or `stateless`.
sys.path.insert(0, str(OURS))
sys.path.insert(0, str(wt))
ref = importlib.import_module('impl.shrincs')
import stateless as ours  # noqa: E402
from group import group_key  # noqa: E402

assert Path(ref.__file__).resolve().is_relative_to(wt), 'impl.shrincs was not imported from the reference checkout'
assert Path(ours.__file__).resolve().is_relative_to(OURS), 'stateless was not imported from our directory'

head = subprocess.run(['git', '-C', str(wt), 'rev-parse', 'HEAD'], capture_output=True, text=True,
                      check=True).stdout.strip()
spec_sha = hashlib.sha256((wt / 'SHRINCS.md').read_bytes()).hexdigest()
impl_sha = hashlib.sha256((wt / 'impl' / 'shrincs.py').read_bytes()).hexdigest()
ours_sha = hashlib.sha256((OURS / 'stateless.py').read_bytes()).hexdigest()

res = {'label': label, 'commit': head, 'SHRINCS.md_sha256': spec_sha,
       'impl/shrincs.py_sha256': impl_sha, 'ref_module': 'impl/shrincs.py of the reference checkout',
       'ours_module': 'stateless.py', 'stateless.py_sha256': ours_sha, 'python': platform.python_version()}
print(f'[{label}] commit {head}  SHRINCS.md {spec_sha[:8]}  impl {impl_sha[:8]}  stateless.py {ours_sha[:8]}',
      flush=True)

# Default stateless parameter set, as hard-coded in the reference module.
params = {k: getattr(ref, k) for k in ('SPHX_LAYER_COUNT', 'SPHX_XMSS_HEIGHT', 'SPHX_FORS_HEIGHT',
                                       'SPHX_FORS_COUNT', 'WOTS_TW_CHAIN_BITS', 'WOTS_TW_CHAIN_COUNT',
                                       'SHRINCS_SL_SIGNATURE_SIZE', 'SPHX_SIGNATURE_SIZE', 'FXMSS_HEIGHT')}
res['ref_params'] = params
assert params['SHRINCS_SL_SIGNATURE_SIZE'] == 5777 == ours.SIZE, params
assert (params['SPHX_LAYER_COUNT'], params['SPHX_XMSS_HEIGHT'], params['SPHX_FORS_HEIGHT'],
        params['SPHX_FORS_COUNT']) == (ours.D, ours.H, ours.A, ours.K)
print(f'[{label}] params {params}', flush=True)

manifest = json.loads((VEC / 'manifest.json').read_text())
PUB = bytes.fromhex(manifest['public_key'])
SEEDS = bytes.fromhex(manifest['test_seed'])
CTX = bytes.fromhex(manifest['context'])
assert SEEDS == bytes(range(48)) and CTX == b'' and len(PUB) == 48

# ---------------------------------------------------------------- direction 1: ref verifies ours
vectors = []
for g in manifest['groups']:
    for m in g['members']:
        name = f"{g['label']}-i{m['input']}"
        sig = (VEC / f'{name}.sig').read_bytes()
        assert hashlib.sha256(sig).hexdigest() == m['sha256'], name
        assert sig[1:17].hex() == m['R'], name
        vectors.append((name, g, m, bytes.fromhex(m['message']), sig))
assert len(vectors) == 9

d1 = {}
pk_seed, sl_root, sf_root = PUB[:16], PUB[16:32], PUB[32:48]
for name, g, m, msg, sig in vectors:
    t0 = time.perf_counter()
    top = ref.shrincs_verify(msg, sig, CTX, PUB)
    direct = ref.slh_dsa_verify(sf_root + msg, sig[1:], CTX, pk_seed, sl_root)
    # Negative controls: the reference must reject these.
    neg_msg = ref.shrincs_verify(bytes([msg[0] ^ 1]) + msg[1:], sig, CTX, PUB)
    neg_ctx = ref.shrincs_verify(msg, sig, b'x', PUB)
    neg_sig = ref.shrincs_verify(msg, sig[:17] + bytes([sig[17] ^ 1]) + sig[18:], CTX, PUB)
    neg_pub = ref.shrincs_verify(msg, sig, CTX, PUB[:47] + bytes([PUB[47] ^ 1]))
    mine = ours.verify(PUB, msg, sig, CTX)[0]
    dt = time.perf_counter() - t0
    d1[name] = dict(ref_shrincs_verify=top, ref_slh_dsa_verify=direct, ours_verify=mine,
                    neg_msg=neg_msg, neg_ctx=neg_ctx, neg_sig_byte17=neg_sig, neg_sf_root=neg_pub)
    print(f'[{label}] D1 {name}: ref shrincs_verify={top} slh_dsa_verify={direct} ours={mine} '
          f'negatives(msg,ctx,sig,pub)={neg_msg},{neg_ctx},{neg_sig},{neg_pub} ({dt:.2f}s)', flush=True)
res['direction1'] = d1

# ---------------------------------------------------------------- direction 2: ours verifies ref
t0 = time.perf_counter()
kp = ref.shrincs_keygen(SEEDS, bytes([ref.FXMSS_SHAPE_UNBALANCED, 0]))
assert not isinstance(kp, ref.Err), kp
seckey, ref_pub = kp
res['keygen_seconds'] = round(time.perf_counter() - t0, 2)
res['ref_pubkey'] = ref_pub.hex()
res['pubkey_equal'] = ref_pub == PUB
res['pubkey_from_seckey_equal'] = ref.shrincs_pubkey_from_seckey(seckey) == PUB
print(f'[{label}] D2 ref keygen(seed 00..2f, structure 0000) pub={ref_pub.hex()} equal_to_ours={ref_pub == PUB} '
      f'({res["keygen_seconds"]}s)', flush=True)

t0 = time.perf_counter()
signer = ours.Signer(SEEDS)
assert signer.pub == PUB
print(f'[{label}] our Signer rebuilt in {time.perf_counter() - t0:.2f}s; pub equal manifest', flush=True)

fresh_cases = [
    ('det-32B-emptyctx', hashlib.sha256(b'xcheck deterministic').digest(), b'', None),
    ('hedged-hello-ctx', b'hello', b'ctx-xcheck', bytes(range(100, 116))),
    ('det-empty-msg-255ctx', b'', bytes(range(255)), None),
]
d2 = {}
for cname, msg, ctx, opt in fresh_cases:
    t0 = time.perf_counter()
    rsig = ref.shrincs_sign(msg, ctx, seckey, None, opt)
    assert not isinstance(rsig, ref.Err), rsig
    t_ref = time.perf_counter() - t0
    ok_ours, blocks = ours.verify(ref_pub, msg, rsig, ctx)
    ok_ref = ref.shrincs_verify(msg, rsig, ctx, ref_pub)
    t1 = time.perf_counter()
    osig = signer.sign(msg, ctx, opt)
    t_ours = time.perf_counter() - t1
    same = osig == rsig
    first_diff = None if same else next((i for i, (a, b) in enumerate(zip(osig, rsig)) if a != b), None)
    d2[cname] = dict(message=msg.hex(), ctx=ctx.hex(), opt_rand=None if opt is None else opt.hex(),
                     ref_sig_len=len(rsig), ref_sig_sha256=hashlib.sha256(rsig).hexdigest(),
                     ours_verify_ref_sig=ok_ours, ours_verify_blocks=blocks, ref_verify_ref_sig=ok_ref,
                     ours_sig_sha256=hashlib.sha256(osig).hexdigest(), bytes_equal=same,
                     first_differing_byte=first_diff, ref_sign_s=round(t_ref, 2), ours_sign_s=round(t_ours, 2))
    print(f'[{label}] D2 {cname}: ref sig {len(rsig)}B sha256 {d2[cname]["ref_sig_sha256"][:16]}; ours.verify={ok_ours} '
          f'(blocks {blocks}); ref.verify={ok_ref}; our signer bytes_equal={same} first_diff={first_diff} '
          f'(ref {t_ref:.1f}s, ours {t_ours:.1f}s)', flush=True)
res['direction2_fresh'] = d2

# ---------------------------------------------------------------- reproduce our 9 vectors with the ref signer
# The vectors' opt_rand values come from group.select: start = seed ^ (slot << 96), opt = start ^ attempt,
# attempt = trials - 1 (manifest). The seed is the group PRF over the committed frame (group.py, lines 40 to 44).
from group import header  # noqa: E402
from stateless import U32  # noqa: E402

gkey = group_key(SEEDS[16:32])


def label_hash(s):
    return hashlib.sha256(s.encode('ascii')).digest()


opt_of = {}
for g in manifest['groups']:
    name = g['label']
    size = len(g['members'])
    depth = g['depth']
    items = [(3 * j + 1, label_hash(f'{name} input {j}')) for j in range(size)]
    nonce = bytes.fromhex(g['nonce'])
    frame = PUB + nonce + header(depth, size) + bytes([len(CTX)]) + CTX + b''.join(U32(i) + m for i, m in items)
    prf = gkey.copy()
    prf.update(frame)
    seed = int.from_bytes(prf.digest()[:16], 'big')
    for slot, ((i, msg), mem, trials) in enumerate(zip(items, g['members'], g['trials'])):
        assert i == mem['input'] and msg.hex() == mem['message']
        opt = ((seed ^ (slot << 96)) ^ (trials - 1)).to_bytes(16, 'big')
        r, _ = signer.trial(opt, ours.bound(PUB, msg, CTX))
        assert r.hex() == mem['R'], (name, i)  # opt_rand recovered exactly
        opt_of[f'{name}-i{i}'] = opt

d3 = {}
todo = [] if reproduce == 'none' else (vectors[:1] if reproduce == 'first' else vectors)
for name, g, m, msg, sig in todo:
    t0 = time.perf_counter()
    rsig = ref.shrincs_sign(msg, CTX, seckey, None, opt_of[name])
    dt = time.perf_counter() - t0
    same = rsig == sig
    first_diff = None if same else next((i for i, (a, b) in enumerate(zip(rsig, sig)) if a != b), None)
    d3[name] = dict(opt_rand=opt_of[name].hex(), bytes_equal=same, first_differing_byte=first_diff,
                    ref_sig_sha256=hashlib.sha256(rsig).hexdigest(), ref_sign_s=round(dt, 2))
    print(f'[{label}] D3 ref re-sign {name} with opt_rand {opt_of[name].hex()}: byte-identical={same} '
          f'first_diff={first_diff} ({dt:.1f}s)', flush=True)
res['direction3_reproduce'] = d3
res['opt_rand_recovered'] = {k: v.hex() for k, v in opt_of.items()}

out_path.write_text(json.dumps(res, indent=2) + '\n')
summary = dict(
    d1_all_ref_accept=all(v['ref_shrincs_verify'] and v['ref_slh_dsa_verify'] for v in d1.values()),
    d1_all_negatives_rejected=not any(v[k] for v in d1.values() for k in v if k.startswith('neg_')),
    pubkey_equal=res['pubkey_equal'],
    d2_all_ours_accept=all(v['ours_verify_ref_sig'] for v in d2.values()),
    d2_all_bytes_equal=all(v['bytes_equal'] for v in d2.values()),
    d3_all_bytes_equal=all(v['bytes_equal'] for v in d3.values()), d3_count=len(d3))
print(f'[{label}] SUMMARY {summary}', flush=True)
ok = all(summary[k] for k in summary if k != 'd3_count')
sys.exit(0 if ok else 3)
