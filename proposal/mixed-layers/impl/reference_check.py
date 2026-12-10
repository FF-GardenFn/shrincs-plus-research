"""DRAFT against the draft's reference code, read-only (it has no licence; nothing is copied).

Run from the repository root, with a checkout of the draft's repository (SHRINCS/shrincs-bip):
    python3 -B proposal/mixed-layers/impl/reference_check.py <reference checkout>/impl/shrincs.py

Three seeded cases: mixed's DRAFT public key equals the reference keygen's, the
reference verifier accepts mixed's DRAFT signature, and on two cases the
reference signer's bytes equal mixed's. Then, under one seed, the reference
verifier rejects the MIXED signature under the MIXED key and under the DRAFT key.
Exit status 0 only if every comparison holds.
"""

import importlib.util
import sys
from pathlib import Path
from time import perf_counter

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import experiment as exp  # noqa: E402
import mixed as m  # noqa: E402


def load(path):
    spec = importlib.util.spec_from_file_location('draft_reference', path)
    module = importlib.util.module_from_spec(spec)
    sys.modules['draft_reference'] = module
    spec.loader.exec_module(module)
    return module


def main(path):
    ref = load(path)
    shape = bytes([ref.FXMSS_SHAPE_UNBALANCED, 0])
    good = True
    for i, (length, ctx_len, det) in enumerate([(32, 0, False), (0, 0, True), (77, 255, False)]):
        c = exp.inputs(f'reference-{i}', length, ctx_len, deterministic=det)
        start = perf_counter()
        key, _ = m.keygen(m.DRAFT, c.seeds)
        secret, pub = ref.shrincs_keygen(c.seeds, shape)
        sig, _ = m.sign(key, c.msg, c.ctx, c.opt)
        same_pub = key.pub == pub
        accepted = ref.shrincs_verify(c.msg, sig, c.ctx, pub) is True
        line = (f'{c.name}: msg {length} B, ctx {ctx_len} B, opt {"none" if det else "16 B"}; '
                f'public key equal {same_pub}; reference verifier accepts mixed DRAFT {accepted}')
        good &= same_pub and accepted
        if i < 2:
            same_sig = ref.shrincs_sign(c.msg, c.ctx, secret, None, c.opt) == sig
            line += f'; reference signer bytes equal {same_sig}'
            good &= same_sig
        print(f'{line} ({perf_counter() - start:.1f} s)', flush=True)

    c = exp.sample(0)
    mixed_key, _ = m.keygen(m.MIXED, c.seeds)
    draft_key, _ = m.keygen(m.DRAFT, c.seeds)
    sig, _ = m.sign(mixed_key, c.msg, c.ctx, c.opt)
    under_mixed = ref.shrincs_verify(c.msg, sig, c.ctx, mixed_key.pub)
    under_draft = ref.shrincs_verify(c.msg, sig, c.ctx, draft_key.pub)
    print(f'{c.name}: MIXED signature ({len(sig)} B) under the reference verifier: '
          f'MIXED key {under_mixed}, DRAFT key {under_draft}')
    good &= under_mixed is False and under_draft is False
    print('ALL HOLD' if good else 'MISMATCH')
    return 0 if good else 1


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
