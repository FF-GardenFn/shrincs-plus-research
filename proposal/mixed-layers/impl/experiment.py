"""Seed schedule, measured cases, a check-by-check replay and the vector writer.

No model code in the signer. replay() recomputes verification from public data
with named checks optionally disabled; it builds and explains the negative
vectors, each of which exactly one check rejects.
"""

import argparse
import hashlib
import json
from dataclasses import dataclass, replace
from pathlib import Path
from time import perf_counter
from typing import Optional

if __package__:
    from . import mixed
else:
    import mixed


HERE = Path(__file__).resolve().parent
VECTORS = HERE / 'vectors'
SAMPLE_COUNT = 20


@dataclass(frozen=True)
class Inputs:
    name: str
    seeds: bytes
    msg: bytes
    ctx: bytes
    opt: Optional[bytes]


def inputs(name, msg_len=32, ctx_len=0, deterministic=False):
    def draw(label, size):
        domain = f'SHRINCS mixed experiment v1/{name}/{label}'.encode('ascii')
        return hashlib.shake_256(domain).digest(size)
    return Inputs(name, draw('key', 48), draw('message', msg_len), draw('context', ctx_len),
                  None if deterministic else draw('opt_rand', 16))


def sample(i):
    return inputs(f'mixed-{i:02d}')


def padding_case():
    # 32+22 reaches the first extra inner H_msg block. Also tests default opt_rand.
    return inputs('mixed-padding', ctx_len=22, deterministic=True)


@dataclass(frozen=True)
class Result:
    case: Inputs
    key: mixed.SigningKey
    kg: mixed.KeygenWork
    sig: bytes
    sign: mixed.SigningWork
    accepted: bool
    verify: int


def run_case(case):
    key, kg = mixed.keygen(mixed.MIXED, case.seeds)
    sig, cost = mixed.sign(key, case.msg, case.ctx, case.opt)
    ok, v = mixed.verify(mixed.MIXED, key.pub, case.msg, sig, case.ctx)
    return Result(case, key, kg, sig, cost, ok, v)


REPLAY_CHECKS = ('public_key_length', 'tag', 'filter', 'sum', 'root')


def replay(p, pub, msg, sig, ctx=b'', skip=()):
    """Verification from public data, with the named checks in skip disabled.

    Returns (accepted, trace). The trace holds the digest, whether it passes the
    filter, and per layer: tree, leaf, the incoming node, field offsets, digits
    (from the counter, unchecked, or the checksummed word) and chain values.
    Uses mixed's primitives but never verify(), _fixed_word() or the signer.
    """
    N = mixed.N
    unknown = set(skip) - set(REPLAY_CHECKS)
    if unknown:
        raise ValueError(f'cannot disable {sorted(unknown)}')
    trace = {'layers': []}
    if len(ctx) > 255 or len(sig) != p.signature_bytes:
        return False, trace
    if 'public_key_length' not in skip and len(pub) != 3*N:
        return False, trace
    if 'tag' not in skip and sig[:1] != mixed.TAG:
        return False, trace
    meter = mixed._Meter(hashlib.sha256(pub[:N] + bytes(64-N)))
    dig = mixed._digest(meter, pub, sig[1:1+N], mixed._bound(pub, msg, ctx))
    trace.update(digest=dig, gate=mixed._gate(p, dig))
    if 'filter' not in skip and not trace['gate']:
        return False, trace
    marks, positions = mixed._route(p, dig)
    cursor = 1 + N

    def read(n):
        nonlocal cursor
        cursor += n
        return sig[cursor-n:cursor]

    tree, leaf = positions[0]

    def forest_address(h, pos):
        return mixed._address(0, tree, 3, leaf, h, pos)

    roots = []
    for k, mark in enumerate(marks):
        pos = (k << p.fors_height) + mark
        node = meter.tweak(forest_address(0, pos), read(N))
        roots.append(mixed._ascend(meter.tweak, node, pos, p.fors_height, read, forest_address))
    node = meter.tweak(mixed._address(0, tree, 4, leaf, 0, 0), b''.join(roots))
    sums_ok = True
    for i, (layer, (tree, leaf)) in enumerate(zip(p.layers, positions)):
        info = {'tree': tree, 'leaf': leaf, 'node': node, 'counter_at': None}
        if layer.target is None:
            word = mixed._tw_word(layer, node)
        else:
            info['counter_at'] = cursor
            word = mixed._grind_digits(meter, layer, mixed._grind_address(i, tree, leaf),
                                       node, read(2))
            sums_ok &= sum(word) == layer.target
        info['chains_at'] = cursor
        info['word'] = word
        info['values'] = [read(N) for _ in word]
        tips = [mixed._advance(meter.tweak, mixed._address(i, tree, 0, leaf, j, 0)[:-4],
                               value, start, layer.last_step)
                for j, (value, start) in enumerate(zip(info['values'], word))]
        node = meter.tweak(mixed._address(i, tree, 1, leaf, 0, 0), b''.join(tips))
        info['path_at'] = cursor
        node = mixed._ascend(meter.tweak, node, leaf, layer.height, read,
                             lambda h, pos, i=i, tree=tree: mixed._address(i, tree, 2, 0, h, pos))
        trace['layers'].append(info)
    assert cursor == len(sig)
    trace['root'] = node
    if 'sum' not in skip and not sums_ok:
        return False, trace
    return 'root' in skip or node == pub[N:2*N], trace


def wrong_sum_signature(row, i):
    """Row's signature with layer i re-opened at a counter whose digits exceed the target.

    The signer's secret opens every chain at the new digits, so each tip, the
    layer's root and everything above are unchanged: only the sum check rejects.
    The counter is the first in 0..65535 whose digit sum exceeds the target.
    """
    p, key = row.key.params, row.key
    ok, trace = replay(p, key.pub, row.case.msg, row.sig, row.case.ctx)
    if not ok:
        raise ValueError('source signature does not verify')
    t, layer = trace['layers'][i], p.layers[i]
    meter = mixed._Meter(key._prefix)
    address = mixed._grind_address(i, t['tree'], t['leaf'])
    for j in range(1 << 16):
        counter = j.to_bytes(2, 'big')
        word = mixed._grind_digits(meter, layer, address, t['node'], counter)
        if sum(word) > layer.target:
            break
    else:
        raise mixed.SearchExhausted('no counter exceeds the target')
    openings, _ = mixed._wots_leaf(meter.tweak, key._secret, i, t['tree'], t['leaf'],
                                   layer.chains, layer.last_step, word, False, mixed._SL_ROLES)
    at = t['counter_at']
    sig = row.sig[:at] + counter + openings + row.sig[t['path_at']:]
    return sig, {'layer': i, 'counter': j, 'digit_sum': sum(word), 'target': layer.target}


def unfiltered_signature(row):
    """Sign row's message with the filter off: the first randomizer, a complete opening."""
    plain = replace(row.key.params, name='MIXED without filter', filter_bits=0)
    sig, work = mixed.sign(replace(row.key, params=plain), row.case.msg, row.case.ctx,
                           row.case.opt)
    return sig


def negative_cases(row, unfiltered):
    """(manifest entry, signature bytes) for each negative vector, built from row.

    unfiltered is unfiltered_signature(row). Every case must be rejected, and
    replay() accepts it with only the check named in 'rejected_by' disabled.
    """
    c, pub = row.case, row.key.pub
    source = c.name + '.sig'
    top = len(row.key.params.layers) - 1
    cases = []

    def add(name, sig, check, construction, key=pub, msg=c.msg, **extra):
        entry = {
            'expected': 'reject', 'rejected_by': check, 'file': name,
            'derived_from': source, 'construction': construction,
            'public_key_hex': key.hex(), 'message_hex': msg.hex(), 'context_hex': c.ctx.hex(),
            'sha256': hashlib.sha256(sig).hexdigest(), 'bytes': len(sig), **extra,
        }
        cases.append((entry, sig))

    for i in (0, top):
        sig, d = wrong_sum_signature(row, i)
        add(f'{c.name}-sum-L{i}.sig', sig, 'sum',
            f'{source} with layer {i} re-opened by the signer at counter {d["counter"]}, the first '
            f'whose digits sum to more than the target ({d["digit_sum"]} > {d["target"]}); the '
            f'chain tips, the layer root and every other field are unchanged',
            layer=i, counter=d['counter'], digit_sum=d['digit_sum'], target=d['target'])
    add(f'{c.name}-filter.sig', unfiltered, 'filter',
        'the same message signed with the filter off (filter_bits 0): the first randomizer '
        'from the HMAC, whose digest fails the 11-bit filter, with a complete opening of '
        'that digest')
    add(f'{c.name}-tag.sig', b'\xfe' + row.sig[1:], 'tag',
        f'{source} with its first byte ff replaced by fe; the tag is not hashed')
    add(source, row.sig, 'public_key_length',
        f'{source} unchanged, checked against the 49-byte key public_key || message[0] and the '
        f'message without its first byte: the bound message is the same byte string',
        key=pub + c.msg[:1], msg=c.msg[1:])
    return cases


def vector_entry(row):
    c = row.case
    material, derivation = mixed.derive_seeds(row.key.params, c.seeds)
    return {
        'expected': 'accept',
        'file': c.name + '.sig', 'seed_case': c.name,
        'seeds_hex': c.seeds.hex(), 'derived_seeds_hex': material.hex(),
        'public_key_hex': row.key.pub.hex(),
        'message_hex': c.msg.hex(), 'context_hex': c.ctx.hex(),
        'opt_rand_hex': None if c.opt is None else c.opt.hex(),
        'sha256': hashlib.sha256(row.sig).hexdigest(), 'bytes': len(row.sig),
        'filter_trials': row.sign.filter_trials, 'layer_trials': list(row.sign.layer_trials),
        'keygen_stateless': row.kg.stateless, 'keygen_derivation': row.kg.derivation,
        'keygen_total': row.kg.total,
        'sign_blocks': row.sign.total, 'verify_blocks': row.verify,
    }


def write_vectors():
    VECTORS.mkdir(exist_ok=True)
    entries, rows = [], []
    for case in [sample(i) for i in range(4)] + [padding_case()]:
        row = run_case(case)
        if not row.accepted or len(row.sig) != 5131:
            raise ValueError(f'invalid generated vector {case.name}')
        entry = vector_entry(row)
        (VECTORS / entry['file']).write_bytes(row.sig)
        entries.append(entry)
        rows.append(row)
        print(entry['file'], entry['sha256'])
    if rows[0].sign.filter_trials < 2:
        raise ValueError('the first randomizer passed the filter; no filter vector from this case')
    negatives = []
    for entry, sig in negative_cases(rows[0], unfiltered_signature(rows[0])):
        args = (bytes.fromhex(entry['public_key_hex']), bytes.fromhex(entry['message_hex']), sig,
                bytes.fromhex(entry['context_hex']))
        verdict = mixed.verify(mixed.MIXED, *args)
        only = replay(mixed.MIXED, *args, skip=(entry['rejected_by'],))[0]
        if verdict[0] or not only or replay(mixed.MIXED, *args)[0]:
            raise ValueError(f'{entry["file"]} is not rejected by {entry["rejected_by"]} alone')
        entry['verify_blocks'] = verdict[1]
        path = VECTORS / entry['file']
        if path.exists() and entry['file'] in {e['file'] for e in entries}:
            if path.read_bytes() != sig:
                raise ValueError(f'{entry["file"]} would overwrite a positive vector')
        else:
            path.write_bytes(sig)
        negatives.append(entry)
        print(entry['file'], entry['rejected_by'], entry['sha256'])
    doc = {
        'suite': 'MIXED, reserve2 (14/9/11), local SL_WOTS_C_GRIND=7, '
                 'seed derivation HKDF-SHA256 info "SHRINCS stateless mixed-5131 v1"',
        'regenerate_from_repository_root': 'python3 -B proposal/mixed-layers/impl/experiment.py --write-vectors',
        'recompute_one': [
            'Import proposal/mixed-layers/impl/mixed.py as m. All *_hex strings decode with bytes.fromhex; null opt_rand_hex means None.',
            'key, kg = m.keygen(m.MIXED, seeds); public_key = key.pub',
            'signature, work = m.sign(key, message, context, opt_rand)',
            'ok, count = m.verify(m.MIXED, public_key, message, signature, context)',
        ],
        'seed_derivation': 'derived_seeds = HKDF-SHA256(salt = empty, IKM = the 48 seed bytes, '
                           'info = ASCII "SHRINCS stateless mixed-5131 v1", L = 48), split as '
                           'sk_seed || sk_prf || pk_seed. DRAFT keys use the seed bytes unchanged.',
        'seed_schedule': 'SHAKE256(ASCII("SHRINCS mixed experiment v1/" + seed_case + "/" + label)), '
                         'squeezed to the field length. Labels: key, message, context, opt_rand.',
        'negative_vectors_note': 'Each negative vector must be rejected. Exactly one check rejects '
                                 'it, named in rejected_by: a verifier without that check accepts '
                                 'it. Recompute with experiment.negative_cases.',
        'vectors': entries,
        'negative_vectors': negatives,
    }
    (VECTORS / 'manifest.json').write_text(json.dumps(doc, indent=2) + '\n', encoding='utf8')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-vectors', required=True, action='store_true')
    parser.parse_args()
    start = perf_counter()
    write_vectors()
    print(f'Wrote five verified vectors and the negative vectors in {perf_counter() - start:.3f} s.')
