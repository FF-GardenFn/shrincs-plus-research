"""Regenerate inspectable full-parameter witnesses and raw private-filter counts."""
import json
import math
from hashlib import sha256
from pathlib import Path
from statistics import mean, median, stdev
from group import encode, expand, group_key, select, verify_members
from stateless import CERT, SIZE, Signer, bound, digest, indices, top, verify

HERE = Path(__file__).resolve().parent
FIX = HERE / 'vectors'
SEEDS = bytes(range(48))  # public fixture keys only


def label(s):
    return sha256(s.encode('ascii')).digest()


def flip(s, pos):
    return s[:pos] + bytes([s[pos] ^ 1]) + s[pos+1:]


def bad_frame(packet, tx):
    try:
        expand(packet, tx)
    except ValueError:
        return
    raise AssertionError('accepted malformed frame')


def main():
    FIX.mkdir(exist_ok=True)
    signer = Signer(SEEDS)
    gkey = group_key(SEEDS[16:32])
    pub = signer.pub
    manifest = {'public_key': pub.hex(), 'test_seed': SEEDS.hex(), 'context': '', 'groups': []}
    print('CHECKED public key:', pub.hex())
    for depth, size in [(1, 2), (1, 5), (2, 2)]:
        name = f'd{depth}-g{size}'
        items = [(3*j+1, label(f'{name} input {j}')) for j in range(size)]
        # Illustrative pair: fixture v2 shares exactly nine route bits. This
        # convenience for inspecting the boundary is not used in the histogram.
        nonce = label('d1-g2 nonce v2' if name == 'd1-g2' else f'{name} nonce')[:16]
        authorized = {i: (pub, m, b'') for i, m in items}
        selected, trials = select(signer, gkey, items, nonce, depth=depth)
        members = [(i, signer._finish(c)) for (i, m), c in zip(items, selected)]
        checks = verify_members(authorized, members)
        assert all(ok and 467 <= n <= 2792 for ok, n in checks)
        width = depth * CERT
        cut = SIZE - width
        cert = members[0][1][cut:]
        packet = encode(depth, members)
        decoded = expand(packet, authorized)
        assert decoded == members and verify_members(authorized, decoded) == checks
        assert len(packet) == SIZE*size - (size-1)*width + 3 + 4*size
        (FIX / f'{name}.group.bin').write_bytes(packet)
        (FIX / f'{name}.suffix.bin').write_bytes(cert)
        prefix, trees, leaf_ids, evidence = None, [], [], []
        for (i, m), (_, sig) in zip(items, members):
            assert sig[cut:] == cert and len(sig) == 5777
            dig = digest(pub, sig[1:17], bound(pub, m, b''))
            _, tree, leaf = indices(dig)
            p = top(dig, depth)
            assert prefix in (None, p)
            prefix = p
            trees.append(f'{tree:09x}')
            leaf_ids.append(leaf)
            evidence.append(dict(input=i, message=m.hex(), R=sig[1:17].hex(),
                                 tree=f'{tree:09x}', leaf=leaf, sha256=sha256(sig).hexdigest()))
            (FIX / f'{name}-i{i}.sig').write_bytes(sig)
        assert len(set(m for i, m in items)) == size and len(set(trees)) == size
        if name == 'd1-g2':
            assert 36-(int(trees[0],16)^int(trees[1],16)).bit_length() == 9
        sd = sha256(cert).hexdigest()
        print(f'CHECKED {name}: prefix={prefix}; trees={",".join(trees)}; bottom leaves={leaf_ids}; trials={trials}')
        print(f'  SHA256 [{cut}:{SIZE}]={sd}; plain={size*SIZE} grouped={len(packet)}; exact+verified={size}; blocks={[c for ok,c in checks]}')
        manifest['groups'].append(dict(label=name, depth=depth, nonce=nonce.hex(), members=evidence,
                                       prefix=prefix, suffix_size=width, suffix_sha256=sd,
                                       trials=trials, verify_blocks=[x[1] for x in checks]))

        bad_frame(packet + b'\x00', authorized)
        bad_frame(packet[:-1], authorized)
        bad_frame(b'\xc0' + packet[1:], authorized)
        bad_frame(packet[:7] + packet[3:7] + packet[11:], authorized)
        bad_frame(packet, {i: (flip(pub, 0) if j else pub, m, b'') for j, (i,m) in enumerate(items)})
        bad_frame(packet, {items[0][0]: authorized[items[0][0]]})
        assert not any(ok for ok, n in verify_members(authorized, expand(flip(packet, len(packet)-1), authorized)))
        _, first = members[0]
        for pk, msg, sig, ctx in [
            (pub, items[1][1], first, b''), (flip(pub, 47), items[0][1], first, b''),
            (pub, items[0][1], flip(first, 0), b''), (pub, items[0][1], first, b'x'),
            (pub, items[0][1], flip(first, 17), b''), (pub, items[0][1], first[:-1], b''),
        ]:
            assert not verify(pk, msg, sig, ctx)[0]
        # Each member still requires its own authorization.
        assert verify_members(authorized, [(members[0][0], flip(first, 17)), members[1]])[0][0] is False
        bad_frame(packet, {i: (pk, flip(m, 0) if i == items[0][0] else m, ctx)
                           for i, (pk, m, ctx) in authorized.items()})
    print('CHECKED malformed length/tag/map/key/route rejected; changed message/context/companion root/FORS/certificate rejected')
    (FIX / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')

    # Exactly two messages per independent run; no tree work is needed to
    # measure a private search. Use actual full-parameter public key and hashes.
    counts = []
    for run in range(256):
        items = [(j, label(f'hist {run} message {j}')) for j in (0, 1)]
        candidates, trials = select(signer, gkey, items, label(f'hist {run} nonce')[:16])
        assert top(candidates[0][1], 1) == top(candidates[1][1], 1) and trials[0] == 1
        counts.append(trials[1])
    ordered = sorted(counts)
    print(f'CHECKED {len(counts)} nine-bit searches: total={sum(counts)} mean={mean(counts):.3f} median={median(counts):g}'
          f' empirical-p99={ordered[math.ceil(.99*len(counts))-1]} range={min(counts)}..{max(counts)} sample-SD={stdev(counts):.3f}')
    (FIX / 'trials.csv').write_text('run,trials\n' + ''.join(f'{i},{n}\n' for i,n in enumerate(counts)))


if __name__ == '__main__':
    main()
