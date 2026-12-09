"""Device-side prefilter and an independent transaction group payload codec."""
from hmac import digest as hmac_digest, new as mac
from struct import Struct
from stateless import CERT, SIZE, TAG, U32, bound, digest, top, verify

HEADER = Struct('>BH')
INDEX = Struct('>I')
MAX_G = 1000  # format limit; the recommended device policy is 20
DEVICE_CAP = 20


def header(depth, count):
    if not 1 <= depth <= 3 or not 2 <= count <= MAX_G:
        raise ValueError('depth or count out of range')
    return HEADER.pack(0xd0 + depth, count)


def ordered(ids):
    if any(not 0 <= i < 2**32 for i in ids) or any(a >= b for a, b in zip(ids, ids[1:])):
        raise ValueError('input indices must strictly increase')


def group_key(sk_prf):
    key = hmac_digest(sk_prf, b'lane D: group key v1', 'sha256')
    return mac(key, digestmod='sha256')  # cache both key pads once per key


def select(signer, gkey, items, device_nonce, ctx=b'', depth=1):
    """Model the private part, after committing the complete tuple and its budget.

    Nonce is fresh from the device in deployment; tests use reproducible bytes.
    Caller receives NO intermediate output. Never export this as a trial oracle.
    """
    items = tuple(items)
    if len(items) > DEVICE_CAP:
        raise ValueError('device group cap exceeded')
    ordered([i for i, m in items])
    if len(device_nonce) != 16 or len(ctx) > 255 or any(len(m) != 32 for i, m in items):
        raise ValueError('nonce, context or message length')
    frame = (signer.pub + device_nonce + header(depth, len(items)) + bytes([len(ctx)]) + ctx
             + b''.join(U32(i) + m for i, m in items))
    prf = gkey.copy()
    prf.update(frame)
    seed = int.from_bytes(prf.digest()[:16], 'big')
    results, counts = [], []
    target = None
    for slot, (_, msg) in enumerate(items):
        payload = bound(signer.pub, msg, ctx)
        # Distinct inputs per slot/try inside the batch. One independent group
        # PRF seed, no per-draw seed generation hash. Limited to 96 counter bits.
        start = seed ^ (slot << 96)
        for attempt in range(1 << 96):
            candidate = signer.trial((start ^ attempt).to_bytes(16, 'big'), payload)
            prefix = top(candidate[1], depth)
            if target is None or prefix == target:
                break
        else:
            raise RuntimeError('counter exhausted; fail closed')
        target = prefix
        results.append(candidate)
        counts.append(attempt + 1)
    return results, counts


def encode(depth, indexed):
    indexed = tuple(indexed)
    head = header(depth, len(indexed))
    ordered([i for i, _ in indexed])
    width = CERT * depth
    common = indexed[0][1][-width:]
    if any(len(s) != SIZE or s[:1] != TAG or s[-width:] != common for _, s in indexed):
        raise ValueError('not matching stateless signatures')
    return (head + b''.join(U32(i) for i, _ in indexed)
            + b''.join(s[:-width] for _, s in indexed) + common)


def expand(packet, authorized):
    """authorized maps actual input indices to (full public key, sighash, context).

    The real node derives this input map from the transaction and spent outputs.
    No cryptographic verification is skipped by the caller.
    """
    if len(packet) < HEADER.size:
        raise ValueError('short header')
    tag, count = HEADER.unpack_from(packet)
    depth = tag - 0xd0
    header(depth, count)
    cut = SIZE - CERT * depth
    start = HEADER.size + INDEX.size * count
    if len(packet) != start + count * cut + SIZE - cut:
        raise ValueError('noncanonical length')
    ids = [INDEX.unpack_from(packet, HEADER.size + INDEX.size * j)[0] for j in range(count)]
    ordered(ids)
    if any(i not in authorized for i in ids):
        raise ValueError('unassigned input')
    pub = authorized[ids[0]][0]
    tail = packet[-(SIZE - cut):]
    target, out = None, []
    for j, i in enumerate(ids):
        actual, msg, ctx = authorized[i]
        body = packet[start + j*cut:start + (j+1)*cut]
        if len(pub) != 48 or actual != pub or body[:1] != TAG:
            raise ValueError('mixed key or mode')
        pre = top(digest(pub, body[1:17], bound(pub, msg, ctx)), depth)
        if target is not None and pre != target:
            raise ValueError('wrong route')
        target = pre
        out.append((i, body + tail))
    return out


def verify_members(authorized, members):
    return [verify(authorized[i][0], authorized[i][1], s, authorized[i][2]) for i, s in members]
