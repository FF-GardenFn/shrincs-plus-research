"""Serialized shapes and exact packing. Integer WU until each transaction is billed."""
from functools import lru_cache
import wire as v

CS = v.compact_size
MAX = v.MAX_STANDARD_TX_WEIGHT
BLOCK = v.MAX_BLOCK_WEIGHT
SIG = (5777, 548)
DEPTH = 7
SLOTS = 1 << DEPTH
SIGN_RATE = 2
HIGH_RATE = 20
PAYER_FUNDS = 5_000_000
VERSION, LOCK, SEQUENCE = 2, 0, 0xfffffffe
CUTOFF, DEPTH_MARGIN = 1_000_000, 6       # synthetic heights; never consulted as wall time
ROOT_TAG, RECORD_TAG, PROOF_TAG = b'MPRT', b'MPRC', b'MPPF'

def pqin(s):
    # Size proxy for a newly activated PQ leaf with a 32-byte verifier key.
    return v.TxIn(witness=[bytes(s), v.push_data(bytes(32)) + b'\xac', b'\xc1'])

def opret(payload):
    return v.TxOut(0, b'\x6a' + v.push_data(payload))

EC_IN = v.make_input('p2wpkh')
EC_CHANGE = v.TxOut(0, v.p2wpkh_spk())
PQ_OUT = v.TxOut(0, v.final_p2mr_spk())
PQ_PAYER = pqin(548)
ROOT_OUT = opret(ROOT_TAG + bytes(32))
REC_OUT = opret(RECORD_TAG + bytes(36 + 32))
PROOF_OUT = opret(PROOF_TAG + bytes(4 + 1 + 32 * DEPTH))
ANCHOR = {a: v.Transaction(VERSION, [EC_IN], [o, EC_CHANGE], LOCK).vsize
          for a, o in [('root', ROOT_OUT), ('record', REC_OUT)]}
LATER = {s: v.Transaction(VERSION, [pqin(s)], [PQ_OUT], LOCK).vsize for s in SIG}
PAIR_W = 4 * (EC_IN.base_size + PQ_OUT.size) + EC_IN.witness_size
PAYER_W = {'direct': 0,
           'early': 4 * (EC_IN.base_size + EC_CHANGE.size) + EC_IN.witness_size,
           'root': 4 * (PQ_PAYER.base_size + PQ_OUT.size) + PQ_PAYER.witness_size,
           'record': 4 * (PQ_PAYER.base_size + PQ_OUT.size) + PQ_PAYER.witness_size}

def ceil4(w):
    return (w + 3) // 4

@lru_cache(maxsize=None)
def shape(m, mode):
    """(weight, proof output bytes, sponsor marginal WU); m owners, one tx."""
    assert m > 0
    pay = int(mode != 'direct')
    proofs = m if mode == 'root' else 0
    header = 4 * (8 + len(CS(m + pay)) + len(CS(m + pay + proofs))) + 2
    return (PAIR_W * m + PAYER_W[mode] + 4 * PROOF_OUT.size * proofs + header,
            proofs * PROOF_OUT.size, PAYER_W[mode])

@lru_cache(maxsize=None)
def cap(mode):
    lo, hi = 0, MAX // PAIR_W + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if shape(mid, mode)[0] <= MAX:
            lo = mid
        else:
            hi = mid
    return lo

def groups(n, size):
    f, r = divmod(n, size)
    return [size] * f + ([r] if r else [])

@lru_cache(maxsize=None)
def pack(n, mode):
    """(confirmed tx count, WU, billed vB, proof vB, sponsor WU). Empty means no tx."""
    c = cap(mode)
    nfull, rem = divmod(n, c)
    txs = wu = vb = proof = sponsor = 0
    for m, mult in ((c, nfull), (rem, int(rem != 0))):
        if mult:
            w, b, s = shape(m, mode)
            txs += mult
            wu += mult * w
            vb += mult * ceil4(w)
            proof += mult * b
            sponsor += mult * s
    return txs, wu, vb, proof, sponsor

def check_weights():
    # Independent serialization, including CompactSize boundary cases and size caps.
    for mode in PAYER_W:
        for m in (1, 126, 127, 128, 251, 252, 253, cap(mode), cap(mode) + 1):
            ins, outs = [EC_IN] * m, [PQ_OUT] * m
            if mode != 'direct':
                ins.append(EC_IN if mode == 'early' else PQ_PAYER)
                outs.append(EC_CHANGE if mode == 'early' else PQ_OUT)
            if mode == 'root':
                outs.extend([PROOF_OUT] * m)
            tx = v.Transaction(VERSION, ins, outs, LOCK)
            assert (tx.weight, tx.vsize) == (shape(m, mode)[0], ceil4(shape(m, mode)[0]))
        assert shape(cap(mode), mode)[0] <= MAX < shape(cap(mode) + 1, mode)[0]
    # Direct rows from the original study, before any withdrawals.
    assert cap('direct') == 900
    for n, wu in ((128, 56874), (1000, 444100), (10000, 4440680)):
        assert pack(n, 'direct')[1] == wu, (n, pack(n, 'direct'))
