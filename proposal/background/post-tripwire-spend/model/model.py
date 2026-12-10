"""Offline scenario calculator. See REPORT.md; run from any directory with -B."""
from __future__ import annotations
import argparse
import csv
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import sys

from wire import INPUT, OUTPUT, SIGSCRIPT, ceildiv, compact, control, field, push, signed, stack, weight

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
VN = ROOT / 'proposal' / 'spec' / 'vnprc'
M = (1, 5, 20)
KINDS = ('SL5777', 'SL5131', 'SF0', 'SFk')
OPS = ('plain', 'plain-one-key', 'certificate', 'OP_CC', 'OP_CIV', 'conduition', 'recovery')
RATES = (1, 10, 50, 100)
COHORTS = {'all': ('p2pkh','p2pk','p2sh','p2wsh','p2wpkh','p2tr','multisig'),
           'visible': ('p2pk','p2tr','multisig')}
CAP = 4_000_000
BPD = 144


@dataclass(frozen=True)
class Params:
    k: int = 10                       # prior uses of each signing key
    sf_depth: int = 255                # unbalanced tree; last two leaves at same depth
    lower: str = '1/2'                 # target fraction of all inputs in ONE sharing group
    layout: str = 'normal'             # selected shallow branch: normal, aux or ecc
    hashflag: int = 1                  # explicit SIGHASH_ALL; 0: hypothetical implicit ALL
    civ_leaves: int = 10               # fixed-height padded auxiliary subtree
    key_leaves: int = 100              # deterministic common-key candidates
    nonce: int = 32
    vout_mode: str = 'fixed4'          # or minimal Script number
    vout: int = 0
    civ_true: int = 1                  # VERIFY form leaves no value; append OP_TRUE
    ref_bytes: int = 0                 # optional selector payload on key-sharing followers
    recovery_form: str = 'full'        # or hash (push 32-byte id; first supplies full pubkey)
    cert_header: int = 3               # accounting model, constrained by README table
    cert_ref: int = 4
    days: int = 180                    # phase one registration window
    aggregators: int = 1               # roots per occupied block
    prefix_hex: int = 8                # jsalser lookup prefix in hex digits (packed)
    delay: int = 100                   # jsalser maturity, blocks
    expiry_days: int = 30
    redundancy: int = 1                # Rubin alternative commitments per wallet
    block_tx_depth: int = 11           # separate txid-in-block proof
    header_bytes: int = 0              # 80 if shipping header too; chain still authenticated
    locator_bytes: int = 12            # height, tx index, vout
    detached_bytes: int = 0            # optional reveal-only Rubin opening, not mandated
    zk_bytes: int = 0                  # 0: unspecified, no numerical claim
    legacy_sig: int = 72               # historical and current ECDSA example, incl. hash type
    legacy_key: int = 33               # compressed; e.g., 65 for uncompressed
    original_script: int = 25          # illustrative P2PKH; explicit PQOP archive only
    anchor_base_bytes: int = 137       # stripped anchor tx for txid proof, incl OP_RETURN root


def height(n):
    return (n-1).bit_length() if n >= 1 else 0


def sigsize(kind, p, offset=0):
    if kind.startswith('SL'):
        return int(kind[2:])
    used = (0 if kind == 'SF0' else p.k) + offset
    if not p.sf_depth or used > p.sf_depth:
        return 5777                    # signer uses stateless backup on exhaustion
    depth = min(used + 1, p.sf_depth)
    return 1 + 16 + ceildiv(min(depth,64), 8) + 2 + 512 + 16*depth


def num(n):
    if n == 0:
        return b''
    b = n.to_bytes(ceildiv(n.bit_length(), 8), 'little')
    return b + (b'\0' if b[-1] & 128 else b'')


def num_push(n):
    return bytes([0x50+n]) if 1 <= n <= 16 else push(num(n))


def civ_script(p):
    outno = push(p.vout.to_bytes(4,'little')) if p.vout_mode == 'fixed4' else num_push(p.vout)
    # Symbolic opcode bytes for size only. Spend-time input position is a stack argument.
    return push(bytes(p.nonce)) + push(bytes(32)) + outno + bytes(1) + b'\x51'*p.civ_true


def civ_witness(p, depth, input_position=0):
    if input_position < 0:
        raise ValueError('negative outpoint location')
    return stack(num(input_position), civ_script(p), control(depth))


def depths(p):
    return {'normal': (1,2), 'aux': (2,1), 'ecc': (2,2)}[p.layout]


def fraction_label(f):
    return str(Fraction(f))


def bnum(x, digits=6):
    return f'{x:.{digits}f}'


def gsize(m, f):
    return m*f.numerator // f.denominator


@lru_cache(None)
def sweep(op, kind, m, f, p):
    g = gsize(m, f)
    same = op in ('plain-one-key','certificate','OP_CC')
    lengths = [sigsize(kind,p,i if same and i < g else 0) for i in range(m)]
    base_sigs = sum(lengths)
    refweight = weight([signed(s, hashflag=p.hashflag) for s in lengths])
    normal, aux = depths(p)
    if op in ('plain','plain-one-key','certificate'):
        normal = 1
    full = lambda s, d=normal: signed(s, d, p.hashflag)
    ws = [full(s) for s in lengths]
    nsig = m
    payload = base_sigs
    framing = 0
    share = g if g >= 2 and op not in ('plain','plain-one-key') else 0
    status = 'modeled'
    if op == 'certificate' and kind.startswith('SF'):
        status, share = 'unavailable: ordinary same-key signatures', 0
    elif op == 'certificate' and kind == 'SL5131':
        status = 'extrapolation: mixed top, same group framing'
    elif op == 'recovery' and kind.startswith('SF'):
        status = 'conditional: separate recovery signer has intact state'
    if share or (op == 'recovery' and g == 1):
        s = lengths[0]
        if op == 'certificate':
            c = 704 if kind == 'SL5777' else 658
            framing = p.cert_ref*g + p.cert_header
            ws[0] = full(s + p.cert_ref + p.cert_header)
            ws[1:g] = [full(t-c+p.cert_ref) for t in lengths[1:g]]
            payload -= c*(g-1)
        else:
            payload -= sum(lengths[1:g])
            nsig -= g-1
            if op == 'OP_CC':
                follower = stack(bytes(1), control(aux))
            elif op == 'OP_CIV':
                follower = civ_witness(p, aux + height(p.civ_leaves))
            else:
                d = aux + (height(p.key_leaves) if op == 'conduition' else 0)
                script = SIGSCRIPT
                args = [bytes(s)+b'\x01'*p.hashflag]
                if op == 'recovery' and p.recovery_form == 'hash':
                    script = push(bytes(32)) + bytes(1)
                    args.append(bytes(48))
                ws[0] = stack(*args, script, control(d))
                sel = [bytes(p.ref_bytes)] if p.ref_bytes else []
                follower = stack(*sel, script, control(d))
            ws[1:g] = [follower]*(g-1)
    w = weight(ws)
    return dict(status=status, candidate_inputs=g if op != 'plain' else 0,
                sharing_inputs=share, followers=max(0,share-1), signatures=nsig,
                first_witness_B=len(ws[0]), next_witness_B=len(ws[1]) if m>1 else '',
                last_witness_B=len(ws[-1]), witnesses_B=sum(map(len,ws)), weight_WU=w,
                vbytes=ceildiv(w,4), baseline_WU=refweight, baseline_sig_B=base_sigs,
                transmitted_sig_B=payload, group_framing_B=framing,
                saved_WU=refweight-w, saved_tx_pct=bnum(100*(refweight-w)/refweight),
                wire_saving_over_sig_pct=bnum(100*(refweight-w)/base_sigs),
                gross_sig_saved_B=base_sigs-payload, net_sig_saved_B=base_sigs-payload-framing,
                gross_sig_pct=bnum(100*(base_sigs-payload)/base_sigs),
                net_sig_pct=bnum(100*(base_sigs-payload-framing)/base_sigs))


def counts():
    with (VN/'data/raw/quantum-by-type.csv').open() as f:
        return {r['output_type']: int(r['outputs']) for r in csv.DictReader(f)}


def groups(c, types, m):
    hist = {}
    for t in types:
        full, rem = divmod(c[t],m)
        hist[m] = hist.get(m,0) + full
        if rem:
            hist[rem] = hist.get(rem,0)+1
    return hist


def grids(p):
    result, network = [], []
    c = counts()
    for frac in (Fraction(1), Fraction(p.lower)):
        for op in OPS:
            for kind in KINDS:
                for m in M:
                    tags = dict(option=op, signature=kind, m=m, eligibility=fraction_label(frac))
                    s = sweep(op, kind, m, frac, p)
                    for r in RATES:
                        result.append(dict(**tags, feerate_sat_vB=r, **s, fee_sat=s['vbytes']*r,
                                           fee_saved_sat=(ceildiv(s['baseline_WU'],4)-s['vbytes'])*r))
                    for cohort, types in COHORTS.items():
                        h = groups(c, types, m)
                        all_w = sum(n*sweep(op,kind,i,frac,p)['weight_WU'] for i,n in h.items())
                        days = all_w/(CAP*BPD)
                        network.append(dict(**tags, cohort=cohort, status=s['status'],
                                            utxos=sum(i*n for i,n in h.items()), participants=sum(h.values()),
                                            weight_WU=all_w, full_blocks=bnum(all_w/CAP),
                                            full_days=bnum(days,9), days_at_25pct=bnum(4*days,9)))
    return result, network


def write_tsv(path, rows):
    with path.open('w', encoding='utf-8', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), delimiter='\t',lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def validate(p):
    if not (0 <= Fraction(p.lower) < 1 and p.k >= 0 and 0 <= p.sf_depth <= 255
            and p.recovery_form in ('full','hash') and p.vout_mode in ('fixed4','minimal')
            and p.layout in ('normal','aux','ecc') and 1 <= p.civ_leaves <= 2**126
            and 1 <= p.key_leaves <= 2**126 and 0 <= p.vout < 2**32 and 0 <= p.nonce <= 520
            and 0 <= p.ref_bytes <= 520 and p.hashflag in (0,1) and p.civ_true in (0,1)
            and 0 <= p.prefix_hex <= 40 and p.days > 0 and p.aggregators > 0 and p.redundancy > 0
            and p.block_tx_depth in range(33) and min(p.delay,p.expiry_days,p.cert_header,p.cert_ref,
                p.header_bytes,p.locator_bytes,p.detached_bytes,p.zk_bytes,p.anchor_base_bytes) >= 0
            and 0 < p.legacy_sig <= 80 and p.legacy_key in (33,65) and 0 <= p.original_script <= 10000):
        raise ValueError("invalid parameters")


def generate(dest, p):
    from phase import phases
    from report import report
    validate(p)
    dest = Path(dest).resolve()
    if dest != HERE and HERE not in dest.parents:
        raise ValueError('destination must be in the study model directory')
    if p != Params() and dest == HERE:
        raise ValueError('use a subdirectory for a noncanonical scenario')
    if p != Params() and (dest/'REPORT.md').exists():
        raise ValueError('choose a directory without a canonical report')
    dest.mkdir(parents=True, exist_ok=True)
    rows, net = grids(p)
    ph, rv = phases(p)
    for name, records in [('results',rows),('network',net),('phase1',ph),('reveals',rv)]:
        write_tsv(dest/(name+'.tsv'),records)
    # The textual discussion is for the explicitly documented canonical assumptions.
    if p == Params():
        (dest/'REPORT.md').write_text(report(p,rows,net,ph,rv),encoding='utf-8')
    (dest/'parameters.json').write_text(json.dumps(vars(p), indent=2, sort_keys=True)+'\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dest', type=Path, default=HERE)
    parser.add_argument('--set', action='append', default=[], metavar='NAME=VALUE')
    args = parser.parse_args()
    p = Params()
    for entry in args.set:
        key,val = entry.split('=',1)
        if key not in vars(p): parser.error('unknown parameter '+key)
        p = replace(p, **{key:type(getattr(p,key))(val)})
    from regress import gates
    gates()
    generate(args.dest,p)
    print('Wrote tables to', args.dest.resolve().relative_to(ROOT))


if __name__ == '__main__':
    # Share types/caches between direct execution and imports in report/phase.
    sys.modules['model'] = sys.modules[__name__]
    main()
