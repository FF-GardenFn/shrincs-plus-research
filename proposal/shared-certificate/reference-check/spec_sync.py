"""Check that each fenced python block inside a DOC START/END envelope of SHRINCS.md is an in-order
line subsequence of impl/shrincs.py at the same commit (i.e. the specification's code equals the code run).

Usage, from the repository root:

    python3 -I -B proposal/shared-certificate/reference-check/spec_sync.py [--plant] <reference checkout> [...]

Each argument is a checkout of SHRINCS/shrincs-bip; nothing is written. With --plant, one character of the
H_msg_sl block is changed in memory before the comparison, and the check must then report it.
"""
import re
import sys
from pathlib import Path

STATELESS = {'T_sl', 'T_k', 'F', 'H', 'PRF', 'H_msg_sl', 'PRF_msg_sl', 'wots_tw_chain_iter',
             'wots_tw_message_to_indexes', 'wots_tw_pubkey_gen', 'wots_tw_sign', 'wots_tw_pubkey_from_sig',
             'xmss_node', 'xmss_sign', 'xmss_pubkey_from_sig', 'hypertree_sign', 'hypertree_verify',
             'fors_sk_gen', 'fors_node', 'fors_sign', 'fors_pubkey_from_sig', 'slh_dsa_digest_message',
             'slh_dsa_sign', 'slh_dsa_verify', 'shrincs_keygen', 'shrincs_sign', 'shrincs_verify', 'base_2b',
             'sha256', 'hmac_sha256'}
PLANT = '--plant' in sys.argv
checkouts = [a for a in sys.argv[1:] if a != '--plant']
if not checkouts:
    sys.exit(__doc__)
rc = 0
for arg in checkouts:
    wt = Path(arg)
    spec = (wt / 'SHRINCS.md').read_text(encoding='utf-8')
    impl = [l.rstrip() for l in (wt / 'impl' / 'shrincs.py').read_text(encoding='utf-8').splitlines()]
    seen, bad = [], []
    for m in re.finditer(r'<!-- DOC START (\S+) -->(.*?)<!-- DOC END \1 -->', spec, re.S):
        name, body = m.group(1), m.group(2)
        for block in re.findall(r'```py(?:thon)?\n(.*?)```', body, re.S):
            lines = [l.rstrip() for l in block.splitlines() if l.strip()]
            if PLANT and name == 'H_msg_sl':  # planted defect: the checker must flag it
                lines[-1] = lines[-1].replace('zeros(4)', 'zeros(5)')
            j = 0
            for l in impl:
                if j < len(lines) and l == lines[j]:
                    j += 1
            seen.append(name)
            if j != len(lines):
                bad.append((name, lines[j] if j < len(lines) else None))
    covered = sorted(STATELESS & set(seen))
    missing = sorted(STATELESS - set(seen))
    print(f'{wt.name}: {len(seen)} code blocks; not found in impl in order: {bad or "none"}; '
          f'stateless functions covered: {len(covered)}; stateless functions with no DOC code block: {missing}')
    rc |= bool(bad)
sys.exit(rc)
