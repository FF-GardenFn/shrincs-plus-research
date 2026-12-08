#!/usr/bin/env python3
"""Compare a lane's real file with its skeleton version: declaration headers (text up to the proof) must be identical.
usage: iface-diff.py <real.lean> <skeleton.lean>   prints declarations missing or differing; exit 0 always"""
import sys, re
HEAD = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+(\S+)')
def decls(path):
    out = {}; cur = None; buf = []
    for line in open(path).read().split('\n'):
        m = HEAD.match(line)
        if m or (line[:1] not in ('', ' ', '\t', '|') and not line.startswith(('--', '/-'))):
            if cur: out[cur] = ' '.join(' '.join(buf).split())
            cur = (m.group(1) in ('theorem', 'lemma'), m.group(2)) if m else None; buf = []
        if cur: buf.append(line)
    if cur: out[cur] = ' '.join(' '.join(buf).split())
    return out
def stmt(isthm, text):
    if not isthm: return text
    d = 0
    for i, c in enumerate(text):
        if c in '([{⟨': d += 1
        elif c in ')]}⟩': d -= 1
        elif c == ':' and text.startswith(':=', i) and d <= 0: return text[:i].strip()
    return text
r = decls(sys.argv[1]); s = decls(sys.argv[2]); bad = 0
for k, v in s.items():
    if k not in r: print('MISSING in real:', k[1]); bad += 1
    elif stmt(k[0], r[k]) != stmt(k[0], v): print('DIFFERS:', k[1]); bad += 1
extra = [k[1] for k in r if k not in s]
print(f'{sys.argv[1].split("/")[-1]}: {len(s)} skeleton declarations, {bad} missing or differing, {len(extra)} only in real')
