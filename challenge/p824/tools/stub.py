#!/usr/bin/env python3
"""Speculative interface skeleton: replace every theorem/lemma proof in the given Lean files by `sorry`, keeping all
statements and definitions, so that downstream files can be compiled before the real proofs build. Heuristic and textual:
the proof starts at the first `:=` at bracket depth 0 after the keyword and ends before the next command at column 0.
NEVER for a tree that is submitted: the final clean build and the axioms check reject `sorryAx`.
usage: stub.py <file.lean> [...]   (rewrites in place; prints counts)"""
import sys, re, pathlib
HEAD = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|nonrec)\s+)*(theorem|lemma)\b')
CMD = re.compile(r'^(?:@\[|/--|/-!|--|theorem\b|lemma\b|def\b|abbrev\b|instance\b|structure\b|inductive\b|class\b|namespace\b|'
                 r'section\b|end\b|open\b|variable\b|private\b|protected\b|public\b|noncomputable\b|nonrec\b|omit\b|include\b|'
                 r'set_option\b|attribute\b|local\b|scoped\b|example\b|universe\b|macro\b|notation\b|syntax\b|export\b|mutual\b|'
                 r'irreducible_def\b|opaque\b|unseal\b|seal\b|import\b|#)')
OPEN = '([{⟨'; CLOSE = ')]}⟩'
def proof_start(text, i):
    """index just after the first ':=' at depth 0, scanning from i; None if a column-0 command comes first"""
    depth = 0; n = len(text)
    while i < n:
        c = text[i]
        if text.startswith('--', i):
            j = text.find('\n', i); i = n if j < 0 else j; continue
        if text.startswith('/-', i):
            j = text.find('-/', i + 2); i = n if j < 0 else j + 2; continue
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"': j += 2 if text[j] == '\\' else 1
            i = j + 1; continue
        if c in OPEN: depth += 1
        elif c in CLOSE: depth -= 1
        elif c == ':' and text.startswith(':=', i) and depth <= 0: return i + 2
        elif c == '|' and depth <= 0 and text[i-1] == '\n': return None      # pattern-matching theorem: leave it
        i += 1
    return None
for name in sys.argv[1:]:
    p = pathlib.Path(name); lines = p.read_text().split('\n'); out = []; k = 0; done = skipped = 0
    while k < len(lines):
        if not HEAD.match(lines[k]): out.append(lines[k]); k += 1; continue
        e = k + 1                                       # end of this declaration: next command at column 0
        while e < len(lines) and not (lines[e][:1] not in ('', ' ', '\t', '|') and CMD.match(lines[e])): e += 1
        while e > k + 1 and lines[e-1].strip() == '': e -= 1
        block = '\n'.join(lines[k:e]); s = proof_start(block, 0)
        if s is None: out.extend(lines[k:e]); skipped += 1
        else: out.extend((block[:s] + ' sorry').split('\n')); done += 1
        k = e
    p.write_text('\n'.join(out)); print(f'{p.name}: {done} proofs stubbed, {skipped} left as written')
