"""Extract explicitly named declarations from pinned unmodified Lean source for local checks."""
import hashlib,re,tarfile
def sha(x):return hashlib.sha256(x).hexdigest()
def get(t,end):
    ms=[m for m in t if m.isfile() and m.name.endswith('/'+end)]
    assert len(ms)==1,(end,len(ms));return t.extractfile(ms[0]).read()
def decl(s,name):
    ls=s.splitlines();p=next(i for i,l in enumerate(ls) if re.match(r'^(?:(?:noncomputable |private )?)(?:abbrev|def|theorem|structure|inductive) '+re.escape(name)+r'(?=[\s:{(])',l))
    e=p+1
    while e<len(ls) and ls[e] and ls[e][0].isspace():e+=1
    return '\n'.join(ls[p:e])+'\n'
