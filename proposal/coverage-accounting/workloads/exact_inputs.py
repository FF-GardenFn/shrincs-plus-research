"""Read exact accepted counts by parameter tuple. Rounded samples are never inputs."""
import json
import re
from fractions import Fraction as F
from functools import lru_cache

RATIONAL = re.compile(r'(?:0|1|[0-9]+/[1-9][0-9]*)\Z')
PAIR_ENCLOSURE = 'exact rational endpoints for the C(2) enclosure '


def fraction(v):
    if isinstance(v, dict):
        for n, d in (('numerator','denominator'), ('successes','denominator')):
            if n in v and d in v:
                return F(int(v[n]), int(v[d]))
        for key in ('fraction', 'exact_fraction', 'C_fraction', 'C', 'value', 'exact'):
            if key in v:
                return fraction(v[key])
    if isinstance(v, str) and RATIONAL.fullmatch(v.strip()):
        return F(v)
    if type(v) is int and v in (0, 1):
        return F(v)


def combine(values, index, value):
    """Intersect exact or rational interval evidence, rejecting contradictions."""
    if value is None:
        return
    assert index >= 0
    a, b = value if isinstance(value, tuple) else (value, value)
    if index in values:
        old = values[index]
        lo, hi = old if isinstance(old, tuple) else (old, old)
        a, b = max(a, lo), min(b, hi)
    assert 0 <= a <= b <= 1, ('conflicting accepted counts', index, a, b)
    values[index] = a if a == b else (a, b)


def collect(values, record):
    """Only use exact numerator/denominator data from accepted-event records."""
    if record.get('curve', 'exact') not in ('exact', 'accepted', 'accepted histories'):
        return
    r = record.get('r', record.get('visits'))
    if r is not None:
        combine(values, int(r), fraction(record))
    for field in ('C','C_exact','exact_C','known_fractions','exact_fractions','C_rational',
                  'rational_C','known_C','exact_values','values_by_r','exact_by_r',
                  'C_fractions','fractions','exact_counts','accepted_fractions'):
        seq = record.get(field)
        if isinstance(seq, list):
            seq = dict(enumerate(seq))
        if not isinstance(seq, dict):
            continue
        for key, value in seq.items():
            if isinstance(value, dict):
                key = value.get('r', key)
            if str(key).isdigit():
                combine(values, int(key), fraction(value))
    for key, value in record.items():
        match = re.fullmatch(r'C(?:\((\d+)\)|_?(\d+))(?:_exact|_fraction)?', key)
        if match:
            combine(values, int(match[1] or match[2]), fraction(value))


def records(obj, label=None):
    if isinstance(obj, list):
        for item in obj:
            yield from records(item, label)
    elif isinstance(obj, dict):
        if any(k in obj for k in ('parameters','name','setting','t','r','C','known_fractions')):
            yield obj, label
        else:
            for key, value in obj.items():
                yield from records(value, key)


@lru_cache(None)
def read(folder):
    result, lines = [], []
    for file in sorted(folder.iterdir()):
        if file.suffix not in ('.json', '.jsonl', '.out') or not file.is_file():
            continue
        text = file.read_text(encoding='utf8')
        if file.suffix == '.out':
            lines.extend(text.splitlines())
        elif file.suffix == '.jsonl':
            for line in text.splitlines():
                if line.strip():
                    result.extend(records(json.loads(line)))
        else:
            result.extend(records(json.loads(text)))
    return result, lines


def exact_rows(folder, setting, initial):
    entries = dict(initial)
    params = setting.parameters
    names = {x for x in (setting.name, setting.alias) if x}
    keys = ('K','B','t','k','m_max') if 'K' in params else ('t','k','m_max')
    def key(p):
        return tuple(p.get(k, p.get('m') if k=='m_max' else None) for k in keys)
    want = key(params)
    entries_json, lines = read(folder)
    for rec, label in entries_json:
        fields = rec.get('parameters', rec)
        if not isinstance(fields, dict):
            continue
        got = key(fields)
        if None not in got:
            if got != want:
                continue
        else:
            if rec.get('name', rec.get('setting', label)) not in names:
                continue
            if any(a is not None and a!=b for a,b in zip(got,want)):
                continue
        collect(entries, rec)
    # The sibling records also have named rational lines and a saved fourth count.
    tuple_name = '('+','.join(map(str,want))+')'
    names.add(tuple_name)
    if want == (65536,12,112):
        names.update(('published','PORS+FP component'))
    for line in lines:
        line = re.sub(r'^(?:CHECKED\s+)?(?:saved\s+)?', '', line.strip())
        if want == (65536,12,112) and line.startswith(PAIR_ENCLOSURE):
            combine(entries, 2, tuple(map(F, line.split()[-2:])))
            continue
        # PORS lists C before any target-untested U or disjointness fraction.
        if line.startswith('exact '+tuple_name+' '):
            match = re.match(r'exact \S+\s+C\((\d+)\)\s+(\d+/\d+)(?=\s|$)', line)
            if match:
                combine(entries, int(match[1]), F(match[2]))
            continue
        if line.startswith(('BPORS+FP ', 'PORS+FP ')):
            line=line.split(' ',1)[1].lstrip()
        if not any(line.startswith(name+' ') for name in names):
            continue
        # The exact H on a BPORS interval line drops the target test.
        bounds = re.search(r'\br=(\d+)\s+C lower (\d+/\d+) upper (\d+/\d+)(?=\s|$)', line)
        if bounds:
            combine(entries, int(bounds[1]), (F(bounds[2]), F(bounds[3])))
            continue
        for pattern in (r'\bC\((\d+)\)\s*[=:]\s*(\d+/\d+)(?=\s|$)',
                        r'\br=(\d+)\s+exact\s+(\d+/\d+)(?=\s|$)',
                        r'\bexact\s+(?:r=|C\()(\d+)\)?\s*[:=]?\s+(\d+/\d+)(?=\s|$)',
                        r'\bC\((\d+)\)\s+(?:exact|fraction)\s+(\d+/\d+)(?=\s|$)'):
            match = re.search(pattern, line)
            if match:
                combine(entries, int(match[1]), F(match[2]))
        match = re.search(r'\bexact\s+C\[0\.\.\d+\]\s+(.+)', line)
        if match:
            collect(entries, {'C': match[1].split()})
    return [entries.get(i) for i in range(max(entries)+1)]


def tests():
    # Synthetic sibling refresh with a rounded sample, a rational prefix,
    # an unrelated parameter set and a nonconsecutive later count.
    from types import SimpleNamespace
    class Example:
        def iterdir(self):
            return [self]
        suffix='.json'
        def is_file(self):
            return True
        def read_text(self,encoding):
            return json.dumps([
                {'parameters':dict(t=4,k=2,m_max=1),'C':['0','1/6','0.250']},
                {'parameters':dict(t=4,k=2,m_max=1),'known_fractions':['0','1/6','1/4']},
                {'parameters':dict(t=4,k=2,m_max=2),'C':['0','1/6','7/12']},
                {'name':'control','r':4,'numerator':5,'denominator':16}])
    toy=SimpleNamespace(name='control',alias='',parameters=dict(t=4,k=2,m_max=1))
    assert exact_rows(Example(),toy,{0:F(0),1:F(1,6)})==[F(0),F(1,6),F(1,4),None,F(5,16)]
    class Saved(Example):
        suffix='.out'
        def read_text(self,encoding):
            return ('CHECKED  exact (4,2,1)  C(2) 1/4  U(2) 7/12  disjoint 1/2\n'
                    'CHECKED  exact (4,2,2)  C(2) 19/36\n'
                    'CHECKED saved bucket r=2 exact 1957/57600\n'
                    'CHECKED bucket r=2 ignoring target acceptance 1/20\n'
                    'CHECKED bucket r=3 C lower 1/16 upper 1/8 exact H 1/5\n')
    saved=Saved()
    assert exact_rows(saved,toy,{0:F(0),1:F(1,6)})==[F(0),F(1,6),F(1,4)]
    bucket=SimpleNamespace(name='bucket',alias='',parameters=dict(K=2,B=1,t=4,k=2,m_max=5))
    assert exact_rows(saved,bucket,{0:F(0),1:F(1,144)})==[
        F(0),F(1,144),F(1957,57600),(F(1,16),F(1,8))]
    v = {0:F(0), 1:F(1,6), 2:(F(1,5),F(3,10))}
    collect(v, {'C':['0','1/6','0.251','0.4'], 'known_fractions':{'2':'1/4'}})
    collect(v, {'curve':'raw histories','C':['0','1/6','1/3']})
    collect(v, {'r':4,'successes':5,'denominator':16})
    assert v=={0:F(0),1:F(1,6),2:F(1,4),4:F(5,16)}
    try:
        collect(v, {'exact_fractions':{'2':'1/2'}})
    except AssertionError:
        pass
    else:
        raise AssertionError('disjoint exact inputs accepted')
