"""Few-time variants priced with the proposal's 16-byte nodes and SHA-256 frames."""
from collections import defaultdict
from functools import lru_cache
from math import comb, prod, log2
from pathlib import Path
import json
from model import Forest, moment, U, SEC, divup

# The 2,844-byte entry's ROUND SHAPES, not its hypertree, truncations or salt.
# (caps in root-to-leaf order, suffix sum, extra secret guard)
FIRST = ((6,9,10,9),12,False)
REG = ((7,8,8,4),11,False)
MID = ((5,6,7,6,7),12,True)
LAST = ((5,7,11,14),17,True)
ROUNDS = [FIRST]+[REG]*4+[MID]+[REG]*5+[LAST]
# challenge/radical/g3b-work/report.md in this repository, conservative source input.
U_ROUND = 1506744997644522711747396022709925


@lru_cache(None)
def coverage():
    path=Path(__file__).resolve().parent/'round_coverage.json'
    return json.loads(path.read_text())


def words(caps, rem):
    if not caps:
        return int(rem==0)
    return sum(words(caps[1:],rem-d) for d in range(min(rem,caps[0])+1))


@lru_cache(None)
def roundforest(h,sites=0):
    live=((1<<h)*7**sites)//(8**sites)
    if live<1<<37:
        return None
    v, build, sent, states = 5,31,5,32
    for i,(caps,s,guard) in enumerate(ROUNDS):
        d = len(caps)-int(guard)
        owners = 256 if i else 32
        states *= (1<<d)*words(caps,s)
        sent += len(caps)
        # A leaf embed, selected edge advances, suffixes, and binary joins.
        v += 1+d+s+sum(caps[:d])
        # Embeds, joins, all edge advances, and (if used) guard PRFs and chains.
        build += owners*((2<<d)-1+sum((2<<j)*c for j,c in enumerate(caps[:d]))
                         + ((1<<d)*(1+caps[-1]) if guard else 0))
    assert (sent,v,build)==(54,528,637183)
    # Same round selectors and reconstruction recurrence; reweight by the actual
    # live population and lifetime. See round_check.py for the upward rounding.
    bound=coverage()[str(live)]
    g = max(0,128+(bound-1).bit_length()-224)
    space = states*live
    return Forest(f'rounds/g{g}'+(f'/s{sites}' if sites else ''),sent,v,build,trial_count(space,g))


def trial_count(space,g):
    # Send R, derived by adding the trial number to a secret HMAC randomizer.
    # Accept a full multiple of the selector space in the first 2^(256-g) words.
    m = (1 << (256-g)) // space
    if not m:
        return float('inf')
    return (1<<256)/(m*space)


@lru_cache(None)
def shape_counts(a,k):
    """Number of unordered k-subsets with I occupied internal vertices.
    Starting at one root, y-x of x parents split; remaining parents choose a side.
    """
    cur = {(1,0):1}
    for j in range(a):
        nxt = defaultdict(int)
        for (x,i),n in cur.items():
            low = max(x,divup(k,1<<(a-j-1)))
            for y in range(low,min(2*x,k)+1):
                nxt[y,i+x] += n*(comb(x,y-x) << (2*x-y))
        cur = nxt
    total = 0
    out = []
    for (_,i),n in sorted(cur.items()):
        total += n
        out.append((i,total))
    assert total == comb(1<<a,k)
    return tuple(out)


def pors(h,a,k):
    """A priced PORS model from radical/e4-families.md, NOT a PORS+FP spec."""
    n = 1<<a
    choices = comb(n,k)
    num,shift = moment(h,k)
    # Condition only on r old openings. The union has at most kr leaves.
    # (min(kr,n) choose k)/(n choose k) <= (kr/n)^k. No shape-pass credit.
    g = max(0,SEC+(num*k**k-1).bit_length()-shift-a*k)
    if g>18 or (choices << h) > 1<<(256-g):
        return ()
    sel_trials = trial_count(choices<<h,g)
    rows = []
    for i,count in shape_counts(a,k):
        # Exact uniform subset before filtering. Gate independent of shape.
        trials = sel_trials*(choices/count)
        if trials * 4 <= 4*1707229:  # prune on message work alone
            rows.append(Forest(f'P{a}/{k}/{i}/{g}',i+1,i+k,3*n-1,trials))
    return rows


if __name__=='__main__':
    f = roundforest(40)
    print(f'CHECKED round forest: nodes={f.count}, V={f.verify}, build={f.build}; mean H_msg draws={f.trials:.6f}')
    print(f'CHECKED height 40: gate={f.name}, coverage bits={224-log2(coverage()[str(1<<40)]):.6f}')
    a,k,i = 17,13,151
    law = dict(shape_counts(a,k))
    print(f'CHECKED PORS control: fraction with at most {i} internal vertices = {law[i]/comb(1<<a,k):.9f}')
