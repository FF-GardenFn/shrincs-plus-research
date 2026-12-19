"""Exact tests on small uniform games. No simulation of a signature scheme."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

if not __debug__:
    raise SystemExit("Enable assertions.")

def sqrt_edge(x, side):
    scale = 1 << 180
    v = isqrt(x.numerator*scale**2//x.denominator)
    if v*v*x.denominator != x.numerator*scale**2:
        v += side
    return F(v,scale)

def test_limit(mu,tau,side):
    return min([mu+sqrt_edge(2*tau*mu,side)+F(2*tau,3)] +
               [(tau+(2**a-1)*mu)*F(1000,693*a) for a in range(1,9)])

def bounds(L,t,k,N,q,tau,side):
    # One address. Expand all possible progress sequences without a matrix.
    X = (1-F(t-1,t)**N)**k
    A = (2*q+1)**2*(1+2*q*sqrt_edge(F(1,L),side))**(2*k)*F(N,t)**k
    B = ((2*q+1)*sqrt_edge(X,side)+sqrt_edge(F(2*N*q,L),side))**2
    G = (1+q*sqrt_edge(F(2,L),side))**2
    def cost(i,j,v):
        choices = comb(v,j)
        mu = L*choices*F(1,t**j)*F(t-1,t)**(i-j)
        return comb(i,j)*(test_limit(mu,tau,side)+k+2)/(L*choices)
    if k == N == 1:
        D = min(G/t, cost(1,1,1))
    else:
        assert (k,N,t,L,q)==(2,2,2,2,3)
        # All zero factors are one. One double step in either place,
        # or two singleton steps. The later singleton is prescribed.
        assert G/t < cost(1,1,1)
        D = 2*min(G/t**2,cost(2,2,2))+G/t*min(2*G/t,cost(2,1,1))
    delta = F((k+1)*3**k,2**(10*tau//7))
    return ((2*q+1)**2*(D+(2*(q+N)+1)**2*delta),A,B)

def reflect(flags):
    # Integer real amplitudes after a phase query to the predicate
    # and reflection about the uniform state. Denominator m sqrt(m).
    signs = [1-2*int(f) for f in flags]
    m = len(signs)
    a = [2*sum(signs)-m*s for s in signs]
    assert sum(v*v for v in a) == m**3
    return [v*v for v in a]

def match_rows(t,L,threshold):
    # A fixed public lookup supplies the output. Four other messages.
    # Each row test reads L digests and uncomputes them in reverse order.
    m = 4
    row_weights = [comb(L,c)*(t-1)**(L-c) for c in range(L+1)]
    win = found = marked_win = 0
    total = 0
    for counts in product(range(L+1), repeat=m):
        multiplicity = 1
        for c in counts:
            multiplicity *= row_weights[c]
        total += multiplicity
        flags = [c>=threshold for c in counts]
        for weight,c,marked in zip(reflect(flags),counts,flags):
            w = weight*multiplicity
            win += w*c
            found += w*marked
            marked_win += w*c*marked
    assert total == t**(m*L)
    denom = total*m**3
    return F(win,denom*L),F(found,denom),F(marked_win,denom*L)

def literal_binary():
    # Keep the output bit and all eight row bits, including both key choices.
    win = found = marked = 0
    for target,*a in product(range(2),repeat=9):
        marks = [a[i]==a[i+1]==target for i in range(0,8,2)]
        for j,w in enumerate(reflect(marks)):
            found += w*marks[j]
            for u in range(2):
                win += w*(a[2*j+u]==target)
                marked += w*marks[j]*(a[2*j+u]==target)
    return F(win,2**9*64*2),F(found,2**9*64),F(marked,2**9*64*2)

def sign_first(t,m):
    # The fresh candidates are at distinct messages. Count *all* hit masks.
    score = 0
    for flags in product((0,1),repeat=m):
        weights = reflect(flags)
        score += (t-1)**(m-sum(flags))*sum(a*b for a,b in zip(weights,flags))
    return F(score,t**m*m**3)

H4 = ((1,1,1,1),(1,-1,1,-1),(1,1,-1,-1),(1,-1,-1,1))
def layer(state,row,mask):
    phase = [x*H4[mask][z] for x,z in zip(state,row)]
    return tuple(sum(a*b for a,b in zip(line,phase)) for line in H4)

def adaptive():
    # Two messages (high bit) and two keys (low bit). The first message
    # is zero. A choice after its reply cannot depend on the unknown table.
    cells = range(4)
    fixed, flexible = [], []
    for first,second in product(cells,repeat=2):
        pay = defaultdict(lambda:[0]*4)
        for table in product(cells,repeat=4):
            mid = layer(layer((1,)*4,table,first),table,second)
            for third in cells:
                final = layer(mid,table,third)
                assert sum(x*x for x in final) == 256
                for i,j in product(range(2),cells):
                    a,b = table[i],table[j]
                    ok = [z for z in cells if z not in (i,j) and
                          ((table[z]^a)&(table[z]^b))==0]
                    for z,w in enumerate(final):
                        if w:
                            row = pay[i,a,third,z,j//2,j%2,b]
                            for u in ok:
                                row[u] += w*w
        # First sum over hidden tables. A signed guess earns zero and a
        # fresh guess always exists, so ties at zero are harmless.
        simultaneous = defaultdict(Counter)
        by_measurement = defaultdict(Counter)
        for (i,a,third,z,message,key,b),scores in pay.items():
            best_guess = max(scores)
            simultaneous[i,a][third,message] += best_guess
            by_measurement[i,a,third,z][message] += best_guess
        # Earlier measurement permits the message to depend on z. Only
        # the choice of mask still precedes this measurement.
        sequential = defaultdict(Counter)
        for (i,a,third,z),messages in by_measurement.items():
            sequential[i,a][third] += max(messages.values())
        fixed.append(sum(max(menu.values()) for menu in simultaneous.values()))
        flexible.append(sum(max(menu.values()) for menu in sequential.values()))
    denom = 4**4 * 2**2 * 256  # tables, signing keys, squared normalization
    assert max(flexible) > max(fixed)
    return F(max(fixed),denom), F(max(flexible),denom)


def text_number(value,digits=6,upper=False):
    f = 10**digits
    u = -((-value*f)//1) if upper else round(value*f)
    return str(u//f)+'.'+str(u%f).zfill(digits)

def experiments():
    games = []
    def add(name,L,t,k,N,q,tau,p):
        args = (L,t,k,N,q,tau)
        lo,hi = (bounds(*args,u) for u in (0,1))
        assert 0<p<=1 and all(p<=a<=b for a,b in zip(lo,hi))
        assert all(text_number(a,upper=True)==text_number(b,upper=True) for a,b in zip(lo,hi))
        assert all(text_number(p/a)==text_number(p/b) for a,b in zip(lo,hi))
        games.append((name,args,p,lo,hi))
    add('Guess',2,4,1,1,0,12,F(1,4))
    for t in (4,2048):
        add('Agreement',1,t,1,1,3,20,match_rows(t,1,1)[0])
    simple = match_rows(2,2,2)
    assert simple==literal_binary()
    add('Binary rows',2,2,1,1,5,12,simple[0])
    rare = []
    for t,L,tau in [(16,4,4),(2**18,8,25)]:
        mu = F(L,t)
        a,b = [test_limit(mu,tau,u) for u in (0,1)]
        cutoff = a//1+2
        assert cutoff==b//1+2 and 1 < cutoff <= L
        p,found,marked = match_rows(t,L,cutoff)
        one = F(sum(comb(L,c)*(t-1)**(L-c) for c in range(cutoff,L+1)),t**L)
        q = 1+2*L
        charge = (2*(q+1)+1)**2*F(6,2**(10*tau//7))
        # The output message is separate. Its digest is independent of all rows.
        assert one < found <= charge and 0<marked<=min(found,p)
        rare.append((cutoff,one,found,marked))
        add('Rare rows',L,t,1,1,q,tau,p)
    fixed, flexible = adaptive()
    add('Adaptive',2,2,2,2,3,20,fixed)
    add('Measure early',2,2,2,2,3,20,flexible)
    p = sign_first(256,16)
    for L in (2,65536):
        add('Sign first',L,256,1,1,2,24,p)
    return games, rare

def compare(p):
    """Compare with the general implementation and produce the print table."""
    cases,rare = experiments()
    rows,records = [],[]
    for name,args,win,lo,hi in cases:
        L,t,k,N,q,tau = args
        tiny = p.Shape(name,N.bit_length()-1,0,k,t.bit_length()-1,
                       L.bit_length()-1,(),tau,q)
        assert (tiny.N,tiny.t,tiny.L)==(N,t,L)
        x = (1-F(t-1,t)**N)**k
        assert p.coverage(tiny)==p.by_visits(tiny)==(x,x)
        assert p.moment(tiny) == F(N,t)**k
        d = p.iterate(tiny,p.build(tiny,q))[0]
        estimate = (2*q+1)**2*(d + (2*(q+N)+1)**2*p.bad_row(tiny))
        assert lo[0] <= estimate <= hi[0]+F(1,2**155)
        rows.append([name,*args,text_number(win),
                     *(text_number(b,upper=True) for b in hi)])
        ratios = " ".join(text_number(win/b) for b in hi)
        records.append(f"{name} L={L} t={t}  P={win}  ratios {ratios}")
    figures = {}
    for tag,group in (("all",cases),("pos",[c for c in cases if c[1][4]])):
        for index,key in enumerate(("new","a","b")):
            lower = max(c[2]/c[4][index] for c in group)
            upper = max(c[2]/c[3][index] for c in group)
            assert text_number(lower)==text_number(upper)
            figures[tag+"_"+key] = text_number(lower)
    for index,(cutoff,one,found,marked) in enumerate(rare):
        records.append(f"Relaxed violation at {cutoff}  one row {one}  found {found}  win and found {marked}")
        figures["threshold"+str(index)] = str(cutoff)
    figures.update(binary=str(cases[3][2]), adaptive=str(cases[6][2]), early=str(cases[7][2]),
                   control=str(cases[-1][2]), base_rate=str(rare[0][1]),
                   found_rate=str(rare[0][2]))
    return rows,records,figures
