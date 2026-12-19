"""Two-sided check by a nested polynomial evaluated from the terminal states."""
from fractions import Fraction as F
from math import comb, isqrt, factorial
from collections import defaultdict

if not __debug__:
    raise SystemExit("Enable assertions.")

W = 448
S = 2**W
cut = 145

def ceil(x):
    return -(-x.numerator//x.denominator)

def floor(x):
    return x.numerator//x.denominator

def root(x, side):
    n = isqrt((x.numerator << (2*W))//x.denominator)
    return F(n + (side and F(n*n,S*S) != x), S)

def outward(x,side):
    return F((ceil if side else floor)(S*x),S)

def show(x, n=9, mode=ceil):
    a = mode(x*10**n)
    return str(a//10**n)+'.'+str(a%10**n).zfill(n)

def covered(N,d,k,t):
    assert d>=2 and N<=2*d
    # Finite inclusion-exclusion over missing trees, using alternating
    # polynomial sections in p, without powering numbers close to one.
    x = [F(),F()]
    for j in range(k+1):
        drop = (1-F(t-1,t)**j)/d
        c = (-1)**j*comb(k,j)
        term = F(c)
        z = F(c)
        for m in range(1,134):
            term *= (m-1-N)*drop/m
            z += term
        a,b = sorted((z,z-term))
        x[0] += a
        x[1] += b
    assert 0 < x[0] <= x[1] and x[1]-x[0] < x[0]/2**90
    return tuple(outward(y,i) for i,y in enumerate(x))

def moment(N,d,k,t):
    a = [1]+[0]*k
    for _ in range(k):
        a = [0]+[a[z-1]+z*a[z] for z in range(1,k+1)]
    return sum(F(comb(N,i)*factorial(i)*a[i],d**i*t**k) for i in range(k+1))

def pzero(N,d,side):
    a = sum((-1)**r*comb(N,r)*d**(134-r) for r in range(134+side))
    return F(a,d**134)

def horner(N,d,k,t,L,tau,Q):
    """Build reachable levels with exact tests separating the two branches.
    Evaluate the truncated polynomial by Horner substitution at the transpose."""
    rate = F(L,d)
    miss = 1-F(1,t)
    states = [(0,0)]
    order = {(0,0): 0}
    edges = []
    sums = defaultdict(int)
    stayerror = [root(2*tau*rate,u)+2*k+2 for u in [0,1]]
    G = [(1+Q*root(F(2,L),u))**2 for u in [0,1]]
    closeness = F(1)
    for i,f in states:
        links = []
        def edge(dst, interval):
            if dst not in order:
                order[dst] = len(states)
                states.append(dst)
            a,b = floor(interval[0]*S),ceil(interval[1]*S)
            links.append((order[dst],a,b))
            sums[dst] += b
        edge((i,f), [min(1,miss**i+e/rate) for e in stayerror])
        for new in range(i+1,k+1):
            j = new-i
            free = comb(new-f,j)
            rows = rate*free
            mean = rows*miss**i/t**j
            u0 = min((tau+(2**l-1)*mean)/F(693*l,1000) for l in range(1,9))
            ordinary = [(min(u0,mean+F(2*tau,3)+root(2*tau*mean,u))+k+2)/rows
                        for u in [0,1]]
            forced = [g/t**j for g in G]
            if ordinary[1] < forced[0]:
                dest, chosen, other = f, ordinary, forced
            else:
                assert forced[1] < ordinary[0]
                dest, chosen, other = f+j, forced, ordinary
            closeness = min(closeness, 1-chosen[1]/other[0])
            edge((new,dest),[comb(new,j)*c for c in chosen])
        edges.append(links)
    B = F(max(sums.values()),S)
    limit = min(N,cut)
    err = F(0)
    if limit<N:
        assert B <= 2 and F(N,d)<=2
        z = F(2*N,d)
        err = sum(i==k for i,f in states)*z**(cut+1)/factorial(cut+1)/(1-z/(cut+2))
    end = [S*int(i==k) for i,f in states]
    interval = []
    for side in [0,1]:
        v = end
        for r in range(limit,0,-1):
            div = S*(d-1)*r
            ad = side*(div-1)
            mul = N-r+1
            v = [base+(mul*sum(w[side+1]*v[w[0]] for w in column)+ad)//div
                 for base,column in zip(end,edges)]
        interval.append(pzero(N,d,side)*v[0]/S + side*err)
    return interval,B,len(states),closeness

def compare(s,x,v,calculations):
    """Reconstruct every split, including both kinds of uncapped comparisons."""
    N,d,k,t,L,tau = s.N,2**s.h,s.k,s.t,s.L,s.tail
    independent = covered(N,d,k,t)
    assert max(independent[0],x[0]) <= min(independent[1],x[1])
    assert moment(N,d,k,t)==v
    info = []
    for q,through,above,method in calculations:
        y,b,count,gap = horner(N,d,k,t,L,tau,q)
        extra = F((2*(N+q)+1)**2*(k+1)*3**k,2**(10*tau//7))
        value = [(y[u]+extra)/independent[1-u] for u in (0,1)]
        assert value[1]-value[0] < F(1,2**135)
        assert gap > F(16,100000)
        assert show(value[0]) == show(value[1]) == through
        if method:
            if method=="cap":
                upper = [1/((2*q+1)**2*z) for z in independent[::-1]]
            else:
                assert method=="replacement"
                upper = [(1+root(F(2*N*q,L*(2*q+1)**2)/independent[1-u],u))**2
                         for u in (0,1)]
            assert show(upper[0])==show(upper[1])==above
        info.append(f"{s.name}  Q={q}  states={count}  through={through}  decision gap >= {show(gap,8,floor)}")
    return info
