from math import prod, log2
from decimal import Decimal as D, getcontext
from fractions import Fraction as Fr
getcontext().prec = 80
z = D(100000296145) / 10**11
ps = (12757, 22152, 45459)          # lower hit rates per 1e9, upper layers 1,2,3 (Completeness minAccept)
ds = (52, 58, 67)                   # row-change blocks (study)
need = (158, 148, 137)              # exponents needed per address (study allocation)
T0 = (8192, 16384, 8192, 2048)
Tb = (32768, 65536, 32768, 16384)
def size_bits(W, T, gate):
    n = 5**178 * 2**(136*126 + 38*125 + 129 + 23 - 16*gate) * W**3
    n *= prod((2**125 + t - 1)//t for t in T)
    return (n-1).bit_length()
def base_bits():
    n = 5**179 * 2**(136*126 + 38*125 + 7 + 129 + 23 + 24 + 20 + 21)
    return (n-1).bit_length()
def factor(W, p, d, delta=D(2)**-100):
    p = D(p)/10**9; r = (1-p)*z
    return p*z*(1-r**W)/((1-r)*(1-z**d*(r**W + delta*z**W)))
def old_factor(p, cap):
    p = D(p)/10**9; r=(1-p)*z
    return p*z*(1-r**cap)/(1-r)
print("verifier limit floor(4121*S/5024):", {S: 4121*S//5024 for S in range(2862, 2872)})
print("old top-field check: base bits", base_bits(), "bytes", (base_bits()+7)//8)
for W in (256, 512, 1024, 2048):
    k = log2(W)
    saved = 65 + log2(5) - 3*k
    caps = [ (2**24)//W, None, (2**21)//W ]
    # caps keeping the old trial totals 2^24, ~2^22.32 (5*2^20), 2^21
    caps = [2**24//W, 5*2**20//W, 2**21//W]
    m = D(2)**14 * D("1.4570") * D("1.4007") * D("1.1547") * prod(factor(W,p,d) for p,d in zip(ps,ds))
    exps = []
    for p, P in zip(ps, caps):
        miss_row = (1-Fr(p,10**9))**W + Fr(1, 2**100)
        exps.append(-P*log2(float(miss_row)))
    rows = [1/float(1-(1-Fr(p,10**9))**W) for p in ps]
    worst_digests = sum(P*W for P in caps); worst_rows = sum((P-1)*d for P,d in zip(caps,ds))
    sizes = {name: (size_bits(W,T,g)+7)//8 for name,(T,g) in
             {"grid":(T0,0),"grid+labels9":(Tb,0),"grid+gate16":(T0,1),"grid+labels9+gate16":(Tb,1)}.items()}
    print(f"W={W}: bits saved {saved:.3f}; caps {caps}; moment {m:.2f} (with 828 gate blocks {m*z**828:.2f});"
          f" vs 65536: {'fits' if m<65536 else 'OVER'}; vs rival-raised base: x{62349/62105.13:.5f} -> {m*D(62349)/D('62105.13'):.2f}")
    print(f"   miss exponents {['%.2f'%e for e in exps]} need {need}; mean rows {['%.1f'%r for r in rows]};"
          f" worst digests {worst_digests}, worst row blocks {worst_rows}; sizes {sizes}")
# security room
U = Fr(1, 5*2**256)
rHi = (8*2**128+45)*U; rLo = (2*2**128-45)*U
print("rHi+rLo == 2^-127:", rHi+rLo == Fr(1,2**127))
print("per-query bill: wide", 2*(4*2**128+16)-(8*2**128), " narrow", (8*2**128+32)+13-(8*2**128), "of 45")
K = 353791
print("pair-term room per query in base units (K*rHi >= (Q-K)*X*U, Q<2^127): X <=", (K*(8*2**128+45))//2**127, "; used now 15; P*13 for P=16384:", 16384*13)
print("first-order: one extra chain label per query =", 4*2**128+16, "units: no room (0 spare of", 8*2**128+45, ")")
for P,name in ((16384,'grid1'),(5120,'grid2'),(2048,'grid3')):
    mm = Fr(8*(2**128//5+1), 2**256)
    print(name, "P·merkleMass/rHi =", float(P*mm/rHi), "; winner-merge prob per address <= 46·P·m = 2^%.1f" % log2(float(46*P*mm)))
