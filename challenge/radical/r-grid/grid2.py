from math import log2
import decimal
decimal.getcontext().prec = 80
D = decimal.Decimal
rest = 150**13 * 69**165 * 64
c0 = 1208151
RAW = 22991 - 1189
def bits(prod3): return (c0*prod3*rest).bit_length()
# largest uniform W for each SMALL bit length
for target_small in (1150, 1149, 1148, 1147):
    W = 1
    while bits((W+1)**3) <= target_small: W += 1
    print("largest uniform W with SMALL <= %d bits: %d  (payload %d ; with 7 agreed %d)" %
          (target_small, W, target_small+RAW, target_small+RAW-7))
# largest product W1*W2*W3 for 1149 bits
lo, hi = 1, 10**9
while lo < hi:
    m = (lo+hi+1)//2
    if bits(m) <= 1149: lo = m
    else: hi = m-1
print("largest product W1*W2*W3 with SMALL <= 1149 bits:", lo, "cube root %.2f" % (lo**(1/3)))
B = 3744996
z = D(2)**(D(16)/D(B))
N01 = 3163201056764455851279095795159280
N23 = 3361878186677697584292042842708536
p = {1: D(474*N01)/D(2**136), 2: D(474*N23)/D(2**136), 3: D(474*N23)/D(2**136)}
dpad = {1: 9, 2: 9, 3: 10}
def plain(pp): return pp*z/(1-(1-pp)*z)
def exact(pp, d, W):
    q = 1-pp; S = pp*z*(1-(q*z)**W)/(1-q*z); return S/(1-(q*z)**W*z**d)
def blocks(r): return float(r.ln()/D(2).ln())*B/16
room = log2(65536/65315.48)*B/16
print("resources: room %.0f + 3 pad leaves 3533 + 9 more layer-2 leaves %d = %.0f" % (room, 9*941, room+3533+9*941))
for Ws in ((144,144,144),(128,128,128),(126,126,126),(114,114,114),(96,96,96),(160,128,128),(256,144,144)):
    cost = sum(blocks(exact(p[l], dpad[l], Ws[l-1])/plain(p[l])) for l in (1,2,3))
    b = bits(Ws[0]*Ws[1]*Ws[2])
    print("W=%s: SMALL %d payload %d (7 agreed: %d) ; grid cost %.0f ; left with (511,511,1023,418): %.0f ; with (511,511,1014,418): %.0f" %
          (Ws, b, b+RAW, b+RAW-7, cost, room+3533-cost, room+3533+9*941-cost))
print("-- extra rows --")
for Ws in ((158,158,158),(125,125,125),(170,150,150)):
    cost = sum(blocks(exact(p[l], dpad[l], Ws[l-1])/plain(p[l])) for l in (1,2,3))
    b = bits(Ws[0]*Ws[1]*Ws[2])
    print("W=%s: SMALL %d payload %d (7 agreed: %d, 8 agreed: %d) ; grid cost %.0f ; left (511,511,1014,418): %.0f" %
          (Ws, b, b+RAW, b+RAW-7, b+RAW-8, cost, room+3533+9*941-cost))
print(511*511*1013*418, 511*511*1013*418 >= 110580000000)
