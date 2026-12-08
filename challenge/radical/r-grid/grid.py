from fractions import Fraction as F
from math import log2, ceil, floor, comb
import decimal
decimal.getcontext().prec = 80
D = decimal.Decimal
def lg(fr):  # log2 of a positive Fraction, high precision
    return float((D(fr.numerator).ln() - D(fr.denominator).ln()) / D(2).ln())

print("== 1. wire size ==")
ctr = [1208151, 1208151, 1136753, 1136753]
rest = 150**13 * 69**165 * 64
small = ctr[0]*ctr[1]*ctr[2]*ctr[3]*rest
RAW = 22991 - 1189
print("carry1 SMALL bit length", small.bit_length(), "raw", RAW, "payload", small.bit_length()+RAW,
      "bytes", ceil((small.bit_length()+RAW)/8))
def lim(S): return (4121*S)//5024
for S in (2874, 2873, 2870, 2869, 2868): print("  verifier limit at", S, "=", lim(S), "(carry1 verifier 2352)")
for W in (64, 96, 128, 144, 256):
    sm = ctr[0]*W**3*rest
    b = sm.bit_length()
    row = []
    for agree in (0, 7):
        pay = b + RAW - agree
        row.append((agree, pay, ceil(pay/8), 8*ceil(pay/8)-pay))
    print("W=%3d SMALL bits %d saved %d ; " % (W, b, small.bit_length()-b) +
          " ; ".join("agree %d: payload %d -> %d bytes (pad %d)" % r for r in row))
# all four counters short (bottom too) for reference, and what radix product is needed for 22944
print("  need payload <= 22952 for 2869, <= 22944 for 2868")
for W in (64, 96, 128, 144, 256):
    for extra in (0, 7, 14, 21):
        pay = (ctr[0]*W**3*rest).bit_length() + RAW - extra
        if pay <= 22944:
            print("  W=%d reaches 2868 with %d omitted bits (payload %d)" % (W, extra, pay)); break
    else:
        print("  W=%d does not reach 2868 with up to 21 omitted bits" % W)

print("== 2. per-query constants of G ==")
c = F(2**58+69, 69*2**179)
mW = F(474, 2**136); mA = F(1, 138*2**120)+F(1, 2**184); mC = F(1, 138*2**121)+F(1, 2**185)
print("log2 c2899 %.6f  log2 mW %.6f  log2 mC %.6f log2 mA %.6f" % (lg(c), lg(mW), lg(mC), lg(mA)))
print("log2(c2899 - mW - mA^2) = %.4f ; room for J*mA^2 with J=65536: %s (log2 J*mA^2 = %.2f)" %
      (lg(c-mW-mA*mA), c - mW - 65536*mA*mA > 0, lg(65536*mA*mA)))
BGT = F(9430707744873284240394, 2**200)
V = F(1259407, 1000000)*F(235578246655532, 2**160)**2
mu = F(256692287040012, 2**160)
M2GT = 4*(V+mu*mu)
eps = F(1, 2**160)
perq = BGT + F(1, 2**200) + F(1, 2**80)*F(1, 2**96)*(1+2**31) + 2**80*M2GT + eps
print("O5 per-query sum * 2^127 = %.9f ; room = %.9f * 2^-127 = 2^%.4f" %
      (float(perq*2**127), float(1-perq*2**127), lg(F(1, 2**127)-perq)))
perq_cap = perq + 2*eps + F(1, 2**138) - eps
print("with cap slack (2 epsPR + 2^-138): %.9f ; room %.9f * 2^-127 = 2^%.4f" %
      (float(perq_cap*2**127), float(1-perq_cap*2**127), lg(F(1, 2**127)-perq_cap)))
room = F(1, 2**127) - perq_cap

print("== 3. grid statistics and the two lossy routes ==")
N01 = 3163201056764455851279095795159280
N23 = 3361878186677697584292042842708536
p = {1: F(474*N01, 2**136), 2: F(474*N23, 2**136), 3: F(474*N23, 2**136)}
dpad = {1: 9, 2: 9, 3: 10}
for l in (1, 2, 3):
    print("layer %d digest: p = 2^%.4f, 1/p = %.2f" % (l, lg(p[l]), float(1/p[l])))
for W in (64, 96, 128, 144, 256):
    pl = float(p[1]); q = 1-pl
    f = q**W                       # a batch fails
    Ej = f/(1-f)                   # discarded pads
    Ej2 = f*(1+f)/(1-f)**2         # E[j*^2]
    # lazy route: an adversary query at a signed address meets one of j* discarded 128-bit values
    hit = Ej*float(mC)
    # injectivity as a bad event: pairs among j*+1 pads, any of `h` path heights; charged to signer calls
    h = 9
    coll = h*(Ej2+Ej)/2*float(mC)
    calls = (Ej+1)*h + 1/pl
    print("W=%3d: E[discarded pads] %.1f ; lazy hit cost/query 2^%.2f = %.0f x room ; "
          "duplicate-pair union per signer call 2^%.2f = %.0f x room, %.2f x 2^-127" %
          (W, Ej, log2(hit), hit/float(room), log2(coll/calls), coll/calls/float(room), coll/calls*2**127))

print("== 4. signing moment ==")
B = 3744996
room_blocks = log2(65536/65315.48)*B/16
print("G room: log2(65536/65315.48)*B/16 = %.1f blocks" % room_blocks)
z = D(2)**(D(16)/D(B))
def mgf_plain(pp):
    pp = D(pp.numerator)/D(pp.denominator); return pp*z/(1-(1-pp)*z)
def mgf_study(pp, d, W):
    pp = D(pp.numerator)/D(pp.denominator); za = z**(D(1)+D(d)/D(W)); return pp*za/(1-(1-pp)*za)
def mgf_exact(pp, d, W):
    pp = D(pp.numerator)/D(pp.denominator); q = 1-pp
    S = pp*z*(1-(q*z)**W)/(1-q*z)
    return S/(1-(q*z)**W*z**d)
def blocks(ratio): return float(ratio.ln()/D(2).ln())*B/16
for W in (64, 96, 128, 144, 256):
    tot_s = tot_e = 0.0; mean = 0.0
    for l in (1, 2, 3):
        tot_s += blocks(mgf_study(p[l], dpad[l], W)/mgf_plain(p[l]))
        tot_e += blocks(mgf_exact(p[l], dpad[l], W)/mgf_plain(p[l]))
        pl = float(p[l]); f = (1-pl)**W; mean += dpad[l]*f/(1-f)
    print("W=%3d: extra mean blocks %.1f ; moment-equivalent extra blocks: study form %.1f, exact batch form %.1f ; "
          "room %.0f -> left %.0f (before the %d blocks returned by three pad leaves replacing WOTS leaves)" %
          (W, mean, tot_s, tot_e, room_blocks, room_blocks-tot_e, 1296+1296+941))

print("== 5. positions ==")
for leaves in ((511, 511, 1023, 418), (511, 511, 1014, 418), (512, 512, 1024, 418)):
    n = leaves[0]*leaves[1]*leaves[2]*leaves[3]
    print(leaves, n, ">= 110580000000:", n >= 110580000000)
print("== 6. exhaustion ==")
import math
for W, J in ((144, 58254), (128, 65536)):
    for l in (1, 3):
        print("W=%d J=%d layer %d: log2 P[no hit in J*W trials] = %.1f ; J*W = %d <= 2^23: %s" %
              (W, J, l, J*W*math.log1p(-float(p[l]))/math.log(2), J*W, J*W <= 2**23))
