"""SHA256 accounting at the draft's 32-byte message / empty context, not a timing benchmark."""
from fractions import Fraction as F
from layout import A, C, D, H, K, LGW, M, N, constant


def blocks(length):
    return (length + 9 + 63) // 64  # SHA256 padding, including length


def sum_counts(count, radix):
    ways = [1]
    for _ in range(count):
        nxt = [0] * (len(ways) + radix - 1)
        for i, v in enumerate(ways):
            for digit in range(radix):
                nxt[i + digit] += v
        ways = nxt
    return ways


w = 2**LGW
chains = M + C
addr = 22
assert blocks(addr + N) == blocks(addr + 2*N) == 1  # seed midstate cached
t_w, t_k = blocks(addr + chains*N), blocks(addr + K*N)
leaf = chains*w + t_w  # PRF, w-1 chain steps, then compress tips
tree = (1 << H) * leaf + (1 << H) - 1
bound = 2 + N + 32  # contextualized, including the other root
msg_hash = blocks(3*N + bound) + blocks(2*N + 32 + 4)
# Reuse the SHA256 states after the two fixed, keyed HMAC pad blocks.
prf_r = blocks(64 + N + bound) + blocks(64 + 32) - 2
forest = K*(A + 1) + t_k
base = msg_hash + forest + D*(t_w + H)
# Checksum = total chain steps left in the message chains. Its digits
# set the traversed portion of the checksum chains.
dist = sum_counts(M, w)  # symmetric, so also the checksum distribution
v = [s + C*(w-1) - sum((s//(w**j)) % w for j in range(C)) for s in range(len(dist))]
limits = base + D*min(v), base + D*max(v)
assert limits == tuple(map(constant, ("STATELESS_VERIFY_COMPRESSIONS_MIN",
                                      "STATELESS_VERIFY_COMPRESSIONS_MAX")))
mean_v = sum(F(f * x, w**M) for x, f in zip(v, dist))
forest_complete = K*(3*(1 << A) - 1) + t_k  # PRF+F/leaf, one H/internal node
# The last recovered root is unused. Omitting its recovery gives the published
# signing average. Literal hypertree_sign pseudocode computes that root as well.
all_roots = prf_r + msg_hash + forest_complete + D*tree
sign = all_roots - (mean_v + t_w + H)
assert round(sign) == constant("STATELESS_SIGN_COMPRESSIONS_AVG")
sf_chains = constant("WOTS_C_CHAIN_COUNT")
sf_w = 2**constant("WOTS_C_CHAIN_BITS")
sf_target = constant("WOTS_C_CONSTANT_SUM")
sf_t = blocks(addr + sf_chains*N)
height = constant("FXMSS_HEIGHT")
sf_base = (blocks(3*N + 9 + bound) + blocks(2*N + 32 + 9) + 1 +
           sf_chains*(sf_w-1) - sf_target + sf_t)
assert (sf_base+1, sf_base+height) == tuple(map(constant, (
    "STATEFUL_VERIFY_COMPRESSIONS_MIN", "STATEFUL_VERIFY_COMPRESSIONS_MAX")))
assert tree + 32*(sf_chains*sf_w + sf_t) + 31 == constant("UXMSS_31_KEYGEN_COMPRESSIONS")

print(f"SLH verify={limits[0]}..{limits[1]}; stateful verify={sf_base+1}..{sf_base+height}")
print(f"SLH sign mean={float(sign):.3f} -> {round(sign)}; computing unused final root={all_roots}")
print(f"top tree={tree}; complete FORS={forest_complete}; HMAC(R)={prf_r}; H_msg={msg_hash}")
print("selected stock trials: fresh opt_rand, independent target bytes")
for b in (1, 2, 3):
    trials = 256**b
    print(f"{b} B: {trials} calls, ~{trials*round(sign)} compressions at published mean; "
          f"R-only prefilter adds ~{prf_r*(trials-1)} with cached HMAC pads")
p1 = 1/256
hit = 1-(1-p1)**256
print(f"1 B at cap 256: hit={hit:.6f}; mean calls={hit/p1:.4f}; least saved=0")
cs_prob = F(sum_counts(sf_chains, sf_w)[sf_target], sf_w**sf_chains)
cs_mean = 1/float(cs_prob)
print(f"stateful counter hit={float(cs_prob):.9f}; mean trials={cs_mean:.4f}; "
      f"Pr[counter <256]={1-(1-float(cs_prob))**256:.6f}")
idx = lambda depth: (min(depth, constant("FXMSS_INDEX_BITS"))+7)//8
sf_indexes = [idx(j) for j in range(1, height+1)] + [idx(height)]
print(f"UX depth {height}: shortening index to one byte saves "
      f"{sum(i-1 for i in sf_indexes)/len(sf_indexes):.3f} B mean; "
      f"range 0..{max(sf_indexes)-1}")
