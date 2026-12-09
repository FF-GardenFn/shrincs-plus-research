"""Analytic prices. All waiting times assume independent uniform fresh hash outputs."""
from math import ceil, expm1, log, log1p, log2
from baseline import L, W, N, INDEX, HEIGHT, SUM, MSG, LEAF, TIPS, blocks, size, verify
from ranks import C, coefficient

B = 8 * N
CAP = 1 << 16
p = C / 2**B


def geom(hit, cap=CAP):
    logmiss = log1p(-hit)
    stopped = -expm1(cap * logmiss) / hit
    return stopped, min(cap, ceil(log(0.01) / logmiss)), cap * logmiss / log(2)


def tight_index(d):
    return (-min(d, INDEX)) % 8


def pad_example():
    # Balanced depth 2, keep the original base label of the retired fourth leaf.
    # Trial zero reuses the ordinary two halves. One new join per nonzero trial.
    mean, tail, miss = geom(1/256, 32768)
    own_calls = (L * (W-1) - SUM) + 1 + 1  # finish own WOTS, T_sf, one join
    own_blocks = own_calls + TIPS - 1
    print(f"one pad, one-join spine: keygen delta mean={mean-1:.3f} p99={tail-1}"
          f" log2(miss)={miss:.3f}; cached signing search=0")
    print(f"uncached example: sign delta mean/p99 calls={own_calls+mean-1:.3f}/{own_calls+tail-1}"
          f" compressions={own_blocks+mean-1:.3f}/{own_blocks+tail-1}")


if __name__ == "__main__":
    print(f"log2 C={log2(C):.6f} sqrt-search exponent={log2(C)/2:.6f}"
          f" whole labels={2**B//C} payload={B-log2(C):.6f} bits")
    print(f"128-bit modulo: max fiber={(2**B+C-1)//C};"
          f" min-entropy={B-log2((2**B+C-1)//C):.6f}")
    print(f"wide byte label: max fixed-pair mass <=2^({log2(((1<<248)+C-1)//C)-256:.6f})")
    for name, hit in [("draft/range/dense6", p), ("raw+byte", p/256),
                      ("rank+wide byte", 1/256)]:
        mean, tail, miss = geom(hit)
        print(f"{name}: p={hit:.10f} uncapped={1/hit:.3f} capped mean={mean:.3f}"
              f" p99={tail} log2(miss)={miss:.3f}")
    print(f"dense6 range mass={64*p:.6f}; raw+byte P(exhaust)={2**geom(p/256)[2]:.6f}")
    for d in (1, HEIGHT):
        slack = tight_index(d)
        print(f"d={d}: spare index bits={slack}; dense6 whole bytes alone/tight="
              f"{6//8}/{(6+slack)//8}; hypothetical short nodes bytes alone/tight="
              f"{d//8}/{(d+slack)//8} verify={verify(d)+d};"
              f" dense6+short (tight)={(slack+6+d)//8}")
    # No rank needed for a nibble: each valid 31-digit prefix has exactly
    # one completion and, for a chosen label, one valid last digest nibble.
    assert sum(coefficient(L-1, SUM-j) for j in range(W)) == C
    for l in (32, 33, 34):
        s = l*(W-1)//2
        print(f"centred l={l}: sum={s} log2 count={log2(coefficient(l,s)):.6f}")
    print(f"34-chain counterless comparison: size delta={(34-L)*N-2} verify delta="
          f"{255-240-1+blocks(22+34*N)-TIPS}")
    for d in (1, HEIGHT):
        def compact(i, c, carry):
            j = ((i ^ 1) << 16) | c
            # Six spare bits in the first sibling's 16-byte slot hold low bits of J.
            return N*(1+L+d) + (((j >> carry).bit_length()+7)//8)
        preset = [compact(i, c, 6) for i in (0,1) for c in (0,65535)]
        full_max = max(max(preset), compact((1 << min(d, INDEX))-1, 65535, 6))
        print(f"compact+dense6 d={d}: U min/max={min(preset)}/{max(preset)};"
              f" any max={full_max}")
        wide = [compact(i, c, 0)-1 for i in (0,1) for c in (0,65535)]
        full_wide = max(max(wide), compact((1 << min(d, INDEX))-1, 65535, 0)-1)
        print(f"compact+wide byte d={d}: U min/max={min(wide)}/{max(wide)};"
              f" any max={full_wide}")
    mean_extra6 = (1-p)**64 + (1-p)**16384
    print(f"i=1: compact+dense6 mean header bytes={mean_extra6:.6f}, marginal saved="
          f"{1-p+(1-p)**256-mean_extra6:.6f}")
    wide_p = 1/256
    wide_width = 1-wide_p+(1-wide_p)**256
    print(f"i=1: compact+wide byte marginal saved={2-p+(1-p)**256-wide_width:.6f}")
    pad_example()
    print(f"doubled nonroot nodes, U255: keygen +{2*(HEIGHT+1)-2}; uncached sign"
          f" at depth 1/255 +{2*(HEIGHT+1)-2-1}/+{2*(HEIGHT+1)-2-HEIGHT}")
    # Optional counter-free comparison: same sum gate on first 16 bytes of
    # H_msg_sf, try consecutive R values starting at the usual secret PRF.
    mean, tail, _ = geom(p)
    print(f"grind R instead: extra calls mean/p99={mean-2:.3f}/{tail-2}; extra"
          f" blocks={(MSG-1)*mean-MSG:.3f}/{(MSG-1)*tail-MSG}; verify -1")
    # Paired PRF is a separate, hypothetical signer/keygen derivation change.
    print(f"paired starts: one leaf {LEAF}->{LEAF-L//2} blocks; U255 KG & uncached"
          f" sign each save {(HEIGHT+1)*L//2}, cached sign saves {L//2}")
