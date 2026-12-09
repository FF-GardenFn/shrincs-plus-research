"""Candidate wire codec. expand() recovers the exact input to the draft verifier.

Reference only: the caller still has to do cryptographic verification.
The surrounding transaction supplies the byte length of its signature element.
"""
from baseline import N, L, INDEX, HEIGHT, PARAM, size, verify

FIXED = N + N * L
SL = PARAM["SHRINCS_SL_SIGNATURE_SIZE"]


def require(ok):
    if not ok:
        raise ValueError("invalid encoding")


def width(d):
    return (min(d, INDEX) + 7) // 8


def shortest(v):
    return v.to_bytes((v.bit_length()+7)//8, "big")


def pack(old):
    require(bool(old))
    if old[0] == HEIGHT:
        require(len(old) == SL)
        return old
    d = HEIGHT - old[0]
    require(len(old) == size(d))
    split = 1 + N + width(d)
    i = int.from_bytes(old[1+N:split], "big")
    require(i < 1 << min(d, INDEX))
    # Spelling as two strings avoids an 80-bit integer in consensus code.
    j = (shortest(i ^ 1) + old[split:split+2]).lstrip(b"\0")
    return old[1:1+N] + j + old[split+2:]


def expand(sig):
    if len(sig) == SL:
        require(sig[0] == HEIGHT)
        return sig
    require(FIXED + N <= len(sig) <= FIXED + N*HEIGHT + 2 + width(HEIGHT))
    d, m = divmod(len(sig)-FIXED, N)
    require(1 <= d <= HEIGHT and m <= 2 + width(d))
    j = sig[N:N+m]
    require(not j or j[0] != 0)
    i = int.from_bytes(j[:-2], "big") ^ 1
    require(i < 1 << min(d, INDEX))
    c_bytes = j[-2:].rjust(2, b"\0")
    return (bytes([HEIGHT - d]) + sig[:N] + i.to_bytes(width(d), "big")
            + c_bytes + sig[N+m:])


def draft(d, i, c):
    return (bytes([HEIGHT - d]) + bytes([255])*N + i.to_bytes(width(d), "big")
            + c.to_bytes(2, "big") + bytes([17, 128])*(N*(L+d)//2))


def invalid(sig):
    try:
        expand(sig)
    except ValueError:
        return
    raise AssertionError("invalid input accepted")


if __name__ == "__main__":
    seen = set()
    for d in range(1, HEIGHT + 1):
        bound = 1 << min(d, INDEX)
        indices = {0, 1, bound//2, bound-1, min(bound-1, 256), min(bound-1, 257)}
        for i in indices:
            for c in (0, 1, 255, 256, 65535):
                old = draft(d, i, c)
                new = pack(old)
                assert expand(new) == old and pack(expand(new)) == new
                assert len(new) < size(d)
                seen.add(len(new))
        # Leading-zero alias, residual field too long, invalid leaf position.
        new = pack(draft(d, 1, 0))
        invalid(new[:N] + b"\0" + new[N:])
        invalid(new[:N] + bytes([1]) * (width(d) + 3) + new[N:])
        jbad = shortest((bound << 16) | 255)
        invalid(new[:N] + jbad + new[N:])
    for length in (0, FIXED, FIXED+15, FIXED+N*HEIGHT+11, SL-1, SL+1):
        invalid(bytes(length))
    sl = bytes([HEIGHT]) + bytes(SL - 1)
    assert expand(pack(sl)) == sl
    invalid(bytes(SL))
    for d in (1, HEIGHT):
        max_any = len(pack(draft(d, (1 << min(d, INDEX))-1, 65535)))
        max_any = max(max_any, len(pack(draft(d, 0, 65535))))
        print(f"d={d}: i=1 sizes (c=0,1,256)="
              f"{[len(pack(draft(d, 1, c))) for c in (0,1,256)]}"
              f" i=0 size={len(pack(draft(d,0,0)))} max all indices={max_any}")
    from prices import p
    tail = (1-p)**256
    # Conditioning on success under the 16-bit cap changes the display by <2^-1440.
    print(f"i=1: P(c=0)={p:.6f} P(c>=256)={tail:.6f} mean integer bytes="
          f"{1-p+tail:.6f}; depth-1 mean saved={4-(1-p+tail):.6f}")
    print(f"all shapes: size range={min(seen)}..{max(seen)}; max C/B at d=1"
          f" ({verify(1)/min(seen):.6f}); round trips and rejection cases OK")
