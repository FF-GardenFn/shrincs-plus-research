"""Our published FORS reuse figures recomputed with conduition's closed form (2026-12-08,
https://conduition.io/cryptography/sphincs-security-formula/):
sigma = sum_{j=0..k} C(k,j) (-1)^j (1 - (1-(1-2^-a)^j) / 2^H)^q, with q = 2^40 signatures.
Python standard library; 80-digit decimals. The message filter adds its g bits outside sigma, as in our studies."""
from decimal import Decimal as D, getcontext
from math import comb
getcontext().prec = 80

def sigma(H, a, k, q):
    one, leaves, p = D(1), D(2) ** H, D(1) / D(2) ** a
    return sum(comb(k, j) * (-1) ** j * (q * (one - (one - (one - p) ** j) / leaves).ln()).exp() for j in range(k + 1))

ROWS = [("draft, 5,777 B", 45, 13, 10, 0), ("mixed layers, 5,131 B, 11-bit filter", 42, 14, 9, 11),
        ("mixed layers review row, 9-bit filter", 42, 14, 9, 9)]
if __name__ == "__main__":
    for name, H, a, k, g in ROWS:
        s = sigma(H, a, k, D(2) ** 40)
        bits = -(s.ln() / D(2).ln())
        print(f"{name}: sigma {float(s):.15e}, {float(bits):.6f} bits, {float(bits) + g:.6f} with the filter, "
              f"margin over 128 {float(bits) + g - 128:+.6f}")
