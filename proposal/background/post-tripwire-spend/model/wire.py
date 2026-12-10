"""Size-only BIP 141/341/360 serialization, with real CompactSize framing."""
from struct import pack


def compact(n):
    if not 0 <= n < 2**64:
        raise ValueError("invalid CompactSize")
    if n < 253:
        return bytes([n])
    return (b'\xfd' + pack('<H', n) if n <= 0xffff else
            b'\xfe' + pack('<I', n) if n <= 0xffffffff else
            b'\xff' + pack('<Q', n))


def field(buf):
    return compact(len(buf)) + buf


def stack(*items):
    return compact(len(items)) + b''.join(field(item) for item in items)


def control(d):
    if not 0 <= d <= 128:
        raise ValueError("P2MR depth must be 0..128")
    return b'\xc3' + bytes(32*d)  # illustrative future version, not an assigned SHRINCS leaf


def push(data):
    if not data:
        return b'\x00'
    n = len(data)
    if n <= 75:
        return bytes([n]) + data
    if n <= 255:
        return b'\x4c' + bytes([n]) + data
    return b'\x4d' + pack('<H', n) + data


SIGSCRIPT = push(bytes(48)) + b'\xac'
P2MR = b'\x52\x20' + bytes(32)
INPUT = bytes(32 + 4) + field(b'') + bytes(4)
OUTPUT = bytes(8) + field(P2MR)


def signed(s, depth=1, hashflag=True, script=SIGSCRIPT):
    return stack(bytes(s) + (b'\x01' if hashflag else b''), script, control(depth))


def weight(witnesses, outputs=1):
    n = len(witnesses)
    base = 4 + len(compact(n)) + n*len(INPUT) + len(compact(outputs)) + outputs*len(OUTPUT) + 4
    return 4*base + 2 + sum(map(len, witnesses))


def ceildiv(a, b):
    return -(-a // b)
