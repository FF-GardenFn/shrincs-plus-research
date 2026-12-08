"""Execute the emitted word lists; check outputs, stopped oracle traces and boundary PCs.
The RV subset driver is test code, not part of the images or the Lean trust base.
"""
import argparse
import ctypes as C
import hashlib
from math import prod
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import build

U, B = C.c_uint64, C.c_ubyte
MEM = 2**24
CB = C.CFUNCTYPE(None, C.c_void_p, C.c_uint, C.c_void_p)
M, T = 167 << 120, 83531
MASK = 2**64 - 1
le = lambda n, k: n.to_bytes(k, "little")
num = lambda bs: int.from_bytes(bs, "little")


class State(C.Structure):
    _fields_ = [("x", U * 32)] + [(k, U) for k in "pc steps cycles blocks calls".split()]


class VM:
    def __init__(self, run, im):
        self.im, self.run_words = im, run
        self.code = (C.c_uint32 * len(im.words))(*im.words)
        self.mem = (B * MEM)()
        self.s = State()
        self.s.pc = 0x1000
        self.s.x[2] = MEM
        if im.name != "keygen":
            self.s.x[2] -= 1040
            self.put(self.s.x[2], bytes(build.accepted("rodataBytes")))

    def put(self, addr, data):
        self.mem[addr:addr+len(data)] = data

    def get(self, addr, size):
        return bytes(self.mem[addr:addr+size])

    def run(self, stop=MASK, h=None, expect=2):
        errors = []
        def cb(src, n, dst):
            try:
                out = h(C.string_at(src, n))
                if len(out) != 32:
                    raise ValueError("wrong answer length")
                C.memmove(dst, out, 32)
            except Exception as e:
                if not errors:
                    errors.append(e)
        ret = self.run_words(self.code, len(self.code), self.mem, C.byref(self.s), stop, 2**36,
                             CB(cb) if h else CB())
        if errors:
            raise errors[0]
        assert ret == expect, (self.im.name, hex(self.s.pc), ret, expect)


def wire(hdr, l, r):
    return le(hdr, 8) + bytes(8) + le(l, 16) + le(r, 16) + bytes(16)


def raw(nd):
    # Make the ignored byte and the reduction nontrivial.
    return (le(nd % 2**120, 15) + b'\xff' + le(167 + (nd >> 120), 8) + bytes(8))


def stopped(vm, hit, collision=False):
    L, D, A, Bn = (12 << 120) + 17, (4 << 120) + 0x45fe, 1 << 88, 3 << 87
    def P(t):
        return (91 << 120) + (33 << 64) + (1 if collision and t == 2 else t)
    def Y(t):
        return (67 << 120) + (61 << 64) + (17 if t >= hit else 18)
    im, s = vm.im, vm.s
    vals = {2: L, 3: Y(0), 6: Bn, 7: P(0), 14: A, 15: D}
    for i, val in vals.items():
        vm.put(0x50000 + 32*i, le(val, 24) + b'padding!')
    original = vm.get(0x50000, 32768)
    s.pc = im.labels["search"]
    n = min(hit, 32767)
    frames = iter(f for t in range(1, n+1)
                  for f in [(wire(0x60033200, A, D ^ t), raw(P(t))),
                            (wire(0x70013200, Bn, P(t)), raw(Y(t)))])
    def oracle(frame):
        wanted, answer = next(frames)
        assert frame == wanted, (frame.hex(), wanted.hex())
        return answer
    if hit < 32768:
        vm.run(im.labels["selected"], oracle)
        want = bytearray(original)
        for i, v in [(3, Y(hit)), (7, P(hit)), (15, D ^ hit)]:
            want[32*i:32*i+16] = le(v, 16)
        assert vm.get(0x50000, len(want)) == want
        assert s.cycles == (6 if hit == 0 else 8 + (hit-1)*353 + 350 + 6)
    else:
        vm.run(h=oracle, expect=1)
        assert vm.get(0x50000, len(original)) == original
        assert s.pc == (0x1024 if im.name == "keygen" else 0x12c4)
        assert s.cycles == 8 + n*353 + (3 if im.name == "keygen" else 4)
    assert s.blocks == s.calls == 2*n and next(frames, None) is None


def splice(vm, verifying):
    S = bytes((37*i+11) % 256 for i in range(2832))
    compact = S[:2565] + S[2566:]
    vm.put(79, b'!')
    vm.put(80, compact + b'?' if verifying else S)
    vm.put(2912, b'!')
    if verifying:
        vm.s.x[1] = 0x1004
        vm.s.pc = vm.im.labels["expand"]
        vm.run(vm.im.symbols["unpack_sig"])
        assert vm.get(80, 2832) == S[:2565] + b'\0' + S[2566:]
        assert vm.s.cycles == 1069 and vm.s.x[1] == 0x1004
    else:
        vm.s.pc = vm.im.labels["compact"]
        vm.run(vm.im.symbols["sg_ok"])
        assert vm.get(80, 2831) == compact and vm.s.cycles == 1068
    assert vm.get(79, 1) == vm.get(2912, 1) == b'!' and vm.s.calls == vm.s.blocks == 0


def last_join(vm, q0, r, x, side):
    s = vm.s
    s.pc = 0x2760
    for i, v in {8:3, 18:0, 20:x & MASK, 21:x >> 64, 22:0, 23:9, 25:side, 26:8}.items():
        s.x[i] = v
    vm.put(0x1090, le(q0, 16))
    vm.put(0x1108, le(r, 8))
    vm.put(0x1340, bytes([0xca])*24)
    y = T * (q0 + (99*(x-r)) % 256) + r
    if y >= M:
        vm.run(0x2870)
        assert s.blocks == 0 and vm.get(0x1340, 24) == bytes([0xca])*24
        assert s.cycles == 3+35
    else:
        vm.run(0x2788)
        assert vm.get(0x1340, 24) == le(y, 24) and s.cycles == 3+38
        answer = bytes(range(32))
        def oracle(frame):
            assert frame == wire(0x80003200, *((y,x) if side else (x,y)))
            return answer
        vm.run(0x2804, oracle)
        assert s.blocks == s.calls == 1 and vm.get(0x1040,32) == answer


def live_openings(vm, heap, pk):
    """Execute the signer's unchanged reads and independently hash every resulting opening."""
    vm.put(0x50000, heap)
    def node(i):
        return num(heap[i*32:i*32+24])
    def join(height, parent, left, right):
        return hashlib.sha256(wire((height<<28) | (parent<<16) | 0x3200,left,right)).digest()
    s = vm.s
    s.pc = 0x1008
    vm.run(0x1058)  # both accepted divmods
    for side in (0,1):
        q,r = divmod(node(2+side),T)
        assert num(vm.get(0x1380+side*8,8)) == r
        assert num(vm.get(0x1390+side*16,16)) == q
    for lf in range(416):
        side = lf // 256
        opposite = node(3-side)
        s.x[22],s.x[23] = node(2)%T,node(3)%T
        s.x[11],s.x[12] = opposite%T,lf
        s.pc = 0x1170
        vm.run(0x1184)  # correct message target
        s.x[21],s.x[24] = 0x1380,lf
        s.pc = 0x11f8
        vm.run(0x1224)  # correct quotient for this leaf
        assert num(vm.get(0x1090,16)) == opposite//T
        s.pc,s.x[23] = 0x2dac,lf^1
        vm.run(0x2de8)
        siblings = [s.x[10]+(s.x[11]<<64)+(s.x[12]<<128)]
        s.pc,s.x[22] = 0x2fe8,lf
        vm.run(0x3034)
        siblings += [num(vm.get(0x3480+32*j,24)) for j in range(7)]
        x = node(512+lf)
        for k,y in enumerate(siblings):
            assert y == node(((512+lf)>>k)^1)
            l,r = (y,x) if (lf>>k)&1 else (x,y)
            h = join(k,lf>>(k+1),l,r)
            x = num(h[:15])+((num(h[16:24])%167)<<120)
        assert x == node(2+side)
        q0,r = (opposite//T)&~255,opposite%T
        assert T*(q0+99*(x-r)%256)+r == opposite
        l,r = (opposite,x) if side else (x,opposite)
        assert join(8,0,l,r)[:16] == pk
    assert s.blocks == 0


def entry_checks(new, do_sha_sign):
    for prog, blocks in (("keygen",392639), ("sign",3415137), ("verify",2322)):
        vm = new(prog)
        vm.run(expect=0)
        assert vm.s.blocks == blocks
        out, size = (32,16) if prog == "keygen" else (80,2831)
        assert vm.get(out,size) == bytes(size)
    vm = new("verify")
    vm.put(32, b'!')
    vm.run(expect=1)
    assert vm.s.blocks == 2322
    small = int(re.search(r"SMALL_PROD_CERT : Nat := (\d+)",
                          (build.OLD.parent/"BudgetWitnesses.lean").read_text())[1])
    vm = new("verify")
    vm.put(80+2657, le(small,174))
    vm.run(expect=1)
    assert vm.s.calls == vm.s.blocks == 0
    # Encodable high digit with q0*T >= M; old early rejection would cost only one hash.
    q0 = ((M + 256*T - 1)//(256*T))*256
    wide = bytearray(2832)
    wide[2565:2578] = le(q0 % 2**104,13)
    wide[2658:] = le((q0 >> 104)*prod([835543,835543,816602,3342171]),174)
    vm = new("verify")
    vm.put(80, wide[:2565]+wide[2566:])
    vm.run(expect=1)
    assert vm.s.blocks == 2321
    sha = lambda b: hashlib.sha256(b).digest()
    vm = new("keygen")
    vm.run(h=sha, expect=0)
    pk = vm.get(32,16)
    assert pk.hex() == "5f23898342d62d291e24b12435a9d48e"
    assert (vm.s.blocks,vm.s.calls) == (392639+832,390079+832)
    live_openings(new("sign"),vm.get(0x50000,32768),pk)
    if do_sha_sign:
        signer = new("sign")
        signer.run(signer.im.labels["compact"], sha)
        wide = signer.get(80,2832)
        signer.run(h=sha, expect=0)
        sig = signer.get(80,2831)
        assert sig == wide[:2565]+wide[2566:]
        verifier = new("verify")
        verifier.put(32,pk)
        verifier.put(80,sig)
        verifier.run(h=sha, expect=0)
        assert verifier.s.blocks == 2322
        print("SHA-256 zero-key/zero-message signature SHA-256:", hashlib.sha256(sig).hexdigest())


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sha-sign", action="store_true", help="also sign and verify the zero message using SHA-256")
    args = ap.parse_args()
    if sys.byteorder != "little":
        raise SystemExit("this test interpreter needs a little-endian host")
    with tempfile.TemporaryDirectory() as tmp:
        so = Path(tmp)/"rv.so"
        subprocess.run(["cc","-std=c11","-O2","-Wall","-Wextra","-Werror","-shared","-fPIC",
                        str(build.HERE/"run_words.c"),"-o",str(so)],check=True)
        run = C.CDLL(str(so)).run_words
        run.argtypes = [C.POINTER(C.c_uint32), C.c_uint, C.POINTER(B), C.POINTER(State), U, U, CB]
        ims = {p:build.assemble(p) for p in build.PREFIX}
        assert build.MODULE.read_text() == build.lean(list(ims.values()))
        def new(p):
            return VM(run,ims[p])
        for p in ("keygen","sign"):
            for hit in (0,1,32767,32768):
                stopped(new(p),hit)
            # Distinct first frames return the same P: the identical second frame
            # at trials 1 and 2 must receive the same answer and be charged twice.
            stopped(new(p),3,collision=True)
        splice(new("sign"),False)
        splice(new("verify"),True)
        for side in (0,1):
            for y in (M-1,M,M+1):
                q,r = divmod(y,T)
                last_join(new("verify"), q & ~255, r, y % 256, side)
            last_join(new("verify"),0,1,0,side)  # x-r = -1
            last_join(new("verify"),(1<<64)-256,83530,0xabcd,side)
            last_join(new("verify"),(132<<104)-256,83530,0,side)
        entry_checks(new,args.sha_sign)
    print("word execution checks passed")


if __name__ == "__main__":
    main()
