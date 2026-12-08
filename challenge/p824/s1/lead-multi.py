"""Lead's own estimate: several chain cuts and searches in the lower trees, on the live tree's witnesses.
Reuses the first kill test's audit functions (read, not trusted: its live() reproduction is asserted first)."""
import importlib.util, sys, itertools
from fractions import Fraction as F
from math import ceil
p = sys.argv[1]
spec = importlib.util.spec_from_file_location('audit', p); A = importlib.util.module_from_spec(spec); spec.loader.exec_module(A)
A.live()
z = A.z
def wots_multi(cuts, lows):
    N, caps, ct, hi = A.oldN[:], A.R[:], A.carry[:], A.authHi[:]
    sr = [F(A.lit(A.BW, f'SR{i}_NUM'), A.lit(A.BW, f'SR{i}_DEN')) for i in range(4)]
    rr, tr = [[A.price(f'{k}{i}') for i in range(4)] for k in ('zRr','zTr')]
    V = A.V[:]
    for i, c in cuts.items():
        if not c: continue
        V[i] -= c
        N[i] = A.ranks(A.W[i], A.L[i], V[i])
        pp = F(A.K*N[i], 2**144)
        ct[i] = A.M//N[i]
        assert A.K*ct[i]*N[i] < 2**144-1
        caps[i] = ceil(F(2*A.bits[i]*6931471808,10**10)/(2*pp+pp*pp))
        hi[i] = A.ceildiv(A.M, ct[i]<<104)
        sr[i] = A.up(A.geo(pp,z),10**7)
        rr[i] = A.powprice(caps[i])
        if i == 3: tr[i] = A.powprice(A.lit(A.BW,'zTr3_N')+c)
    for i, m in lows.items():           # search in layer i's tree: 4 joins per trial, agreement modulo m
        ph = (1 - 32769*(F(1,A.M)+F(1,2**184))) * F((2**120)//m, 2**120)
        tr[i] = tr[i] * A.geo(ph, z**4)
    return N, caps, ct, hi, A.affine(sr, rr, tr)
def run(label, cuts, lows, mtop):
    N, caps, ct, hi, ab = wots_multi(cuts, lows)
    us = A.pots(A.affine_upper(ab))
    g = A.geo(A.search_hit(mtop), z*z) if mtop else 1
    sg = A.ZL3*us[0]*g
    vc = 2317 - sum(cuts.values())
    print(f'{label:34s} cuts {cuts} lows {lows} top {mtop}: verifier {vc}  U0 {us[0]}  signing {A.dec(sg,3,True)}  margin {A.dec(65536-sg,3)}')
    return sg
for S in (2824, 2823, 2822): print(S, 'allowance', 4121*S//5024)
run('live', {}, {}, 0)
run('2824: top only', {2:1}, {}, 161)
for cuts in ({2:1,0:1}, {2:2}, {0:1,1:1}, {2:1,3:1}):
    run('2823: top + layer 0', cuts, {0:256}, 161)
for cuts in ({0:1,1:1,2:1}, {2:3}, {2:2,0:1}, {0:2,1:1}):
    run('2822: top + layers 0, 1', cuts, {0:256,1:256}, 161)
run('2822 without the top (two lower)', {2:2,0:1}, {0:256,1:256}, 0)
