"""Payload and compression ledger; draft constants are read only as numeric data."""
import math
import re
from pathlib import Path
from stateless import A, CERT, D, H, K, N, SIZE, WOTS, blocks


def main():
    spec = (Path(__file__).resolve().parents[1] / 'spec/SHRINCS.md').read_text()
    def published(k):
        return int(re.search('CONST START ' + k + r' -->(\d+)<!--', spec)[1])

    # For checksum c, verification finishes c message steps, and 45 less
    # the sum of the three checksum digits additional steps. Every c is attainable.
    cost = [c + 45 - (c//256 + c//16 % 16 + c % 16) for c in range(481)]
    fixed = 4 + K*(A+1) + blocks(22 + K*N) + D*(H + blocks(22 + WOTS))
    limits = fixed + D*min(cost), fixed + D*max(cost)
    # Law of the checksum, i.e. sum of 32 independent uniform nibbles.
    law = [1]
    for _ in range(32):
        nxt = [0]*(len(law) + 15)
        for i, count in enumerate(law):
            for d in range(16):
                nxt[i+d] += count
        law = nxt
    mean_tail = sum(n*c for n,c in zip(law, cost)) / 16**32
    tree = (1 << H)*(35*16 + blocks(22+WOTS) + 1) - 1
    mean = (7 + K*(3*(1 << A)-1) + blocks(22+K*N) + D*tree
            - H - blocks(22+WOTS) - mean_tail)
    assert (SIZE, *limits, round(mean)) == tuple(map(published, [
        'SHRINCS_SL_SIGNATURE_SIZE', 'STATELESS_VERIFY_COMPRESSIONS_MIN',
        'STATELESS_VERIFY_COMPRESSIONS_MAX', 'STATELESS_SIGN_COMPRESSIONS_AVG']))
    m = 2 + 16 + 32
    pr, hm = blocks(16+m) + blocks(32), blocks(48+m) + blocks(68)
    assert (pr, hm) == (3, 4)
    print(f'CHECKED size={SIZE} verify={limits} fixed={fixed} chains={min(cost)}..{max(cost)} mean sign={mean:.6f}')
    for d in (1,2,3):
        b = H*d
        p = 2.0**-b
        q99 = math.ceil(math.log(.01)/math.log1p(-p))
        extra = (pr+hm)*((1 << b)-1)
        print(f'CHECKED b={b} suffix=[{SIZE-d*CERT},{SIZE}) bytes={d*CERT} mean={1<<b:,} p99={q99:,}'
              f' extra={extra:,} ({100*extra/mean:.6f}%) p99-extra={(q99-1)*7:,} ({100*(q99-1)*7/mean:.6f}%)')
        for g in (2,5,20):
            gross, frame = (g-1)*d*CERT, 3+4*g
            setup = blocks(68+36*g) + blocks(32)
            work = (g-1)*extra + setup
            print(f'  g={g} gross/net={gross:,}/{gross-frame:,} packed={SIZE*g-gross+frame:,}'
                  f' setup={setup} added={work:,} batch-%={100*work/(g*mean):.6f}')


if __name__ == '__main__':
    main()
