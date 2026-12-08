"""Synthetic fixed-frame decoder; the balanced wiring is explicit, not the entry's.

The unused subtree has an opaque, enumerable root. Charge one compression for each
indexed join from that root to its half. The first candidate is the unmodified root;
the baseline build already paid for both first candidates. No internal pad opening
is ever used. The hashes here are deterministic synthetic test data, not the entry.
"""
import argparse
import hashlib
import struct
from fractions import Fraction


M = 167 << 120
T = 83531


def reduce_node(data):
    answer = hashlib.sha256(data).digest()
    return (int.from_bytes(answer[:15], 'little') +
            ((int.from_bytes(answer[16:24], 'little') % 167) << 120))


def tree(run, layer, bits, one_sided=False):
    live, size, block = (416, 512, 32) if layer == 3 else (992, 1024, 16)
    if one_sided:
        block *= 2
    half, nlive = size // 2, live // 2
    # In half-index order there are nlive live leaves, then only pad leaves.
    salt = struct.pack('<IB', run, layer)
    def join(heap_index, a, b):
        return reduce_node(b'J' + salt + struct.pack('<H', heap_index) +
                           a.to_bytes(16, 'little') + b.to_bytes(16, 'little'))
    # Change only the ports at which these subtrees are *consumed*. The heap
    # slots and hash frame names of all leaves and intermediate nodes stay put.
    # This changes the physical ancestry of the affected leaves.
    swaps = {}
    swap_blocks = ([(224,416,32), (208,448,16)] if layer == 3
                   else [(496,992,16)])
    if one_sided:
        swap_blocks = []
    for leftbase,rightbase,width in swap_blocks:
        i, j = (size+leftbase)//width, (size+rightbase)//width
        swaps[i], swaps[j] = j, i
    def port(i):
        return swaps.get(i, i)  # involution; also maps an input port to its source
    heap = [0] * (2 * size)
    for slot in range(size):
        part = (b'L' if slot < live else b'P') + struct.pack('<H', slot)
        heap[size + slot] = reduce_node(salt + part)
    for i in range(size - 1, 1, -1):
        heap[i] = join(i, heap[port(2*i)], heap[port(2*i+1)])
    mask = (1 << bits) - 1
    search_joins = 0
    def candidate(side, variant):
        nonlocal search_joins
        idx = port((size + (side + 1) * half - block) // block)
        assert idx * block - size >= live
        v = (heap[idx] + variant) % M
        path = [(idx, v)]
        while idx > 3:
            i = port(idx)
            sib = heap[port(i ^ 1)]
            if variant:
                v = join(i // 2, *((sib, v) if i & 1 else (v, sib)))
                search_joins += 1
            else:
                v = heap[i // 2]
            idx = i // 2
            path.append((idx, v))
        return v, path
    retained = {heap[2] & mask: []} if one_sided else {}
    left = 0
    for _ in range(0 if one_sided else (1 << (bits // 2))):
        for _ in range(32 if bits == 16 else 64):
            v, path = candidate(0, left)
            left += 1
            if v & mask not in retained:
                retained[v & mask] = path
                break
        else:
            raise RuntimeError('left search cutoff: tree build failed')
    # The original right root is free. Allow this plus 32,768 new candidates
    # for the two-sided 16-bit and one-sided 8-bit configurations.
    for right in range(1,32770):
        v, path = candidate(1, right - 1)
        if v & mask in retained:
            break
    else:
        raise RuntimeError('right search cutoff: tree build failed')
    for i, node in retained[v & mask] + path:
        heap[i] = node
    depth = (half // block).bit_length() - 1
    assert search_joins == (left + right - (1 if one_sided else 2)) * depth
    assert (heap[2] ^ heap[3]) & mask == 0
    root = join(1, heap[2], heap[3])
    for leaf in range(live):
        idx = size + leaf
        x = heap[idx]
        while idx > 3:
            i = port(idx)
            sib = heap[port(i ^ 1)]
            x = join(i // 2, *((sib, x) if i & 1 else (x, sib)))
            idx = i // 2
        assert idx-2 == leaf//(half if one_sided else nlive)
        y = heap[idx ^ 1]
        if layer == 3:
            q, r = divmod(y, T)
            sent = q >> bits
            low = ((x-r) * pow(T, -1, 1 << bits)) & mask
            restored = ((sent << bits) | low) * T + r
        else:
            sent = y >> bits
            restored = (sent << bits) | (x & mask)
        assert restored == y and restored < M
        pair = (restored, x) if idx & 1 else (x, restored)
        assert pair == tuple(heap[2:4]) and join(1, *pair) == root
    return left, right, depth, search_joins


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--runs', type=int, default=256)
    parser.add_argument('--bits', type=int, choices=(8, 16), default=16)
    parser.add_argument('--one-sided', action='store_true',
                        help='use the original physical ancestry; test the 8-bit neighbour')
    args = parser.parse_args()
    assert args.runs > 0
    if args.one_sided and args.bits != 8:
        parser.error('one-sided model tested at 8 bits only')
    for layer, live in ((0, 992), (1, 992), (3, 416)):
        rows = [tree(run, layer, args.bits, args.one_sided) for run in range(args.runs)]
        avg = Fraction(sum(l+r for l,r,c,extra in rows), len(rows))
        c = rows[0][2]
        extra = Fraction(sum(row[3] for row in rows), len(rows))
        left_live = (256 if layer == 3 else 512) if args.one_sided else live//2
        print(f'L{layer}: {live*args.runs} paths ({left_live*args.runs} left, '
              f'{(live-left_live)*args.runs} right); '
              f'{avg} candidates, {avg*c} gross joins, {extra} incremental')
