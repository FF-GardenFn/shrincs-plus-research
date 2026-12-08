"""BGS few-time forest; ri decreases, depth zero is an owner's root edge."""
if __package__:
    from . import wire
    from .codes import CAPS, bgs_digits
    from .trees import ordered
else:
    import wire
    from codes import CAPS, bgs_digits
    from trees import ordered


def guard(h, addr, ri, depth, idx, start, stop, node):  # Scheme.lean:78-87
    head = wire.header(0, 3, ri, idx, depth)
    special = ri == 11 and depth == 2
    for st in range(start, stop):
        node = wire.chain_node(h(wire.chain_frame(head, addr, st, node)), special and st == 0)
    return node


def guarded(h, addr, ri, depth, idx, cap, node, digit):  # Scheme.lean:117-127
    if digit is None:
        return guard(h, addr, ri, depth, idx, 0, cap, node), None
    pre = cap - digit
    mid = guard(h, addr, ri, depth, idx, 0, pre, node)
    return guard(h, addr, ri, depth, idx, pre, cap, mid), mid


def gl_leaf(h, addr, ri, lf, child):  # Wire.lean:212-214; Scheme.lean:150-158
    return wire.chain_node(h(wire.two_nodes(4, ri, addr, lf, 0, 0, child)))


def owner_join(h, addr, ri, d, p, left, right):  # Scheme.lean:170-177
    a = h(wire.two_nodes(5, ri, addr, p, d, left, right))
    return wire.merkle(a) if ri == d == 0 else wire.chain_node(a)


def bgs_merkle(h, pos, k, idx, left, right):  # Scheme.lean:234-240; Wire.lean:219-220
    return wire.merkle(h(wire.two_nodes(6, 0, wire.bgs_addr(pos, 0), idx, k, left, right)))


def build_owner(h, seed, pos, ri, ow, next_roots, active, ds):  # Scheme.lean:130-206
    addr, caps = wire.bgs_addr(pos, ow), CAPS[ri]
    saved_guard = None
    if ri == 11:
        cur = []
        for p in range(2):
            a = h(wire.prf(True, 11, addr, p, 0, seed))
            for lf, node in ((2*p, a & wire.U128), (2*p+1, a >> 128)):
                end, mid = guarded(h, addr, ri, 2, lf, caps[2], node, ds[2] if lf == active else None)
                cur.append(end)
                if mid is not None:
                    saved_guard = mid
    else:
        cur = [gl_leaf(h, addr, ri, lf, next_roots[(ow % 16)*16+lf]) for lf in range(16)]
    depth = 2 if ri == 11 else 4
    edges = [0]*depth
    for k in range(depth):
        d = depth-1-k
        sib = ((active >> k) ^ 1) if active is not None else None
        for idx, node in enumerate(cur):
            cur[idx], mid = guarded(h, addr, ri, d, idx, caps[d], node, ds[d] if idx == sib else None)
            if mid is not None:
                edges[d] = mid
        cur = [owner_join(h, addr, ri, d, i//2, cur[i], cur[i+1]) for i in range(0, len(cur), 2)]
    return cur[0], saved_guard, edges


def sign_fts(h, seed, gd):  # Scheme.lean:209-231,244-263
    roots, all_edges, step1 = [], [], None
    for ri in reversed(range(12)):
        ds = bgs_digits(ri, gd.ranks[ri])
        current = []
        for ow in range(16 if ri == 0 else 256):
            active = gd.leaves[ri] if ow == gd.owners[ri] else None
            root, mid, edges = build_owner(h, seed, gd.pos, ri, ow, roots, active, ds)
            current.append(root)
            if active is not None:
                all_edges = edges + all_edges
                if ri == 11:
                    step1 = mid
        roots = current
    path, idx = [], gd.owners[0]
    for k in range(3):
        path.append(roots[idx ^ 1])
        roots = [bgs_merkle(h, gd.pos, k, i//2, roots[i], roots[i+1]) for i in range(0, len(roots), 2)]
        idx >>= 1
    return tuple(roots), step1, all_edges, path + [roots[idx ^ 1]]


def verify_fts(h, gd, p):  # Scheme.lean:278-296,299-321,324-340
    cur = 0
    for ri in reversed(range(12)):
        ds, caps = bgs_digits(ri, gd.ranks[ri]), CAPS[ri]
        idx, addr = gd.leaves[ri], wire.bgs_addr(gd.pos, gd.owners[ri])
        if ri == 11:
            cur = guard(h, addr, ri, 2, idx, caps[2]-ds[2], caps[2], p.step1[0])
        else:
            cur = gl_leaf(h, addr, ri, idx, cur)
        for d in reversed(range(2 if ri == 11 else 4)):
            cur = guard(h, addr, ri, d, idx, 0, caps[d], cur)
            mid = p.chains[4*ri+d]
            sib = guard(h, addr, ri, d, idx ^ 1, caps[d]-ds[d], caps[d], mid)
            cur = owner_join(h, addr, ri, d, idx >> 1, *ordered(idx, cur, sib))
            idx >>= 1
    idx = gd.owners[0]
    for k in range(3):
        cur = bgs_merkle(h, gd.pos, k, idx >> 1, *ordered(idx, cur, p.merkle[k]))
        idx >>= 1
    return ordered(idx, cur, p.merkle[3])
