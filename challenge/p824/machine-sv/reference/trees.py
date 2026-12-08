"""Live leaf, join and postorder definitions, adapted from the pilot reference."""

if __package__:
    from . import wire
    from .codes import H, LIVE, L, W
else:
    import wire
    from codes import H, LIVE, L, W

TRIALS = 32768  # docs/p824-common.md, items 1 and 2 (includes the ordinary tree at t = 0)


def ht_chain(h, layer, tree, lf, ch, start, stop, node):  # Scheme.lean:345-353
    head = wire.header(0, 0, layer, lf, ch)
    for st in range(start, stop):
        node = wire.chain_node(h(wire.chain_frame(head, tree, st, node)), st == 0)
    return node


def ht_leaf(h, seed, layer, tree, lf, digits=None, skip=False):  # Scheme.lean:383-424,428-454,457-461
    """Return (reduced leaf, saved chain mids); skip=True runs only target prefixes at L3."""
    if lf >= LIVE[layer]:
        a = h(wire.prf(False, layer, tree, lf, 0, seed))
        return wire.merkle(h(wire.wots_leaf(layer, tree, lf, [a & wire.U128, a >> 128]))), []
    ends, mids = [], []
    cap = W[layer]-1
    for p in range((L[layer]+1)//2):
        a = h(wire.prf(False, layer, tree, lf, p, seed))
        for ch, node in ((2*p, a & wire.U128), (2*p+1, a >> 128)):
            if ch >= L[layer]:
                continue
            pre = cap if digits is None else cap-digits[ch]
            mid = ht_chain(h, layer, tree, lf, ch, 0, pre, node)
            if digits is not None:
                mids.append(mid)
            if not skip:
                ends.append(ht_chain(h, layer, tree, lf, ch, pre, cap, mid) if pre < cap else mid)
    return (None if skip else wire.merkle(h(wire.wots_leaf(layer, tree, lf, ends)))), mids


def join(h, layer, tree, height, parent, left, right):  # Scheme.lean:491-496,543-547
    return wire.merkle(h(wire.two_nodes(2, layer, tree, parent, height, left, right)))


def public_root(h, halves):  # Scheme.lean:511-519; Params.lean:107-108
    raw = h(wire.two_nodes(2, 3, 0, 0, 8, *halves))
    return (raw & wire.U128).to_bytes(16, "little")


def ordered(index, cur, sib):  # Scheme.lean:738-741,767-771
    return (sib, cur) if index & 1 else (cur, sib)


def climb(h, layer, tree, lf, cur, path):  # Scheme.lean:734-742
    for k, sib in enumerate(path):
        cur = join(h, layer, tree, k, lf >> 1, *ordered(lf, cur, sib))
        lf >>= 1
    return cur


def postorder(h, seed, layer, tree, target=None, digits=None, sibling=None, emit=None):
    """Scheme.lean:526-554,589-592. Two half subtrees; no hash of the final pair."""
    path, mids = [], []

    def visit(k, base):  # Scheme.lean:529-554 (left subtree, right subtree, join)
        if k == 0:
            if target is not None and base == target ^ 1 and sibling is not None:
                node = sibling
            else:
                node, saved = ht_leaf(h, seed, layer, tree, base, digits if base == target else None)
                if base == target:
                    mids.extend(saved)
        else:
            half = 1 << (k-1)
            left, right = visit(k-1, base), visit(k-1, base+half)
            node = join(h, layer, tree, k-1, base >> k, left, right)
            if target is not None and base <= target < base+2*half:
                path.append(right if target < base+half else left)
        if emit is not None:
            emit(k, base >> k, node)
        return node

    k = H[layer]-1
    halves = (visit(k, 0), visit(k, 1 << k))
    if target is not None:
        path.append(halves[(target >> k) ^ 1])
    return halves, path, mids


class SearchExhausted(Exception):
    """Neither top nor lower exhaustion returns an ordinary root."""


def select(h, ly, addr, halves, nodes, k, height, modulus):
    """The ordinary right half is candidate zero. Return (t, {changed coordinates})."""
    left, right = halves
    if left % modulus == right % modulus:
        return 0, {}
    idx = (1 << (height-k))-1
    for t in range(1, TRIALS):
        j = idx
        v = nodes[k,j] ^ t
        patch = {(k,j):v}
        for level in range(k, height-1):
            v = join(h, ly, addr, level, j//2, nodes[level,j-1], v)
            j //= 2
            patch[level+1,j] = v
        if v % modulus == left % modulus:
            return t, patch
    raise SearchExhausted


def top_heap(h, seed):
    levels = [[ht_leaf(h, seed, 3, 0, i)[0] for i in range(512)]]
    for k in range(8):
        prev = levels[-1]
        levels.append([join(h,3,0,k,i//2,prev[i],prev[i+1]) for i in range(0,len(prev),2)])
    nodes = {(k,i):v for k,lev in enumerate(levels) for i,v in enumerate(lev)}
    t, patch = select(h,3,0,levels[8],nodes,6,9,161)
    for (k,i),v in patch.items():
        levels[k][i] = v
    return levels,t


def lower(h, seed, ly, tree, lf, digits, sib, searched):
    nodes = {}
    def emit(k,i,v):
        if k >= 5:
            nodes[k,i] = v
    halves, path, mids = postorder(h, seed, ly, tree, lf, digits, sib, emit)
    if not searched:
        return halves, path, mids, None
    t, patch = select(h,ly,tree,halves,nodes,5,10,256)
    return ((halves[0],patch.get((9,1),halves[1])),
            [patch.get((k,(lf>>k)^1),v) for k,v in enumerate(path)], mids,t)
