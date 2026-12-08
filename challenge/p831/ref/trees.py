"""Ordinary heap, accepted postorder traversal, and the pilot's frozen top opening."""
from dataclasses import dataclass

if __package__:
    from . import wire
    from .codes import H, LIVE, L, W
else:
    import wire
    from codes import H, LIVE, L, W

TRIALS = 32768  # docs/SPEC.md:21 (includes the ordinary tree at t = 0)
SPINE = ((6, 6), (6, 7), (7, 2), (7, 3), (8, 0), (8, 1))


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
    """SPEC.md:21-23: no winning t. There is no fallback root."""


@dataclass(frozen=True)
class Choice:  # docs/p831-common.md:5-13: replacement labels at heights 6, 7 and 8
    t: int
    d: int
    middle: int
    right: int


def search_top(h, spine):  # Scheme.lean:491-503 + docs/SPEC.md:21 (pilot only)
    left, right = spine[8, 0], spine[8, 1]
    d, middle = spine[6, 7], spine[7, 3]
    if (right & 255) == (left & 255):
        return Choice(0, d, middle, right)
    for t in range(1, TRIALS):
        middle = join(h, 3, 0, 6, 3, spine[6, 6], d ^ t)
        right = join(h, 3, 0, 7, 1, spine[7, 2], middle)
        if (right & 255) == (left & 255):
            return Choice(t, d ^ t, middle, right)
    raise SearchExhausted


@dataclass
class Tree:  # Scheme.lean:465-478; postorder result stores openings only for live leaves
    layer: int
    address: int
    halves: tuple
    levels: object = None
    leaves: object = None
    paths: object = None
    spine: object = None  # ordinary search inputs, even when returned tree is frozen
    winner: object = None  # None = search not requested, not t=0

    def opening(self, lf):  # Scheme.lean:472-478,589-594 (includes the opposite half)
        if not 0 <= lf < LIVE[self.layer]:
            raise IndexError("not a live leaf")
        if self.levels is not None:
            return [level[(lf >> k) ^ 1] for k, level in enumerate(self.levels)]
        return self.paths[lf].copy()

    def leaf(self, lf):  # Scheme.lean:469,480-488
        return self.levels[0][lf] if self.levels is not None else self.leaves[lf]


def heap(h, seed, layer, address):  # Scheme.lean:480-515, generalized to all layer parameters
    levels = [[ht_leaf(h, seed, layer, address, i)[0] for i in range(1 << H[layer])]]
    for k in range(H[layer]-1):
        cur = levels[-1]
        levels.append([join(h, layer, address, k, i//2, cur[i], cur[i+1])
                       for i in range(0, len(cur), 2)])
    spine = {p: levels[p[0]][p[1]] for p in SPINE} if layer == 3 else {}
    return Tree(layer, address, tuple(levels[-1]), levels=levels, spine=spine)


def stream(h, seed, layer, address):  # Scheme.lean:526-554; SPEC.md:59 all-opening diagnostic
    live, height = LIVE[layer], H[layer]
    leaves, paths, spine = [None]*live, [[None]*height for _ in range(live)], {}

    def emit(k, idx, node):  # Scheme.lean:548-554: this node opens the opposite interval
        if layer == 3 and (k, idx) in SPINE:
            spine[k, idx] = node
        if k == 0 and idx < live:
            leaves[idx] = node
        first = (idx ^ 1) << k
        for i in range(first, min(first + (1 << k), live)):
            paths[i][k] = node

    halves, _, _ = postorder(h, seed, layer, address, emit=emit)
    return Tree(layer, address, halves, leaves=leaves, paths=paths, spine=spine)


def freeze(h, built):  # Scheme.lean:469-478 + docs/SPEC.md:21-23,34
    """Commit once; the full heap patches slots, the stream patches emitted openings."""
    w = search_top(h, built.spine)
    if built.levels is not None:
        for k, i, val in ((6, 7, w.d), (7, 3, w.middle), (8, 1, w.right)):
            built.levels[k][i] = val
        built.halves = tuple(built.levels[-1])
    else:
        for lf, path in enumerate(built.paths):
            for k, idx, val in ((6, 7, w.d), (7, 3, w.middle), (8, 1, w.right)):
                if ((lf >> k) ^ 1) == idx:
                    path[k] = val
        built.halves = built.halves[0], w.right
    built.winner = w
    return built


def build_tree(h, seed, layer, address, variant, order="heap"):  # Scheme.lean:506-515; SPEC.md:21,59
    if variant not in ("accepted", "pilot") or order not in ("heap", "stream"):
        raise ValueError("unknown variant or tree order")
    if not 0 <= layer < 4 or not 0 <= address < (1 << sum(H[layer+1:])):
        raise ValueError("invalid tree coordinates")
    with h.phase("tree." + order):
        built = (heap if order == "heap" else stream)(h, seed, layer, address)
    if layer == 3 and variant == "pilot":
        with h.phase("tree.search"):
            freeze(h, built)
    return built
