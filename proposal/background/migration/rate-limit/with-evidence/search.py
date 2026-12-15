"""Exhaustive search over model.py, and the recorded run. Assertions must be enabled.

    python3 -B search.py            prints the record (selfcheck.out)
"""
from collections import Counter, deque
from functools import lru_cache
import sys

import model as m


if not __debug__:
    raise RuntimeError("Assertions must be enabled")

VALUES = range(1, 5)
NS = range(1, 5)
PS = (2, 3)
KINDS = ("R0", "Rb", "G", "I", "C", "H", "L")
POLICIES = (0, 1, 2, -1)  # -1: immediate reassembly through block close
totals = Counter()
over = set()
cache = lru_cache(maxsize=None)


def short(path):
    return len(path), path


def stamp(h, block):
    return tuple((h, tx) for tx in block)


def show(r, path):
    parts = []
    for h, (op, a, b) in path:
        if op == "R":
            op += str(a) + (f"f{b}" if b else "")
        elif op == "E":
            op += str(h + a - r.W)
        parts.append(str(h) + op)
    return ".".join(parts) or "_"


def audit_spend(r, s, tx, z):
    """Check using deltas and outpoint sets, separately from construction."""
    m.audit(r, z)
    op, a, b = tx
    before, after = set(s.pieces), set(z.pieces)
    assert min(z.d-s.d, z.f-s.f, z.a-s.a, s.x-z.x) >= 0
    if op == "R":
        assert not s.lock and 1 <= s.x-z.x == a <= r.q
        assert z.f-s.f == b and z.d == s.d and not z.wait
        assert z.lock == bool(z.x)
        assert before <= after
        if r.escrow and a > b:
            e, = after - before
            assert e[:2] == (r.W, a-b) and z.a == s.a
        else:
            assert before == after and z.a-s.a == a-b
    else:
        assert z.a == s.a and after <= before
        if op == "H":
            assert not s.wait and z.wait == r.W and s.x == z.x and after == before
            assert z.lock == s.lock and z.link == s.link
        elif op == "G":
            assert not after and not z.x and z.d-s.d == r.v
        elif op == "E":
            e, = before - after
            assert e[:2] == (a, b) and z.x == s.x
            assert z.lock == s.lock and z.link == s.link and z.wait == s.wait
        else:
            assert s.x and not z.x and before == after
        if op not in ("H", "E"):
            assert not z.lock and not z.link
        # A consumed outpoint cannot be presented again in this block.
        assert tx not in m.targets(r, z)
        assert z.d - s.d + z.f - s.f == s.x-z.x + sum(e[1] for e in before-after)
        if op in ("E", "S") and r.kind in ("H", "I", "Rb"):
            assert z.f == s.f


def audit_open(r, s, p, nxt):
    m.audit(r, nxt)
    assert nxt.pieces == tuple((l-1, v, i) for l, v, i in s.pieces if l > 1)
    assert nxt.a == s.a + sum(v for l, v, _ in s.pieces if l == 1)
    assert nxt.d == s.d + (s.x if s.wait == 1 else 0)
    assert nxt.lock == bool(s.lock and p and s.wait != 1)
    assert nxt.f == s.f


def coverage(r, s):
    """Can the proof cover every remaining input, ignoring sponsorship cost?"""
    total = s.x + sum(z for _, z, _ in s.pieces)
    txs = m.targets(r, s)
    if not total:
        assert not txs
    elif r.kind == "G":
        assert bool(txs) == (total >= r.v)
        if txs:
            assert txs == ((m.DIRECT,) if s.x == r.V else (("G", s.x, s.pieces),))
    elif r.kind == "R0":
        assert bool(txs) == (s.x == r.V)
    else:
        assert len(txs) + bool(s.wait) == len(s.pieces) + bool(s.x)


class Search:
    def __init__(self, r):
        self.r = r
        self.initial = m.State(r.V)
        self.moves = cache(self.moves)
        self.blocks = cache(self.blocks)
        self.next = cache(self.next)
        self.forced = cache(self.forced)
        self.drain = cache(self.drain)
        self.delays = {}
        self.forks = set()
        self.spent = set()

    def clear(self):
        for fn in (self.moves, self.blocks, self.next, self.forced, self.drain):
            fn.cache_clear()

    def moves(self, s):
        r = self.r
        out = []
        m.audit(r, s)
        coverage(r, s)
        for tx in m.proposals(r, s):
            z = m.apply(r, s, tx)
            audit_spend(r, s, tx, z)
            out.append((tx, z))
        totals["transactions"] += len(out)
        return tuple(out)

    def blocks(self, s):
        # Every order, including claiming an output in its creation block.
        # At equal closes, all future tests see the same states and clocks.
        paths = {s: ()}
        for tx, mid in self.moves(s):
            for end, tail in self.blocks(mid):
                path = (tx,) + tail
                if end not in paths or short(path) < short(paths[end]):
                    paths[end] = path
        return tuple(paths.items())

    def next(self, p, s):
        r = self.r
        phase = (p+1) % r.P
        nxt = m.opening(r, s, phase)
        audit_open(r, s, phase, nxt)
        return nxt

    def graph(self, n):
        """All neutral block boundaries to a fixed point. Undo and redo each edge."""
        r = self.r
        seen = {(0, self.initial)}
        queue = deque(seen)
        max_pieces = 0
        while queue:
            p, s = queue.popleft()
            for z, path in self.blocks(s):
                # The empty option includes the opening state. Every intermediate
                # transaction state is also a legal close.
                max_pieces = max(max_pieces, len(z.pieces))
                if z.d > r.v or (z.d + z.a > r.v):
                    assert not (z.x or z.f or z.pieces) and z.d + z.a == r.V
                    over.add((r.name, r.V, z.d, z.a))
                nxt = self.next(p, z)
                # This is an opening-to-opening edge. The undo record is its
                # immutable source. Re-execute from that source without caches.
                undo = m.restore(s)
                assert undo == s
                zz = undo
                for tx in path:
                    zz = m.apply(r, zz, tx)
                assert zz == z and m.opening(r, zz, (p+1) % r.P) == nxt
                coverage(r, nxt)
                totals["edges"] += 1
                key = ( (p+1) % r.P, nxt )
                if key not in seen:
                    seen.add(key)
                    queue.append(key)
        totals["openings"] += len(seen)
        assert max_pieces == (min(r.V, 1+(r.W+r.P-2)//r.P) if r.escrow else 0)

    def prefixes(self, horizon):
        """All no-proof histories up to each first presentation, including idles."""
        r = self.r
        layer = {self.initial: ()}
        for h in range(horizon+1):
            yield layer
            later = {}
            p = h % r.P
            for s, path in layer.items():
                for tx, end in [(None, s)] + [(t, z) for t, z in self.moves(s) if t[0] == "R"]:
                    newpath = path + ((h, tx),) if tx else path
                    nxt = self.next(p, end)
                    if nxt not in later or short(newpath) < short(later[nxt]):
                        later[nxt] = newpath
            layer = later

    def drain(self, p, s):
        """An attainable neutral upper bound. Minimize the number of releases."""
        r = self.r
        if not s.x:
            return m.loss(r, s) + sum(z for _, z, _ in s.pieces), ()
        h = r.P-p if s.lock else 0
        if h:
            for _ in range(h):
                s = self.next(p, s)
                p = (p+1) % r.P
        assert not s.wait
        a = (s.x-1) % r.q + 1
        tx = ("R", a, 0)
        z = m.apply(r, s, tx)
        loss, tail = self.drain((p+1) % r.P, self.next(p, z))
        return loss, ((h, tx),) + shift(h+1, tail)

    def forced(self, k, p, s, ages):
        """Maximize final loss. Ages count completed valid omissions."""
        r = self.r
        if not s.x and not s.pieces:
            return m.loss(r, s), ()
        if not ages and not s.wait:
            # No live evidence target. R0 is orphaned, or G can only
            # become poorer. The neutral upper bound is achievable.
            assert r.kind in ("R0", "G")
            return self.drain(p, s)
        optimum = None
        for z, block in self.blocks(s):
            nxt = self.next(p, z)
            clock = m.clocks(r, k, s, z, nxt, ages)
            if clock is None:
                continue
            assert len(clock) == m.obligations(r, nxt)
            value, path = self.forced(k, (p+1) % r.P, nxt, clock)
            if optimum is None or value >= optimum[0]:
                joined = stamp(0, block) + shift(1, path)
                if optimum is None or value > optimum[0] or short(joined) < short(optimum[1]):
                    optimum = value, joined
        assert optimum is not None, (r, k, p, s, ages)
        return optimum

    def worst(self, k, h, layer):
        r = self.r
        optimum = None
        for s, prefix in layer.items():
            ages = (0,) * m.obligations(r, s)
            value, path = self.forced(k, h % r.P, s, ages)
            if optimum is None or value >= optimum[0]:
                joined = prefix + shift(h, path)
                if optimum is None or value > optimum[0] or short(joined) < short(optimum[1]):
                    optimum = value, joined
        return optimum


def shift(h, path):
    return tuple((off+h, tx) for off, tx in path)


def expression(r, t, k):
    """Allowances whose window had closed before the evidence could be included."""
    return min(r.V, r.q * max(0, (t + max(k, 0) - r.W) // r.P + 1))


def in_range(r, k):
    """The window leaves at least one block for a challenge kept out k blocks."""
    return k == -1 or r.W >= k + 2


def rules():
    for V in VALUES:
        for N in NS:
            q = -(-V // N)
            for P in PS:
                for W in range(1, 2*P + 1):
                    for v in sorted({V, max(1, V - 1)}):
                        for kind in KINDS:
                            for net in ((False, True) if kind not in ("R0", "Rb") else (False,)):
                                yield N, m.Rule(kind, net, V, q, P, W, v)


def label(k):
    return "now" if k == -1 else str(k)


def case(r, n, t, k, value, path):
    return (f"V={r.V} N={n} q={r.q} P={r.P} W={r.W} v={r.v} t={t} k={label(k)} "
            f"loss={value} trace={show(r, path)}")


def grid():
    stats = {}
    count = 0
    distinct = set()
    gather = dict(whole=0, partial=0, first=None)
    for n, r in rules():
        count += 1
        S = Search(r)
        S.graph(n)
        row = stats.setdefault(r.name, dict(cases=0, ranged=0, differ=0, free=0, first=None, now=0, nowdiffer=0))
        for t, layer in enumerate(S.prefixes(n*r.P + r.W)):
            for k in POLICIES:
                value, path = S.worst(k, t, layer)
                e = expression(r, t, k)
                row["cases"] += 1
                distinct.add((r, t, k))
                if r.name == "G+":
                    if r.v == r.V:
                        assert value in (0, r.V)
                        gather["whole"] += 1
                    elif 0 < value < r.V:
                        gather["partial"] += 1
                        if gather["first"] is None:
                            gather["first"] = (r, n, t, k, value, path)
                if not in_range(r, k):
                    continue
                row["ranged"] += 1
                if k == -1:
                    row["now"] += 1
                    row["nowdiffer"] += value != e
                if not e:
                    row["free"] = max(row["free"], value)
                if value != e:
                    row["differ"] += 1
                    if row["first"] is None:
                        row["first"] = case(r, n, t, k, value, path) + f" expression={e}"
        S.clear()
    return count, stats, len({r for r, t, k in distinct}), len(distinct), gather


def one(kind, net, V, n, P, W, v, t, k):
    r = m.Rule(kind, net, V, -(-V // n), P, W, v)
    S = Search(r)
    for tt, layer in enumerate(S.prefixes(t)):
        if tt == t:
            value, path = S.worst(k, t, layer)
            return r, value, path


def table(kind, net, V, n, P, v, W, k, horizon):
    r = m.Rule(kind, net, V, -(-V // n), P, W, v)
    S = Search(r)
    row = [S.worst(k, t, layer)[0] for t, layer in enumerate(S.prefixes(horizon))]
    return f"  {r.name:<3} W={W} k={label(k)} : " + " ".join(map(str, row))


def blocks_of(path):
    out = [[] for _ in range(1 + max((h for h, _ in path), default=-1))]
    for h, tx in path:
        out[h].append(tx)
    return [tuple(b) for b in out]


def chain(r, blocks):
    c = m.Chain(r)
    for b in blocks:
        c.append(b)
    return c


def outcome(r, path):
    """Replay a trace on its own and let every remaining escrow settle."""
    return chain(r, blocks_of(path) + [()] * (r.W + 1)).views[-1]


def everything(r, c):
    """From the tip, include every challenge the evidence allows, block after block."""
    for _ in range(r.W + 1):
        s = m.opening(r, c.views[-1], len(c.blocks) % r.P)
        block = []
        while m.targets(r, s):
            tx = m.targets(r, s)[0]
            s = m.apply(r, s, tx)
            block.append(tx)
        c.append(block)
    return c.views[-1]


def replaced():
    """A replacement that drops a challenge is the same as keeping it out."""
    r = m.Rule("I", False, 2, 1, 2, 2, 2)
    blocks = [(("R", 1, 0),), (("E", 1, 1),)]
    kept = everything(r, chain(r, blocks))
    c = chain(r, blocks)
    c.replace(1, [()])
    dropped = everything(r, c)
    return r, m.loss(r, kept), m.loss(r, dropped)


def planted(patch, rule):
    """Run the neutral graph with one transition altered. True when an audit notices."""
    name, bad = patch
    real = getattr(m, name)
    setattr(m, name, lambda *args: bad(real, *args))
    try:
        Search(rule).graph(2)
    except AssertionError:
        return True
    finally:
        setattr(m, name, real)
    return False


def stays_open(real, rule, s, phase):
    """A piece is paid out and can still be challenged."""
    z = real(rule, s, phase)
    if s.pieces and s.pieces[0][0] == 1:
        return z._replace(pieces=((1,) + s.pieces[0][1:],) + z.pieces)
    return z


def unlocks(real, rule, s, tx, *rest):
    """A challenge of an escrow lets the successor release again in the same period."""
    z = real(rule, s, tx, *rest)
    return z._replace(lock=False) if tx[0] == "E" else z


def main():
    print("GRID V=1..4 N=1..4 P=2,3 W=1..2P v=V,V-1 t=0..N*P+W k=0,1,2,now")
    count, stats, rules_distinct, cases_distinct, gather = grid()
    print(f"CHECKED rules {count} cases {sum(s['cases'] for s in stats.values())} "
          f"transactions {totals['transactions']} edges {totals['edges']} openings {totals['openings']}")
    print(f"DISTINCT rules {rules_distinct} cases {cases_distinct} (N enters only through q)")
    print("PROVED on the grid, every state: paid to D + settled elsewhere + fees + live pieces = V")
    print("PROVED on the grid, every release: positive, at most q, none after another in its period; "
          "no piece paid twice")
    print("PROVED on the grid, one escrow per release, live at once: at most min(V, 1 + (W+P-2)//P)")
    print("EXPRESSION e = min(V, q*max(0, (t+k-W)//P + 1)), with k=0 for now; in range: W >= k+2, any W for now")
    for name in sorted(stats):
        s = stats[name]
        print(f"ROW {name} | cases {s['cases']} | in range {s['ranged']} | differ {s['differ']} | "
              f"worst where e=0: {s['free']} | first: {s['first'] or 'none'}")
    for name in ("I+", "L+", "H+"):
        assert stats[name]["differ"] == 0 and stats[name]["free"] == 0
    assert stats["C+"]["nowdiffer"] == 0
    print(f"PROVED on the grid, C+ under now: the worst loss equals e in all {stats['C+']['now']} cases")
    print(f"PROVED on the grid, G+ with v=V: the worst loss is 0 or V in all {gather['whole']} cases")
    r, n, t, k, value, path = gather["first"]
    print(f"GATHER G+ with v=V-1: {gather['partial']} cases with a loss strictly between; first: "
          + case(r, n, t, k, value, path))
    more = sorted({name for name, V, d, a in over if d == V})
    print("OVER D received more than v (v=V-1, the whole coin paid to D):", " ".join(more))
    assert more == ["H+", "H-", "I+", "I-"]
    print("TABLE V=4 N=4 q=1 P=2 v=4, loss by t=0..10")
    for kind, net, k, Ws in (("R0", False, 0, (2,)), ("Rb", False, 0, (2,)), ("Rb", False, -1, (2,)),
                             ("G", False, 0, (1, 2, 3, 4)), ("I", False, 0, (1, 2, 3, 4)),
                             ("I", False, 1, (2, 3, 4)), ("I", True, 0, (3,))):
        for W in Ws:
            print(table(kind, net, 4, 4, 2, 4, W, k, 10))
    for tag, args in (("R0", ("R0", False, 4, 4, 2, 2, 4, 0, 0)),
                      ("Rb", ("Rb", False, 4, 4, 2, 2, 4, 0, 0)),
                      ("G", ("G", False, 4, 4, 2, 2, 4, 1, 0)),
                      ("I-late", ("I", False, 4, 4, 2, 2, 4, 2, 0)),
                      ("I-short-window", ("I", False, 4, 4, 2, 2, 4, 0, 1)),
                      ("I-coin-fee", ("I", True, 4, 4, 2, 3, 4, 0, 0)),
                      ("C", ("C", False, 3, 1, 2, 2, 2, 0, 0)),
                      ("C-same-L", ("L", False, 3, 1, 2, 2, 2, 0, 0)),
                      ("C-same-I", ("I", False, 3, 1, 2, 2, 2, 0, 0))):
        r, value, path = one(*args)
        end = outcome(r, path)
        assert m.loss(r, end) == value and not end.x and not end.pieces
        word = "COMPARE" if tag.startswith("C-same") else "COUNTEREXAMPLE"
        print(f"{word} {tag} {r.name} " + case(r, args[3], args[7], args[8], value, path)
              + f" | to D {end.d}, elsewhere {end.a}, coin fee {end.f}")
    r, kept, dropped = replaced()
    assert (kept, dropped) == (0, 1)
    print(f"COUNTEREXAMPLE I-replaced {r.name} V={r.V} N=2 q={r.q} P={r.P} W={r.W} v={r.v}: release in block 0, "
          f"its escrow challenged in block 1, loss={kept}; block 1 replaced by an empty block and every "
          f"challenge included from block 2, loss={dropped}")
    assert planted(("opening", stays_open), m.Rule("I", False, 2, 1, 2, 2, 2))
    print("PLANTED a piece left open to challenge after it was paid out: noticed")
    assert planted(("claim", unlocks), m.Rule("I", False, 4, 1, 2, 2, 4))
    print("PLANTED a challenge that lets the successor release again in its period: noticed")
    print("OK")


if __name__ == "__main__":
    main()
