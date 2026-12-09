"""Address-based raw signature savings; exact expectations, no signing and no simulation."""
from fractions import Fraction as Q
from itertools import product
from layout import A, C, D, H, K, M, N


def occupied(r, m):
    """Expected nonempty bins after m independent draws among 2**r bins."""
    n = 2**r
    return Q(n**m - (n-1)**m, n**(m-1))


def paths(x, start, stop, m):
    """Savings in nodes: send distinct siblings, or just missing siblings."""
    copies = sum(m - x[r] for r in range(start+1, stop+1))
    # At each level each occupied parent has two children; x[r] are computable.
    frontier = sum(m - (2*x[r-1] - x[r]) for r in range(start+1, stop+1))
    return copies, frontier


def count_from_addresses(leaves):
    """Independent wire count: build actual address sets; works on variable-depth trees."""
    siblings, known = set(), {""}
    for leaf in leaves:
        for j, bit in enumerate(leaf):
            known.add(leaf[:j+1])
            siblings.add(leaf[:j] + ("0" if bit == "1" else "1"))
    unshared = sum(map(len, leaves))
    return unshared-len(siblings), unshared-len(siblings-known)


def sl(m):
    height = H*D
    x = [occupied(r, m) for r in range(height + A + 1)]
    dup, mp = (N*v for v in paths(x, 0, height, m))
    # The ten FORS trees have distinct namespaces even at the same key address.
    fdup, fmp = (N*K*v for v in paths(x, height, height+A, m))
    secrets = N*K*(m-x[-1])
    wots = N*(M+C)*sum(m-x[r] for r in range(H, height+1, H))
    worst_x = [min(2**r, m) for r in range(height+1)]
    floor_dup, floor_mp = (N*v for v in paths(worst_x, 0, height, m))
    # Spread evenly: achieves both minima, with no repeated WOTS/FORS addresses.
    # Frontier savings = duplicate savings + 2*(x[height]-1) nodes. Any
    # missing terminal prefix reduces the last term by two, but also loses at
    # least one occupied prefix at EACH of the last two levels versus spread
    # (2**(height-1) >= m). Thus it cannot lower the frontier minimum.
    spread = [format(i, f"0{height}b")[::-1] for i in range(m)]
    assert tuple(v*N for v in count_from_addresses(spread)) == (floor_dup, floor_mp)
    assert len({s[:H] for s in spread}) == m
    print(f"SL m={m}: HT copies {float(dup):.4f}, frontier {float(mp):.4f}, "
          f"WOTS {float(wots):.4f}, FORS copies {float(fdup):.3g}, "
          f"FORS frontier+secrets {float(fmp+secrets):.3g} B")
    print(f"  copies incl WOTS+FORS {float(dup+wots+fdup+secrets):.4f}; "
          f"frontier incl WOTS+FORS {float(mp+wots+fmp+secrets):.4f}; "
          f"minima {floor_dup}, {floor_mp} B")


def balanced(depth, m):
    n = 1 << depth
    results = [count_from_addresses([format(i, f"0{depth}b") for i in range(s, s+m)])
               for s in range(n-m+1)]
    means = [Q(sum(col), len(col))*N for col in zip(*results)]
    worst = [min(col)*N for col in zip(*results)]
    print(f"BX depth={depth}, m={m}: copies mean/min {float(means[0]):.4f}/{worst[0]}; "
          f"frontier mean/min {float(means[1]):.4f}/{worst[1]}; "
          f"start=0 frontier {results[0][1]*N} B")


def unbalanced(depth, m):
    leaves = ["0"*i + "1" for i in range(depth)] + ["0"*depth]
    results = [count_from_addresses(leaves[s:s+m]) for s in range(depth+2-m)]
    for s, (dup, mp) in enumerate(results):
        assert mp == (m-1)*(s+1) + m*(m-1)//2
        assert dup == mp-2*(m-1)
    print(f"UX depth={depth}, m={m}: copies mean/min "
          f"{Q(sum(x[0]*N for x in results),len(results))}/{min(x[0]*N for x in results)}; "
          f"frontier mean/min {Q(sum(x[1]*N for x in results),len(results))}/{results[0][1]*N} B")


def crosscheck():
    # Exhaust a small tree, including identical routes. Neither the address-set
    # count nor this sum uses the occupancy or sibling-frontier formulas.
    depth = 3
    leaves = list(map("".join, product("01", repeat=depth)))
    for m in (2, 3):
        totals = [0, 0]
        for batch in product(leaves, repeat=m):
            dup, mp = count_from_addresses(batch)
            totals[0] += dup
            totals[1] += mp
        x = [occupied(r, m) for r in range(depth+1)]
        assert tuple(Q(t, len(leaves)**m) for t in totals) == paths(x, 0, depth, m)


if __name__ == "__main__":
    crosscheck()
    for m in (2, 5, 20):
        sl(m)
        balanced(8, m)
        unbalanced(31, m)
