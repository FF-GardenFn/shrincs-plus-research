"""Exhaust a four-join, two-trial analogue of the lower-tree proof.

Two possible agreement residues, with nonuniform word masses (2,2,1,1)/6.
This enumerates random-function evaluations, not independent trial tapes:
two equal incoming operands must return the same answer in that column.
"""
from fractions import Fraction as F


weights = (2, 2, 1, 1)
W = sum(weights)
ncol = 4
words = range(len(weights))
pair = [[[0 for _ in words] for _ in words] for _ in range(2)]
rows = [[0 for _ in words] for _ in range(ncol)]
fixed = [[[0 for _ in words] for _ in range(2)] for _ in range(ncol)]
cases = [0, 0, 0]  # first hit, second hit, exhausted
exhaust_after_alias = 0


def visit(path, mass):
    global exhaust_after_alias
    u, v = path[-1]
    if len(path) <= ncol:
        if u == v:
            for y in words:
                visit(path + [(y, y)], mass * W * weights[y])
        else:
            for y in words:
                for z in words:
                    visit(path + [(y, z)], mass * weights[y] * weights[z])
        return
    for x in words:
        m = mass * weights[x]
        winner = 0 if u % 2 == x % 2 else 1 if v % 2 == x % 2 else 2
        cases[winner] += m
        y = v if winner == 1 else u  # zero-trial fallback only on exhaustion
        pair[int(winner == 2)][x][y] += m
        if winner == 1:
            assert all(p != q for p, q in path)  # rejected row cannot bind
        if winner == 2 and any(p == q for p, q in path[1:-1]):
            exhaust_after_alias += m
        for j, (p, q) in enumerate(path[:-1]):
            fixed[j][0][p] += m
            fixed[j][1][q] += m
            for arg in {p} if winner == 0 else {p, q}:
                rows[j][arg] += m


if __name__ == "__main__":
    for pad in words:
        visit([(pad, pad ^ 1)], weights[pad])
    total = W ** (2 + 2*ncol)
    assert sum(cases) == total and all(cases) and exhaust_after_alias
    for exhausted in (0, 1):
        branch_mass = cases[2] if exhausted else sum(cases[:2])
        for x in words:
            for y in words:
                same = x % 2 == y % 2
                want = 2*weights[x]*weights[y] if same != bool(exhausted) else 0
                assert pair[exhausted][x][y] * W**2 == branch_mass * want
    for j in range(ncol):
        for t in (0, 1):
            assert all(fixed[j][t][z] * W == total * weights[z] for z in words)
        for s in words:  # untouched sibling, independent of this input column
            for z in words:
                incidence = F(weights[s], W) * F(rows[j][z], total)
                assert incidence <= 2 * F(weights[s]*weights[z], W**2)
    print("PASS: stopped row incidence, miss binding, success and fallback pair laws")
    print("first hit, second hit, exhaustion:", *(F(n, total) for n in cases))
    print("exhaustion with an intermediate alias:", F(exhaust_after_alias, total))
