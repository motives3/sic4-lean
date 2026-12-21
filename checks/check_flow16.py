"""Verify the degree-sixteen identity by exact graph contraction.

Python 3.10 or later. Each row specifies one five-by-five Gram determinant
and an oriented monomial multiplier. Vertex assignments are unrestricted.
All arithmetic is integral after scaling each summand by 5**11.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import isqrt
from pathlib import Path

TARGET = (
    (0, 0, 0, 0, 3),
    (0, 0, 0, 3, 0),
    (1, 2, 0, 0, 0),
    (2, 0, 2, 0, 0),
    (0, 1, 1, 1, 0),
)


def require(ok):
    if not ok:
        raise ValueError("Invalid graph certificate")


def transpose(a):
    return tuple(zip(*a))


def canonical(a):
    # Only vertices with the same in- and out-multiplicities need to be permuted.
    groups = {}
    for i, (r, c) in enumerate(zip(a, transpose(a))):
        key = (tuple(sorted(r)), tuple(sorted(c)))
        groups.setdefault(key, []).append(i)
    choices = (permutations(groups[k]) for k in sorted(groups))
    return min(bytes(a[i][j] for i in p for j in p)
               for t in product(*choices) for p in (sum(t, ()),))


def remove(a, i):
    return tuple(tuple(r[:i]) + tuple(r[i+1:]) for k, r in enumerate(a) if k != i)


def divide(c, d):
    q, r = divmod(c, d)
    require(r == 0)
    return q


def extend(out, terms, num=1, den=1):
    for k, c in terms:
        out[k] += divide(num*c, den)


UNIT = 5**11


@lru_cache(maxsize=180000)
def reduce_graph(g):
    n = len(g)
    if n <= 3:
        # A balanced graph on at most three vertices reduces to a triangle
        # and unoriented pairs. The latter can be contracted first.
        if not any(g[i][j] and g[j][i] for i in range(n) for j in range(i)):
            return ()
    a = [list(r) for r in g]
    for i in range(n):
        a[i][i] = 0
    out = Counter()
    for i in range(n):
        for j in range(i):
            t = min(a[i][j], a[j][i])
            if not t:
                continue
            # The pair contributes 5^(-t) off the diagonal, and one on it.
            a[i][j] -= t
            a[j][i] -= t
            extend(out, reduce_graph(tuple(map(tuple, a))), 1, 5**t)
            for k in range(n):
                a[j][k] += a[i][k]
                a[k][j] += a[k][i]
            extend(out, reduce_graph(remove(a, i)), 5**t-1, 5**t)
            return tuple(out.items())
    for i in range(n):
        m = sum(a[i])
        if m > 2:
            continue
        if not m:
            return tuple((k, 16*c) for k, c in reduce_graph(remove(a, i)))
        left = [j for j in range(n) for _ in range(a[j][i])]
        right = [j for j in range(n) for _ in range(a[i][j])]
        require(len(left) == m)
        for q in permutations(right):
            for j, k in zip(left, q):
                a[j][k] += 1
            extend(out, reduce_graph(remove(a, i)), 4, 5 if m == 2 else 1)
            for j, k in zip(left, q):
                a[j][k] -= 1
        return tuple(out.items())
    u, v = canonical(a), canonical(transpose(a))
    if u == v:
        return ()
    return ((u, UNIT),) if u < v else ((v, -UNIT),)


def determinant(data):
    n = isqrt(len(data)-10)
    require(5 <= n <= 7 and len(data) == 10+n*n)
    a, b = data[:5], data[5:10]
    require(len(set(a)) == len(set(b)) == 5 and max(a+b) < n)
    g = [list(data[10+i*n:10+(i+1)*n]) for i in range(n)]
    require(sum(map(sum, g)) <= 17)
    for i in range(n):
        require(sum(g[i]) + (i in a) == sum(r[i] for r in g) + (i in b))
    out = Counter()
    for p in permutations(range(5)):
        sign = (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        for i, j in enumerate(p):
            g[a[i]][b[j]] += 1
        extend(out, reduce_graph(tuple(map(tuple, g))), sign)
        for i, j in enumerate(p):
            g[a[i]][b[j]] -= 1
    return tuple(out.items())


def degrees(n, budget, least=3):
    if n == 0:
        yield ()
        return
    for m in range(least, budget//n+1):
        for other in degrees(n-1, budget-m, m):
            yield (m,)+other


@lru_cache(maxsize=None)
def row_tuples(total, caps):
    if total == 0:
        return ((0,)*len(caps),)
    if sum(caps) < total:
        return ()
    return tuple((d,) + tail for d in range(min(caps[0], total)+1)
                 for tail in row_tuples(total-d, caps[1:]))


def oriented(deg, rows=(), left=None):
    if left is None:
        left = deg
    i = len(rows)
    n = len(deg)
    if i == n:
        require(not any(left))
        yield rows
        return
    caps = tuple(c if j > i or (j < i and rows[j][i] == 0) else 0
                 for j, c in enumerate(left))
    for r in row_tuples(deg[i], caps):
        rem = tuple(a-b for a, b in zip(left, r))
        if all(rem[j] <= sum(deg[i+1:])-deg[j] for j in range(i+1, n)):
            yield from oriented(deg, rows+(r,), rem)


def small_cores():
    # A reduced vertex has semidegree at least three. Sort these degrees.
    # Up to three vertices every balanced oriented core is reversible.
    found = set()
    for n in (4, 5, 6):
        for deg in degrees(n, max(16, 2*n+6)):
            for a in oriented(deg):
                u, v = canonical(a), canonical(transpose(a))
                if u != v:
                    found.add(min(u, v))
    return found


def span(known, data):
    # Each extra determinant has just one as yet unproved core.
    r = dict(determinant(tuple(map(int, data))))
    outside = {k for k, v in r.items() if v and k not in known}
    require(len(outside) == 1)
    known.update(outside)


def main():
    lines = Path(__file__).with_name("flow16.txt").read_text(encoding="ascii").splitlines()
    require(len(lines) == 932 and int(lines[0]) == 72000)
    out = Counter()
    for line in lines[1:]:
        c, data = line.split()
        extend(out, determinant(tuple(map(int, data))), int(c))
    require(len(reduce_graph(TARGET)) == 1)
    extend(out, reduce_graph(TARGET), -int(lines[0]), 125)
    require(not any(out.values()))
    known = {reduce_graph(TARGET)[0][0]}
    for data in (
        "0123401234000002000011010100110000101000001110",
        "0123401234000002000011020000101000100100001110",
        "0123401234000002000011020000101000101000000210",
        "0123401234000002000011020000200000001100001110",
        "0123401234000002000011000200020000200000002010",
    ):
        span(known, data)
    require(small_cores() == known)
    print("Verified 931 weighted terms, five further minors and all six reversal pairs.")


if __name__ == "__main__":
    main()
