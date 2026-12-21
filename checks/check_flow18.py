"""Upgrade the degree-sixteen identity to degree eighteen.
This checker uses the previously established low-degree theorem.
Run check_flow16.py first when checking both results from scratch.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_flow16 import canonical, transpose, oriented, degrees, remove, require, extend

# Terms of degree <= 16 are already real. Each factor of 5 in a
# denominator removes at least two of the original 23 edges.
SCALE = 5**3


@lru_cache(maxsize=250000)
def contract(g):
    n = len(g)
    if n < 4:
        return ()
    a = [list(r) for r in g]
    for i in range(n):
        a[i][i] = 0
    d = sum(map(sum, a))
    if d <= 16:
        return ()
    out = Counter()
    for i in range(n):
        for j in range(i):
            t = min(a[i][j], a[j][i])
            if not t:
                continue
            if d - 2*t <= 16:
                return ()
            a[i][j] -= t
            a[j][i] -= t
            extend(out, contract(tuple(map(tuple, a))), 1, 5**t)
            for k in range(n):
                a[j][k] += a[i][k]
                a[k][j] += a[k][i]
            extend(out, contract(remove(a, i)), 5**t-1, 5**t)
            return tuple(out.items())
    for i in range(n):
        m = sum(a[i])
        if m > 2:
            continue
        if d - m <= 16:
            return ()
        if not m:
            return tuple((k, 16*c) for k, c in contract(remove(a, i)))
        left = [j for j in range(n) for _ in range(a[j][i])]
        right = [j for j in range(n) for _ in range(a[i][j])]
        require(len(left) == m)
        for q in permutations(right):
            for j, k in zip(left, q):
                a[j][k] += 1
            extend(out, contract(remove(a, i)), 4, 5 if m == 2 else 1)
            for j, k in zip(left, q):
                a[j][k] -= 1
        return tuple(out.items())
    if d == 18 and n == 6:
        # All six semidegrees are three. This is the excess-six case.
        return ()
    u, v = canonical(a), canonical(transpose(a))
    if u == v:
        return ()
    return ((u, SCALE),) if u < v else ((v, -SCALE),)


def determinant(data):
    n = isqrt(len(data)-10)
    require(5 <= n <= 7 and len(data) == 10+n*n)
    a, b = data[:5], data[5:10]
    require(len(set(a)) == len(set(b)) == 5 and max(a+b) < n)
    g = [list(data[10+i*n:10+(i+1)*n]) for i in range(n)]
    require(sum(map(sum, g)) <= 18)
    for i in range(n):
        require(sum(g[i]) + (i in a) == sum(r[i] for r in g) + (i in b))
    out = Counter()
    for p in permutations(range(5)):
        sign = (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        for i, j in enumerate(p):
            g[a[i]][b[j]] += 1
        extend(out, contract(tuple(map(tuple, g))), sign)
        for i, j in enumerate(p):
            g[a[i]][b[j]] -= 1
    return tuple((k, c) for k, c in out.items() if c)


def targets():
    # At six vertices degree eighteen is already covered by excess six.
    found = set()
    for n in (4, 5):
        for deg in degrees(n, 18):
            if sum(deg) <= 16:
                continue
            for a in oriented(deg):
                u, v = canonical(a), canonical(transpose(a))
                if u != v:
                    found.add(min(u, v))
    return found


def main():
    data = Path(__file__).with_name("flow18.txt").read_text(encoding="ascii").splitlines()
    n, m = map(int, data[0].split())
    require((n, m) == (2631, 14) and len(data) == n+m+1)
    rows = [determinant(tuple(map(int, s))) for s in data[1:n+1]]
    proved = set()
    count = 0
    for line in data[n+1:]:
        terms = list(map(int, line.split()))
        require(terms and len(terms) % 2 == 0)
        out = Counter()
        for i, c in zip(terms[::2], terms[1::2]):
            require(0 <= i < n and c)
            extend(out, rows[i], c)
            count += 1
        fresh = {k for k, c in out.items() if c and k not in proved}
        require(len(fresh) == 1)
        proved.update(fresh)
    require(proved == targets())
    print(f"Verified {count} terms in {len(proved)} identities from {len(rows)} determinants.")


if __name__ == "__main__":
    main()
