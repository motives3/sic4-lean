"""Seven distinct complementary pairs over F81 cannot have the edge moments."""

from itertools import combinations
from math import comb
from field81 import k

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

M, A, I, N = k.mul, k.add, k.inv, k.neg


def moments(values):
    u = v = w = x = 0
    for p in values:
        assert p != 0
        t = I[p]
        u, v, w, x = A[u, p], A[v, M[p, p]], A[w, t], A[x, M[t, t]]
    return u, v, w, x


def matches(products):
    triples = {}
    for triple in combinations(products, 3):
        triples.setdefault(moments(triple), []).append(triple)
    assert sum(map(len, triples.values())) == comb(len(products), 3)
    total = 0
    for quad in combinations(products, 4):
        total += 1
        u, v, w, x = moments(quad)
        need = N[u], A[1, N[v]], N[w], A[1, N[x]]
        for triple in triples.get(need, []):
            if quad[-1] < triple[0]:
                yield quad + triple
    assert total == comb(len(products), 4)


pairs = [(a, b) for a, b in combinations(range(1, 81), 2)
         if A[1, A[a, b]] == M[a, b]]
products = sorted(M[a, b] for a, b in pairs)
assert len(products) == len(set(products)) == 38
assert len({x for pair in pairs for x in pair}) == 76

# Positive control: permit the two products from self-paired levels.
# The seven products below then really do meet all four target moments.
control = (1, 3, 6, 14, 23, 53, 71)
assert moments(control) == (0, 1, 0, 1)
assert set(control) - set(products) == {3, 6}
assert list(matches(control)) == [control]

assert not list(matches(products))
print("No matching septuple among 38 distinct-pair products.")
