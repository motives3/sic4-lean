"""Verify the eight-label survivors against the two reference arrays.

Run with Python assertions enabled, passing the full split and inert
standard outputs of the C++17 enumeration, in that order.
"""

import sys
from itertools import combinations
from pathlib import Path

import numpy as np

from field81 import k, model, power, rank


if not __debug__:
    raise RuntimeError("Enable Python assertions")

# Pivot index -> reference parameter and ordered pivot (zero-based labels).
PIVOTS = {140: (9, [0, 1, 2, 8]), 1348: (k.mul[3, k.inv[9]], [0, 4, 8, 9])}
PHASE = np.array([power(10, i) for i in range(80)])
assert len(set(PHASE)) == 80 and power(10, 80) == 1


def reference(index, exponents):
    x, anchor = PIVOTS[index]
    t = model(k, x=x)
    pivot = t[np.ix_(anchor, anchor)]
    assert np.array_equal(pivot[0], [3, 1, 1, 1])
    assert np.array_equal(pivot[np.triu_indices(4, 1)][3:], PHASE[exponents])
    inv = k.inverse(pivot)
    assert inv is not None
    # In a rank-four completion the pivot columns and rows determine T.
    assert np.array_equal(t, k.dot(k.dot(t[:, anchor], inv), t[anchor]))
    points = {}
    for i in sorted(set(range(16)) - set(anchor)):
        assert t[0, i] == 1
        key = tuple(t[anchor[1:], i])
        assert key not in points
        points[key] = i
    return t, anchor, points


def exterior(u):
    # Rows are coordinates of the 28 pairwise wedges of 8 rows of length 4.
    i, j = np.array(list(combinations(range(8), 2))).T[:, :, None]
    a, b = np.array(list(combinations(range(4), 2))).T
    return k.add[k.mul[u[i, a], u[j, b]], k.neg[k.mul[u[i, b], u[j, a]]]]


def check_survivor(ref, codes):
    t, anchor, points = ref
    assert len(codes) == 4 and codes == sorted(set(codes))
    labels = set(anchor)
    for z in codes:
        assert 0 <= z < 80**3
        key = tuple(PHASE[[z//6400, z//80 % 80, z % 80]])
        labels.add(points[key])
    assert len(labels) == 8
    # Use the omitted dyads themselves as the complement basis. Their
    # square terms vanish. The 28 mixed columns are tensors of wedges.
    rest = sorted(set(range(16)) - labels)
    x = exterior(t[np.ix_(anchor, rest)].T)
    y = exterior(t[np.ix_(rest, anchor)])
    assert rank(k.mul[x[:, :, None], y[:, None, :]].reshape(28, 36)) == 28


def verify(path, split):
    lines = Path(path).read_text(encoding="utf-8-sig").splitlines()
    m, count, singular, generator = (80, 3017, 6578, 10) if split else (82, 3163, 7206, 368)
    assert lines[:2] == [f"alphabet {m} generator {generator}",
                         f"pivots {count} singular {singular} total {m**3}"]
    first = hits = batch = 0
    covered = singular
    seen, seeds, ranks = set(), set(), {}
    for line in lines[2:-1]:
        name, *args = line.split()
        values = list(map(int, args))
        if name == "seed":
            seed, *exp = values
            assert split and seed not in seeds and first <= seed < min(first+128, count)
            assert len(exp) == 3 and all(0 <= x < 80 for x in exp)
            seeds.add(seed)
            ref = reference(seed, exp)
        elif name == "solution":
            idx, r, *codes = values
            assert split and idx == seed and r == 28
            assert tuple(values) not in seen
            seen.add(tuple(values))
            check_survivor(ref, codes)
            batch += 1
        elif name == "block":
            lo, hi, size, _, _, _, n = values
            assert lo == first < hi == min(first+128, count) and n == batch
            covered += size
            hits += batch
            first, batch = hi, 0
        else:
            assert name == "rank" and first == count
            r, n = values
            assert 0 <= r <= 36 and n > 0 and r not in ranks
            ranks[r] = n
    assert first == count and covered == m**3 and not batch
    assert seeds == (set(PIVOTS) if split else set())
    assert ranks == ({28: 112, 31: 229, 32: 349, 33: 470, 34: 421, 35: 14647}
                     if split else {33: 20, 34: 260, 35: 22436})
    assert hits == len(seen) == sum(n for r, n in ranks.items() if r <= 28)
    assert lines[-1] == f"total {sum(ranks.values())} kept {hits} truncated 0"
    print(f"alphabet {m}: {sum(ranks.values())} cliques, {hits} reference embeddings")


if __name__ == "__main__":
    assert len(sys.argv) == 3
    verify(sys.argv[1], True)
    verify(sys.argv[2], False)
