"""Verify the seven-label computation, with assertions enabled.

Pass the compiled seven.cpp program to enumerate both alphabets. Alternatively
use --logs followed by split and inert output files, in increasing pivot order.
The second option only checks the coverage counters and retained blocks.
"""

from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess
import sys

import numpy as np

from field81 import k, ker, model, power

if not __debug__:
    raise RuntimeError("Enable Python assertions")

PIVOTS = {140: (9, [0, 1, 2, 8]), 1348: (k.mul[3, k.inv[9]], [0, 4, 8, 9]),
          1841: (k.mul[3, k.inv[9]], [0, 7, 14, 1])}
PHASE = np.array([power(10, n) for n in range(80)])
assert len(set(PHASE)) == 80 and power(10, 80) == 1
PAIRS = np.array(list(combinations(range(4), 2)))
I, J = np.triu_indices(9)


def sumfield(values):
    out = 0
    for v in values:
        out = k.add[out, v]
    return out


def factors(exp, codes):
    c = np.ones((4, 4), int)
    np.fill_diagonal(c, 3)
    a, b = np.triu_indices(4, 1)
    c[a[3:], b[3:]] = PHASE[exp]
    c[b, a] = k.inv[c[a, b]]
    inv = k.inverse(c)
    assert inv is not None
    cols = np.ones((3, 4), int)
    for i, z in enumerate(codes):
        cols[i, 1:] = PHASE[[z//6400, z//80 % 80, z % 80]]
    u = np.vstack((c.T, cols))
    v = np.vstack((np.eye(4, dtype=int), k.dot(k.inv[cols], inv)))
    t = k.dot(v, u.T)
    assert np.all(np.diag(t) == 3)
    assert np.all(k.mul[t, t.T] == np.eye(7, dtype=int) + 1)
    return u, v, t


def complement(u, v):
    # W consists of P with v_i P u_i + j tr(P) = 0.
    h = k.add[k.mul[v[:, :, None], u[:, None, :]], 3*np.eye(4, dtype=int)]
    w = ker(h.reshape(7, 16)).reshape(9, 4, 4)
    tr = sumfield(w[:, a, a] for a in range(4))
    g = k.add[k.dot(w.reshape(9, 16), w.transpose(0, 2, 1).reshape(9, 16).T),
              k.mul[tr[:, None], tr]]
    assert k.inverse(g) is not None
    a, b = np.repeat(PAIRS, 6, axis=0).T[:, :, None]
    c, d = np.tile(PAIRS, (6, 1)).T[:, :, None]

    def term(i, j):
        return k.add[k.mul[w[i, a, c], w[j, b, d]], k.neg[k.mul[w[i, a, d], w[j, b, c]]]]

    phi = term(I, J)
    mixed = I != J
    phi[:, mixed] = k.add[phi[:, mixed], term(J[mixed], I[mixed])]
    z = ker(phi)
    mats = np.empty((len(z), 9, 9), int)
    mats[:, I, J] = z
    mats[:, J, I] = z
    return w, g, phi, mats


def edge_matrix(w, g, mats, u, v):
    # On a missing dyad P, f = v_0 P u_1. Multiplication by f takes
    # (v_1 P, P u_0) to (v_0 P, P u_1).
    def rows(i, j):
        first = k.dot(v[j:j+1], w.transpose(1, 0, 2).reshape(4, -1)).reshape(9, 4)
        second = k.dot(w.reshape(36, 4), u[i, :, None]).reshape(9, 4)
        return np.vstack((first.T, second.T))

    left = rows(0, 1)
    right = k.dot(rows(1, 0), k.inverse(g))
    b = np.column_stack([k.dot(left, z).ravel() for z in mats] + [k.neg[right].ravel()])
    ans = ker(b)
    assert len(ans) == 1 and ans[0, -1] != 0
    coeff = k.mul[ans[0, :-1], k.inv[ans[0, -1]]]
    z = sumfield(k.mul[c, t] for c, t in zip(coeff, mats))
    assert np.array_equal(k.dot(left, z), right)
    return z


def reference(index, t):
    x, anchor = PIVOTS[index]
    ref = model(k, x=x)
    labels = list(anchor)
    for j in range(4, 7):
        found = np.flatnonzero(np.all(ref[anchor] == t[:4, j, None], axis=0))
        assert len(found) == 1
        labels.append(int(found[0]))
    assert len(set(labels)) == 7
    assert np.array_equal(ref[np.ix_(labels, labels)], t)


def check(index, exp, codes):
    u, v, t = factors(exp, codes)
    w, g, phi, mats = complement(u, v)
    r = 45 - len(mats)
    if index in PIVOTS:
        reference(index, t)
        assert r >= 33
        return index, r
    if r == 36:
        operators = [k.dot(a, g) for a in mats]
        assert any(not np.array_equal(k.dot(a, b), k.dot(b, a))
                   for a, b in combinations(operators, 2))
        return "commutator", r
    assert r == 35
    z = edge_matrix(w, g, mats, u, v)
    assert np.any(k.dot(phi, k.dot(k.dot(z, g), z)[I, J, None]))
    return "square", r


def verify(outputs):
    # A full run may be split into disjoint contiguous pivot intervals.
    first = {80: 0, 82: 0}
    covered = {80: 6578, 82: 7206}
    hist = {80: Counter(), 82: Counter()}
    tally = Counter()
    seen = set()
    for lines in outputs:
        m = int(lines[0].split()[1])
        assert m in (80, 82)
        count, singular, generator = (3017, 6578, 10) if m == 80 else (3163, 7206, 368)
        assert lines[:2] == [f"alphabet {m} generator {generator}",
                             f"pivots {count} singular {singular} total {m**3}"]
        batch, hits = Counter(), Counter()
        ranks = {}
        index = None
        for line in lines[2:-1]:
            name, *args = line.split()
            values = list(map(int, args))
            if name == "seed":
                index, *exp = values
                assert m == 80 and first[m] <= index < min(first[m] + 32, count)
                assert len(exp) == 3 and all(0 <= x < m for x in exp)
            elif name == "solution":
                idx, r, *codes = values
                assert m == 80 and idx == index and r in (6, 7)
                assert len(codes) == 3 and codes == sorted(set(codes))
                assert all(0 <= z < m**3 for z in codes)
                key = (idx, *codes)
                assert key not in seen
                seen.add(key)
                tally[check(index, exp, codes)] += 1
                batch[r] += 1
            elif name == "block":
                lo, hi, size, _, _, _, n = values
                assert first[m] == lo < hi <= min(first[m] + 32, count)
                assert n == sum(batch.values())
                first[m] = hi
                covered[m] += size
                hits.update(batch)
                batch.clear()
                index = None
            else:
                assert name == "rank"
                r, n = values
                assert -1 <= r <= 7 and n > 0 and r not in ranks
                ranks[r] = n
        assert not batch
        assert {r: n for r, n in ranks.items() if r >= 0} == hits
        assert lines[-1] == f"total {sum(ranks.values())} kept {sum(hits.values())} truncated 0"
        hist[m].update(ranks)
    assert first == {80: 3017, 82: 3163}
    assert covered == {80: 80**3, 82: 82**3}
    assert hist[80] == {-1: 8061094, 6: 173, 7: 2}
    assert hist[82] == {-1: 11258609}
    assert tally == {(140, 36): 74, (140, 35): 6, (1348, 36): 55, (1348, 33): 1,
                     (1841, 36): 1, ("commutator", 36): 30, ("square", 35): 8}
    print("Split: 8061269 triangles, 30 failed commutation, 8 failed the square test,"
          " 137 unique reference completions")
    print("Inert: 11258609 triangles, all excluded by the linear constraints")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        program = str(Path(sys.argv[1]).resolve())
        verify(subprocess.check_output([program, mode], text=True).splitlines()
               for mode in ("split", "inert"))
    else:
        assert len(sys.argv) >= 4 and sys.argv[1] == "--logs"
        verify(Path(p).read_text(encoding="utf-8-sig").splitlines() for p in sys.argv[2:])
