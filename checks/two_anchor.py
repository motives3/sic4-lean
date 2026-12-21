"""Two-anchor identities and triangle ranks on both reference arrays."""
from collections import Counter
from itertools import combinations

import numpy as np

from field81 import k, model, power, rank

if not __debug__:
    raise RuntimeError("Enable assertions")

mul, add, neg, inv, dot = k.mul, k.add, k.neg, k.inv, k.dot


def basis(m, n):
    b = m[:, :0]
    for v in m.T:
        a = np.column_stack((b, v))
        if rank(a) > b.shape[1]:
            b = a
        if b.shape[1] == n:
            break
    assert b.shape[1] == n
    return b


def check(g):
    counts = Counter()
    triangles = []
    for h, t in combinations(range(16), 2):
        j = np.array([a for a in range(16) if a not in (h, t)])
        row = g[h]
        d = mul[g, mul[row[:, None], inv[row]]]
        assert (d[h] == 1).all()
        lam = d[j, t]
        z = inv[lam]
        b = np.ones(16, dtype=int)
        b[j] = add[lam, neg[z]]
        triangles.append(b)
        for v, m in ((lam, 2), (z, 1), (mul[lam, lam], 2), (mul[z, z], 2)):
            assert dot(v[None, :], np.ones((14, 1), dtype=int))[0, 0] == m

        s = add[lam[:, None], lam]
        offset = add[1, add[s, neg[mul[lam[:, None], lam]]]]
        ext = d[np.ix_(j, j)]
        a = mul[ext, lam]
        L = add[a, neg[offset]]
        assert rank(L) == 2
        u, w = basis(L, 2), basis(L.T, 2)
        r = np.column_stack((u, w))
        T = add[L, L.T]
        gram = dot(r.T, r)
        proj = dot(dot(r, k.inverse(gram)), r.T)
        assert np.array_equal(proj, neg[T])
        levels = np.column_stack((lam, np.ones_like(lam), z, mul[z, z]))
        assert not dot(levels.T, r).any()
        mixed = mul[u[:, :, None], w[:, None, :]].reshape(14, 4)
        for q in (z, mul[z, z]):
            weighted = mul[r, q[:, None]]
            assert np.array_equal(dot(r.T, weighted), neg[gram])
            assert not dot(mixed.T, weighted).any()

        p = np.arange(16)
        p[h], p[t] = t, h
        partner = d.T[np.ix_(p, p)]
        scale = np.ones(16, dtype=int)
        scale[j] = lam
        partner = mul[partner, mul[scale[:, None], inv[scale]]]
        assert not np.array_equal(partner, d)
        assert np.array_equal(partner[h], d[h])
        assert np.array_equal(partner[:, t], d[:, t])
        assert np.array_equal(mul[partner[np.ix_(j, j)], lam], a.T)
        profile = tuple(sorted(Counter(lam).values()))
        assert len(profile) >= 6
        counts[profile] += 1

    B = np.array(triangles)
    F = power(B, 3)
    assert rank(np.column_stack((B, F))) == 30
    assert rank(add[B, neg[F]]) == 15
    return counts


if __name__ == "__main__":
    for sign in (3, 6):
        x = int(np.flatnonzero(power(np.arange(81), 2) == add[2, sign])[0])
        result = check(mul[inv[3], model(k, x=x)])
        print("Reference parameter:", x, "edge profiles:", dict(result))
        assert result == {(1,)*8 + (2,)*3: 96, (1,)*4 + (2,)*5: 24}
