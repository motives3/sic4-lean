"""Exact recovery of the Cartan line from the net of double-point stresses.

All arithmetic uses the F81 routines collected in field81.py.
The alternate standard representative follows by applying Frobenius.
The endpoint input is the stress space. The known Gram is used only
to certify the answer, not to choose the solution of the linear system.
"""
from itertools import combinations

import numpy as np
from field81 import k, model, mat, rank, ker, get

TRI = np.array(list(combinations(range(16), 3)))


def equations(hs):
    # For every i and k, contract the middle slot against 1 and h_ij.
    t = np.zeros((len(hs)+1, 16, 16, len(TRI)), int)
    v = np.arange(len(TRI))
    h = np.array([np.ones((16, 16), int)]+[mat(b) for b in hs])
    for n in range(3):
        i, j, l = np.roll(TRI, n, axis=1).T
        t[:, i, l, v] = h[:, i, j]
        t[:, i, j, v] = k.neg[h[:, i, l]]
    return t.reshape(-1, len(TRI))


def expand(r):
    x = np.zeros((len(r), 16, 16, 16), int)
    for n in range(3):
        i, j, l = np.roll(TRI, n, axis=1).T
        x[:, i, j, l] = r
        x[:, i, l, j] = k.neg[r]
    return x


def contraction(a, b):
    return k.dot(a.reshape(16, -1), b.reshape(16, -1).T)


def system(basis):
    terms = []
    for i, x in enumerate(expand(basis)):
        for j, y in enumerate(expand(basis)):
            if j < i:
                continue
            t = contraction(x, y)
            terms.append((t if i == j else k.add[t, t.T]).ravel())
    return np.array(terms)


def sym(z, n):
    t = np.zeros((n, n), int)
    i, j = np.triu_indices(n)
    t[i, j] = t[j, i] = z
    return t


def recover(hs):
    """Recover the Cartan line by contraction without using the labelled Gram."""
    eq = equations(hs)
    basis = ker(eq)
    assert len(basis) == 5 and rank(basis) == 5
    assert not k.dot(eq, basis.T).any()
    i, j, l = TRI[~np.any(basis, axis=0)].T
    assert len(i) == 16 and np.all((i//4 == j//4) & (j//4 == l//4))
    c = system(basis)
    c0 = 1 - np.eye(16, dtype=int)
    sol = ker(np.vstack((c, k.neg[c0.ravel()])).T)
    # First normalize the inhomogeneous solution, then clear the affine column.
    assert len(sol) == 7
    a = sol[np.flatnonzero(sol[:, -1])[0]]
    a = k.mul[a, k.inv[a[-1]]]
    assert a[-1] == 1 and np.array_equal(k.dot(a[None, :-1], c)[0], c0.ravel())
    B = sym(a[:-1], len(basis))
    w = k.add[sol, k.neg[k.mul[sol[:, -1, None], a]]][:, :-1]
    assert rank(w) == 6 and not k.dot(w, c).any()
    z = np.vstack([sym(row, len(basis)) for row in w])
    dual = ker(z)
    assert dual.shape == (1, 5)
    line = k.dot(k.dot(dual, B), basis)
    assert line.any()
    return line[0], basis


def certificate():
    g = k.mul[model(k, x=9), k.inv[3]]
    D, hs, _ = get(g)
    assert len(hs) == 3 and not k.dot(D, hs.T).any()
    p = np.arange(16) ^ np.repeat([1, 1, 3, 3], 4)
    for row in hs:
        h = mat(row)
        y = k.mul[g, h]
        assert not k.dot(g, y).any() and not k.dot(y, g).any()
        assert np.array_equal(h[p][:, p], h)
    line, basis = recover(hs)
    i, j, l = TRI.T
    f = k.mul[g[i, j], k.mul[g[j, l], g[l, i]]]
    rev = k.mul[g[i, l], k.mul[g[l, j], g[j, i]]]
    b = k.add[f, k.neg[rev]]
    assert b.any() and rank(np.vstack((b, line))) == 1
    t = expand([b])[0]
    assert np.array_equal(contraction(t, t), 1 - np.eye(16, dtype=int))
    for a in range(16):
        # d=2, c=2. Test the triangle identity at the least vertex of each unordered triple.
        q = k.dot(t[a], t[a])
        s = i == a
        expected = k.add[k.mul[2, k.add[f[s], rev[s]]], 2]
        assert np.array_equal(q[j[s], l[s]], expected)
    # Wedge factors are the nonconstant Walsh characters of each four-set.
    spaces = []
    forms = []
    for omit, codes in enumerate(((1, 2, 1), (2, 3, 2), (3, 2, 3), (1, 3, 1))):
        sub = np.zeros((3, 16), int)
        for r, block in enumerate(x for x in range(4) if x != 3-omit):
            code = codes[r]
            for a in range(4):
                sub[r, 4*block+a] = 2 if (a & code).bit_count() % 2 else 1
        assert np.array_equal(k.dot(sub, sub.T), np.eye(3, dtype=int))
        assert all(not k.dot(sub, old.T).any() for old in spaces)
        spaces.append(sub)
        # Disjoint successive supports make only the identity term nonzero.
        forms.append(k.mul[sub[0, i], k.mul[sub[1, j], sub[2, l]]])
    alt = np.vstack((b, forms))
    assert rank(alt) == rank(np.vstack((alt, basis))) == 5
    cs = system(alt)
    assert rank(cs) == 9
    q, r = np.triu_indices(5)
    assert not cs[(q > 0) & (q < r)].any()
    print("PASS 3 independent stresses, 555 linear constraints, 5 alternating forms")
    print("PASS contraction rank 9, line recovered, 16 zero triples, nonidentity symmetry")


if __name__ == "__main__":
    certificate()
