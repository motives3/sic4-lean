"""Check the biform dimension and the obstruction at the reference Gram."""
from itertools import combinations_with_replacement
import numpy as np
from field81 import k, model, power, E, get, mat, rank, data

slots = np.asarray(list(combinations_with_replacement(range(4), 2)))
a, b = slots.T
a, b = a[:, None], b[:, None]
s, t = slots.T
s, t = s[None, :], t[None, :]
target = k.mul[2, ((a == s) & (b == t)).astype(int) + ((a == t) & (b == s))]
diagonal = (a == b) & (a == s) & (a == t)


def total(z):
    return int(k.dot(z.ravel()[None, :], np.ones((z.size, 1), dtype=int))[0, 0])


def third(z):
    e1 = e2 = e3 = 0
    for v in z.T:
        e3, e2, e1 = (k.add[e3, k.mul[v, e2]], k.add[e2, k.mul[v, e1]],
                      k.add[e1, v])
    assert not e1.any()
    return e3


def monomials(x, y):
    return k.mul[k.mul[y[:, a], y[:, b]], k.mul[x[:, s], x[:, t]]]


def jacobian(x, y):
    # Including scalar directions instead of introducing a free weight.
    dpart = []
    for z, w in [(x, y), (y, x)]:
        for i in np.eye(4, dtype=int):
            u = k.add[k.mul[z[:, a], i[b]], k.mul[z[:, b], i[a]]]
            v = k.mul[w[:, s], w[:, t]]
            h = k.mul[u, v]
            dpart.append(h if z is y else h.transpose(0, 2, 1))
    return np.vstack(dpart).reshape(-1, 100)


def test(root):
    g = k.mul[model(k, x=root), k.inv[3]]
    g[0, 1:] = 1
    g[1:, 0] = 2
    A, d, w = data(g)
    x = g[:, :4]
    y = k.dot(k.inverse(g[:4, :4]), g[:4, :]).T
    # A non-diagonal basis makes the target's divided coefficient visible.
    p = np.eye(4, dtype=int)
    p[0, 1], p[1, 2] = 9, 3
    x, y = k.dot(x, p), k.dot(k.inverse(p), y.T).T
    assert np.array_equal(k.dot(x, y.T), g)
    m = monomials(x, y)
    assert np.array_equal(k.dot(np.ones((1, 16), dtype=int), m.reshape(16, 100)),
                          target.reshape(1, 100))
    J = jacobian(x, y)
    assert rank(J) == 97
    _, forms, _ = get(g)
    assert len(forms) == 3
    # Convert the three edge matrices to the separately symmetric tensor.
    L = k.mul[x[:, :, None], y[:, None, :]].reshape(16, 16)
    coeffs = []
    seen = False
    for h in forms:
        H = mat(h)
        B = k.dot(k.dot(L.T, H), L).reshape(4, 4, 4, 4)
        assert np.array_equal(B, B.swapaxes(0, 2))
        assert np.array_equal(B, B.swapaxes(1, 3))
        c = k.mul[B[a, s, b, t], k.mul[1 + (a != b).astype(int), 1 + (s != t).astype(int)]]
        assert not k.dot(J, c.reshape(100, 1)).any()
        coeffs.append(c.ravel())
        hf = power(H, 3)
        Y = k.mul[A, hf]
        assert not k.dot(A, Y).any() and not k.dot(Y, A).any()
        gap = k.add[E, k.neg[k.add[A, d]]]
        phi = total(k.mul[hf, w])
        assert total(k.mul[Y, gap.T]) == phi
        actual = total(third(k.mul[c, m].reshape(16, 100)))
        expected = third(k.mul[c, target].reshape(1, 100))[0]
        correction = total(power(c[diagonal], 3))
        seen |= bool(correction)
        assert k.add[k.add[actual, k.neg[expected]], correction] == phi == 0
    assert seen and rank(np.array(coeffs)) == 3
    print("root", root, "Jacobian rank 97, dual dimension 3, Witt tests passed")


if __name__ == "__main__":
    test(9)
    test(int(power(9, 3)))
