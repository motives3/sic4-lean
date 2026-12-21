"""Exact evaluations and three transfer ranks for the Walsh reference SIC.

Each directed edge contributes H = sqrt(5) G, where G is the unit Gram
matrix. The reference columns are indexed by ordered triples of distinct
labels modulo a group of order 48. The group is used only on the explicit
reference, with no symmetry assumed of a candidate SIC.
"""

from itertools import permutations, product

import numpy as np


def _check(condition, reason):
    if not condition:
        raise ValueError(reason)


# The eight basis vectors are (1, q, t, qt) and i times these four,
# with q = sqrt(5), t = sqrt(2+q). Bits 0,1,2 encode powers of q,t,i.
def _products():
    table = np.zeros((8, 8, 8), dtype=np.int64)
    for a, b in product(range(8), repeat=2):
        q, t, i = [((a >> k) & 1) + ((b >> k) & 1) for k in range(3)]
        for extra, coeff in ([(0, 2), (1, 1)] if t == 2 else [(0, 1)]):
            power = q + extra
            j = power % 2 + 2 * (t % 2) + 4 * (i % 2)
            table[a, b, j] += coeff * 5**(power // 2) * (-1)**(i // 2)
    return table.reshape(8, 64)


_PRODUCTS = _products()
_ONE, _Q, _T, _I = np.eye(8, dtype=np.int64)[[0, 1, 2, 4]]
_CONJ = np.array([1] * 4 + [-1] * 4, dtype=np.int64)
SCALE = 4**11


def _left(a):
    """Matrix of multiplication by a, acting on column vectors."""
    return (a @ _PRODUCTS).reshape(a.shape[:-1] + (8, 8)).swapaxes(-1, -2)


def _act(matrix, b):
    return (matrix @ b[..., None])[..., 0]


def _mul(a, b):
    return _act(_left(a), b)


def _reference():
    """Compute Z = 4 H in the coordinates of Sic4.Walsh.seed."""
    t, i, u = _T, _I, _ONE
    seeds = [[t, u, u, u], [i, t, u, -i], [i, i, t, -u], [i, u, -i, t]]
    cols = np.array([[x, a*y, b*z, a*b*w] for x, y, z, w in seeds
                     for a, b in product([1, -1], repeat=2)])
    gram = _mul(_CONJ * cols[:, None], cols[None, :]).sum(axis=2)
    # The unnormalized squared length is 5+q and 4q/(5+q) = q-1.
    z = _mul(_Q - _ONE, gram)
    diag = np.arange(16)
    _check(np.all(z[diag, diag] == 4*_Q), "wrong normalization")
    _check(np.array_equal(z * _CONJ, z.swapaxes(0, 1)), "non-Hermitian Gram")
    norms = _mul(z, z * _CONJ)
    _check(np.all(norms[~np.eye(16, dtype=bool)] == 16*_ONE), "wrong modulus")

    # The weighted l1 norm with generator weights 5/2, 5/2, 1 is
    # submultiplicative even when every intermediate sign is discarded.
    # This follows from 5 <= 25/4, 2+5/2 <= 25/4 and |-1| = 1.
    # Each edge has norm <= 25. At most 16^2 assignments, 11 edges
    # (padding by 4) and even one extra basis vector of norm <= 25/4
    # give a strict bound below 2^63 on every integer partial sum.
    weights = np.array([4, 10, 10, 25] * 2, dtype=np.int64)
    _check(np.all(np.abs(z) @ weights <= 100), "edge weight bound")
    _check(16**2 * 25**11 * 25 < 4 * 2**63, "int64 bound")
    return z


_REFLECT = (0, 1, 2, 3, 7, 6, 5, 4, 9, 8, 11, 10, 14, 15, 12, 13)


def _orbits(z):
    """Prove projective covariance and conjugate closure, then partition.

    If two Gram tables agree on all triangle products, their entrywise
    ratio satisfies r_ij = r_0j/r_0i. Thus the two tables differ by label
    phases. In a diagram the auxiliary phases cancel and the three anchor
    phases depend only on the charge. An entire column therefore changes
    by a common unit scalar. Its real and imaginary parts span the same
    real space, and the reflection gives closure under conjugation.
    """
    generators = [(0, 2, 3, 1, 10, 8, 9, 11, 15, 13, 12, 14, 4, 6, 7, 5),
                  (4, 5, 6, 7, 1, 0, 3, 2, 13, 12, 15, 14, 8, 9, 10, 11)]
    triangle = _mul(_mul(z[:, :, None], z[None, :, :]), z.swapaxes(0, 1)[:, None])
    for p in generators + [_REFLECT]:
        _check(sorted(p) == list(range(16)), "invalid permutation")
        expected = triangle * _CONJ if p == _REFLECT else triangle
        _check(np.array_equal(triangle[np.ix_(p, p, p)], expected), "triangle action")

    pending = [tuple(range(16))]
    group = set(pending)
    while pending:
        p = pending.pop()
        for g in generators:
            q = tuple(g[j] for j in p)
            if q not in group:
                group.add(q)
                pending.append(q)
        _check(len(group) <= 48, "group order")
    _check(len(group) == 48, "group order")
    reps, index = [], {}
    for triple in permutations(range(16), 3):
        if triple in index:
            continue
        orbit = {tuple(p[i] for i in triple) for p in group}
        _check(len(orbit) == 48 and index.keys().isdisjoint(orbit), "orbit partition")
        index.update(dict.fromkeys(orbit, len(reps)))
        reps.append(triple)
    _check(len(reps) == 70 and len(index) == 3360, "missing ordered triple")
    pairs = tuple(index[tuple(_REFLECT[i] for i in x)] for x in reps)
    _check(all(pairs[pairs[j]] == j for j in range(70)), "conjugate pairing")
    for x, j in index.items():
        _check(index[tuple(_REFLECT[i] for i in x)] == pairs[j], "reflection action")
    return np.array(reps), pairs


def conjugate_pairs():
    """Index of the orbit containing the reflection of each representative."""
    return _orbits(_reference())[1]


def _evaluator(z, reps):
    """Sum labels 4 and 3 in that order. Both range freely over 0,...,15."""
    mult = _left(z)
    labels = np.arange(16)
    boundary = {(i, j): mult[a, b] for i, a in enumerate(reps.T)
                for j, b in enumerate(reps.T) if i != j}
    spokes = {}
    for i, a in enumerate(reps.T):
        spokes[i, 3] = mult[a[:, None], labels]
        spokes[3, i] = mult[labels, a[:, None]]

    # This kernel sends the label-4 vector to its sum weighted by Z[3,4]^d,
    # for each label 3. Flatten (label, coefficient) at each end.
    kernels = {}
    power = _ONE
    for d in range(1, 4):
        power = _mul(z, power)
        kernels[d] = _left(power).transpose(1, 3, 0, 2).reshape(128, 128)

    def attach(v, m, j):
        for i in range(3):
            for _ in range(m[i, j]):
                v = _act(spokes[i, 3], v)
            for _ in range(m[j, i]):
                v = _act(spokes[3, i], v)
        return v

    def evaluate(m, h):
        n = len(m)
        _check(n in (3, 4, 5) and m.shape == (n, n), "diagram size")
        _check(np.issubdtype(m.dtype, np.signedinteger) and
               np.all((0 <= m) & (m <= 11)), "edge multiplicities")
        d = int(m.sum())
        _check(d <= 11 and not np.any(m.diagonal()), "degree or loop")
        _check(tuple(m.sum(1) - m.sum(0)) == h + (0,)*(n-3), "wrong charge")
        if n == 3:
            v = np.broadcast_to(_ONE, (70, 8))
        else:
            v = np.broadcast_to(_ONE, (70, 16, 8))
            if n == 5:
                _check(m[4, 3] == 0 and m[3, 4] in kernels, "auxiliary arcs")
                v = attach(v, m, 4)
                v = (v.reshape(70, 128) @ kernels[m[3, 4]]).reshape(70, 16, 8)
            v = attach(v, m, 3).sum(axis=1)
        for (i, j), matrix in boundary.items():
            for _ in range(m[i, j]):
                v = _act(matrix, v)
        return v * 4**(11-d)

    return evaluate


_CHARGES = ((0, 0, 0), (1, 0, -1), (1, 1, -2), (2, 0, -2), (2, 1, -3),
            (2, 2, -4), (3, 0, -3), (3, 1, -4), (3, 2, -5), (4, 0, -4),
            (4, 1, -5), (5, 0, -5))


def _rank70(block):
    """Exhibit a nonzero 70 by 70 minor by reducing q,t,i modulo 181."""
    # These relations present the actual coefficient ring. In Q(q),
    # 2+q is not a square since its conjugate 2-q is negative. Adjoining
    # the real root t therefore doubles the degree, and i doubles it again.
    # Hence a zero minor over C would also be zero after reduction.
    p, q, t, i = 181, 27, 36, 19
    _check(q*q % p == 5 and t*t % p == q+2 and i*i % p == p-1, "bad reduction")
    basis = np.array([1, q, t, q*t], dtype=np.int64)
    a = (block % p @ (np.r_[basis, i*basis] % p)) % p
    _check(a.shape[1] == 70, "number of representatives")
    for j in range(70):
        candidates = np.flatnonzero(a[j:, j])
        _check(candidates.size > 0, f"rank failure at column {j}")
        k = j + candidates[0]
        a[[j, k]] = a[[k, j]]
        a[j] = a[j] * pow(int(a[j, j]), -1, p) % p
        a[j+1:] = (a[j+1:] - a[j+1:, j:j+1] * a[j]) % p


def _transfers(raw, values, evaluate, z, reps):
    """Check all three transition matrices on one list of representatives.

    Interchanging anchors 1 and 2 produces the missing charge (1,-1,0).
    The only simplification is cancellation of an opposite anchor edge,
    valid for any SIC since the three anchors are distinct.
    """
    zero, first, second = (0, 0, 0), (1, -1, 0), (1, 0, -1)
    swapped = []
    for m in raw[second]:
        p = [0, 2, 1, *range(3, len(m))]
        swapped.append(m[np.ix_(p, p)])
    blocks = {zero: raw[zero], first: swapped, second: raw[second]}
    tables = {zero: values[zero], first: np.stack([evaluate(m, first) for m in swapped]),
              second: values[second]}
    for h, g, i, j in [(zero, first, 0, 1), (first, second, 1, 2), (second, zero, 2, 0)]:
        targets = {tuple(m.flat): r for r, m in enumerate(blocks[g])}
        _check(len(targets) == len(blocks[g]), "duplicate diagram")
        common = []
        for r, m in enumerate(blocks[h]):
            n = m.copy()
            if n[j, i] > 0:
                n[j, i] -= 1
            else:
                n[i, j] += 1
            u = targets.get(tuple(n.flat))
            if u is not None:
                common.append((r, u))
        src, dst = np.array(common).T
        a = tables[h][src]
        b = tables[g][dst]
        # Multiply the shorter diagram by its new arc. After cancellation
        # this is the reverse arc. The padded result has one extra factor 4,
        # already covered by the 25/4 allowance in the overflow bound.
        for short, x, y, d, e in [(True, a, b, i, j), (False, b, a, j, i)]:
            use = [k for k, r in enumerate(src) if (blocks[h][r][j, i] == 0) == short]
            edge = z[reps[:, d], reps[:, e]]
            _check(np.array_equal(_mul(edge, x[use]), 4*y[use]), "edge transfer")
        _rank70(b)
        print(f"Transfer {h} -> {g}: {len(common)} shared rows, rank 70.")


def columns(raw):
    """Return twelve exact tables in the given diagram order.

    Each table has shape (rows,140,4). The first 70 columns give the real
    parts and the next 70 give the imaginary parts in the same orbit order.
    Divide the four coefficients in the basis (1,q,t,qt) by SCALE = 4^11.
    """
    z = _reference()
    reps, _ = _orbits(z)
    evaluate = _evaluator(z, reps)
    values = {h: np.stack([evaluate(m, h) for m in raw[h]]) for h in _CHARGES}
    _transfers(raw, values, evaluate, z, reps)
    return {h: np.concatenate([a[:, :, :4], a[:, :, 4:]], axis=1)
            for h, a in values.items()}

