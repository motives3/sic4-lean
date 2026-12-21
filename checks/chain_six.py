"""Exact coefficient test for five pairs on the support of a rank-six change.

Only the edge values are restricted to F81. The variables in the final
linear tests can belong to any extension. Requires NumPy and field81.py.
"""

from collections import Counter
from itertools import combinations, permutations
import numpy as np
from field81 import k

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

M, A, I, N = k.mul, k.add, k.inv, k.neg


def add(*xs):
    v = 0
    for x in xs:
        v = A[v, x]
    return v


def mul(*xs):
    v = 1
    for x in xs:
        v = M[v, x]
    return v


def moments(t):
    s = add(*t.T)
    q = add(*M[t, t].T)
    return add(1, N[s]), N[add(1, q, M[s, s])]


def split_quartic(coeff):
    roots = []
    xt = np.arange(1, 81)
    for _ in range(4):
        h = 0
        for c in coeff[::-1]:
            h = add(mul(xt, h), c)
        rr = np.flatnonzero(h == 0)
        if not len(rr):
            return []
        x = rr[0] + 1
        roots.append(x)
        for t in range(len(coeff)-2, -1, -1):
            coeff[t] = add(coeff[t], mul(x, coeff[t+1]))
        assert coeff[0] == 0
        coeff = coeff[1:]
    return roots


def profiles():
    pairs = [(a, b) for a, b in combinations(range(1, 81), 2)
             if A[1, A[a, b]] == M[a, b]]
    assert len(pairs) == 38
    p = np.array([M[a, b] for a, b in pairs])
    sets = np.array(list(combinations(range(38), 5)))
    u, v = moments(p[sets])
    nr, w = moments(I[p[sets]])
    r = N[nr]
    idx = np.flatnonzero((v == 0) == (w == 0))
    z = np.array(pairs)[sets[idx]].reshape(-1, 10)
    # Evaluate the quartic at all ten levels, with the product still free.
    a = mul(z, z, add(mul(z, add(z, N[u[idx], None])), v[idx, None]))
    b = add(1, N[mul(z, r[idx, None])])
    prod = mul(v[idx], I[w[idx]])  # 0 encodes a free nonzero product.
    eq = add(a, mul(prod[:, None], b))
    for ix in np.flatnonzero((eq == 0).any(axis=1) | (prod == 0)):
        j = idx[ix]
        for p0 in ([prod[ix]] if prod[ix] else range(1, 81)):
            if not np.any(add(a[ix], mul(p0, b[ix])) == 0):
                continue
            roots = split_quartic([p0, N[mul(p0, r[j])], v[j], N[u[j]], 1])
            if len(roots) == 4 and sum(x in z[ix] for x in roots) >= 2:
                if max(Counter([*z[ix], *roots]).values()) <= 4:
                    yield tuple(z[ix]), tuple(roots)


def possible(case):
    levels, rest = case
    out = [l for l in rest if l not in levels]
    if len(out) < 2:
        return True
    x, y = out
    if x == y:
        return False
    q = lambda l: add(mul(l, l), N[l], 2)
    a = add(1, x, y, N[mul(x, y)])
    t = add(mul(a, a), mul(q(x), q(y)), mul(x, y))
    return mul(t, t) == mul(a, a, q(x), q(y))


def evaluate(levels):
    ds = A[1, I[np.asarray(levels)]]
    assert len(set(ds)) == 10 and 0 not in ds
    w = np.array([mul(A[d, 2], I[mul(*(A[d, N[h]] for h in ds if d != h))])
                  for d in ds])

    def ev(mask, extra):
        # Polynomial and derivative at all ten nodes.
        vals, ders = [], []
        for x in ds:
            v, h = 1, 0
            if extra:
                v, h = A[1, M[x, x]], N[x]
            for i in mask:
                t = A[x, N[ds[i]]]
                v, h = M[v, t], A[v, M[h, t]]
            vals.append(v)
            ders.append(h)
        return np.array(vals), np.array(ders)

    z = A[1, M[ds[:, None], ds]]
    kernels = []
    for a, b in combinations(range(5), 2):
        select = [2*a, 2*a+1, 2*b, 2*b+1]
        p, dp = ev(select, True)
        q, dq = ev([i for i in range(10) if i not in select], False)
        num = A[M[p[:, None], q], M[q[:, None], p]]
        deriv = A[M[p[:, None], dq], M[q[:, None], dp]]
        assert np.all(num[z == 0] == 0)
        kernel = np.where(z, M[num, I[z]], M[deriv, I[ds][:, None]])
        assert np.array_equal(kernel, kernel.T) and not kernel.diagonal().any()
        kernels.append(M[kernel, M[w[:, None], w]])
    return ds, np.array(kernels)


def coeffs(ds, order):
    subs = np.array(list(combinations(range(10), order)))
    # Expand products of 1+b*d+c*d^2, recording the two exponents.
    polys = {(0, 0): np.ones(len(subs), dtype=int)}
    for t in range(order):
        d = ds[subs[:, t]]
        nxt = {}
        for (x, y), p in polys.items():
            for pos in ((x, y), (x+1, y), (x, y+1)):
                nxt[pos] = A[nxt.get(pos, 0), p]
                p = M[p, d]
        polys = nxt
    return subs, np.array(list(polys.values()))


def dets(K, subs):
    n = subs.shape[1]
    if n == 3:
        i, j, h = subs.T
        return N[mul(K[:, i, j], K[:, i, h], K[:, j, h])]
    out = 0
    for p in permutations(range(n)):
        if any(i == j for i, j in enumerate(p)):
            continue  # zero diagonal
        odd = sum(x > y for x, y in combinations(p, 2)) % 2
        t = mul(*(K[:, subs[:, i], subs[:, j]] for i, j in enumerate(p)))
        out = A[out, N[t] if odd else t]
    return out


def equations(ds, K, mask, n):
    subs, ct = coeffs(ds, n)
    idx = mask[subs].sum(axis=1)
    mat = dets(K, subs)
    eq = np.zeros((len(K), len(ct), 2*mask.max()), dtype=int)
    for pos, u in enumerate(idx):
        eq[:, :, u] = A[eq[:, :, u], M[mat[:, pos, None], ct[None, :, pos]]]
    return eq


def contradiction(eq):
    # The first column represents the empty product. Eliminate it last.
    for j in range(1, eq.shape[1]):
        ok = np.flatnonzero(eq[:, j])
        if len(ok):
            v = eq[ok[0]]
            v = M[v, I[v[j]]]
            eq = A[eq, N[M[eq[:, j, None], v]]]
    assert not eq[:, 1:].any() and eq[:, 0].any()


candidates = list(profiles())
kept = [c for c in candidates if possible(c)]
assert (len(candidates), len(kept)) == (2143, 288)
tests = 0
for levels, rest in kept:
    var = sorted(set(levels) & set(rest))
    assert 1 <= len(var) <= 4
    mask = np.array([2**var.index(v) if v in var else 0 for v in levels])
    ds, K = evaluate(levels)
    h3 = equations(ds, K, mask, 3)
    h5 = equations(ds, K, mask, 5)
    for j in range(len(K)):
        contradiction(np.vstack((h3[j], h5[j])))
        tests += 1
assert tests == 2880
print("Profiles, profiles after outside test, inconsistent systems:",
      len(candidates), len(kept), tests)
