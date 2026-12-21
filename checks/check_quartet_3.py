"""Verify the characteristic-three quartet criterion over the algebraic closure.

From the repository root run python -B checks/check_quartet_3.py PATH_TO_VERIFIER.
The executable is built from quartet_quadratic.cpp with assertions enabled.
"""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import hashlib
import struct
import subprocess
import sys
import tempfile
import zlib

import numpy as np

from field81 import K, QuadraticField, model

if not __debug__:
    raise SystemExit("Run with assertions enabled")
if sys.byteorder != "little":
    raise SystemExit("The binary witness format requires a little-endian host.")

# Encode a+b*j by a+3*b. The field F is used for the equations.
# The extension K is used only for the explicit reference points.
p = 3
q = 3
F = QuadraticField(3, 2)
edges = list(combinations(range(4), 2))
I = np.eye(12, dtype=np.int64)
off = [(i, j) for i in range(4) for j in range(4) if i != j]
last = [(1, 2), (1, 3), (2, 3)]


def rref(a, stop=None):
    a = a.copy()
    idx = []
    for j in range(a.shape[1] if stop is None else stop):
        r = len(idx)
        opts = np.flatnonzero(a[r:, j])
        if not len(opts):
            continue
        i = opts[0] + r
        a[[i, r]] = a[[r, i]]
        a[r, j:] = F.mul[a[r, j:], F.inv[a[r, j]]]
        term = F.neg[a[:, j]].copy()
        term[r] = 0
        ix = np.flatnonzero(term)
        a[ix, j:] = F.add[a[ix, j:], F.mul[term[ix, None], a[r, j:]]]
        idx.append(j)
    return (a, idx)


def mm(a, b):
    a, b = (np.asarray(a, dtype=np.int64), np.asarray(b, dtype=np.int64))
    x, y = (a % p, a // p)
    u, v = (b % p, b // p)
    return (x @ u - y @ v) % p + p * ((x @ v + y @ u) % p)


def anchor(t):
    T = np.ones((4, 4), dtype=np.int64)
    np.fill_diagonal(T, q)
    for (i, j), v in zip(last, t):
        T[i, j], T[j, i] = (v, F.inv[v])
    return F.mul[T, F.inv[q]]


# Regular anchors use B = 5 V P U and eliminate one off-diagonal entry.
def pencil(t):
    A = F.inverse(anchor(t))
    assert A is not None
    ctrl = [(0, 0), (1, 0), (1, 2), (1, 3), (2, 0), (3, 0)]
    outs = [e for e in off if e not in ctrl]
    mark = next((ij for ij in outs if A[ij[1], ij[0]]), None)
    if mark is None:
        return
    ij = ctrl + [e for e in outs if e != mark]
    B = np.zeros((4, 4, 12), dtype=np.int64)
    for j in range(4):
        B[j, j] = I[0]
    for k, e in enumerate(ij):
        B[e] = I[k]
    rhs = F.add[F.mul[5 % p, I[0]], F.neg[mm(A.T.reshape(1, 16), B.reshape(16, 12))[0]]]
    B[mark] = F.mul[F.inv[A[mark[::-1]]], rhs]
    assert np.array_equal(mm(A.T.reshape(1, 16), B.reshape(16, 12))[0], F.mul[5 % p, I[0]])
    Y = mm(B.transpose(2, 0, 1), A)
    g = F.mul[F.inv[20 % p], F.add[mm(Y.reshape(12, 16), Y.transpose(0, 2, 1).reshape(12, 16).T), F.neg[5 % p] * np.outer(I[0], I[0])]]
    H = F.inverse(g)
    assert H is not None
    u, v = np.array(edges).T

    def pairs(y, z):
        return F.mul[B[u[:, None], y][:, :, :, None], B[v[:, None], z][:, :, None, :]]
    phi = F.add[pairs(u, v), F.neg[pairs(v, u)]].reshape(36, 144)
    assert not mm(phi, H.reshape(-1, 1)).any()
    Z = np.zeros((12, 12), dtype=np.int64)
    Z[:6] = mm(np.array([B[i, j] for i, j in [(0, 1), (0, 0), (0, 2), (0, 3), (2, 1), (3, 1)]]), H)
    assert np.array_equal(Z[:6, :6], Z[:6, :6].T)
    Z[6:, :6] = Z[:6, 6:].T
    R = np.zeros((21, 12, 12), dtype=np.int64)
    for r, (i, j) in enumerate(combinations_with_replacement(range(6, 12), 2)):
        R[r, i, j] = R[r, j, i] = 1
    eq = mm(phi, np.concatenate((R, Z[None])).reshape(-1, 144).T)
    h, ix = rref(eq, 21)
    assert not h[len(ix):, -1].any()
    if len(ix) != 9:
        return
    free = [j for j in range(21) if j not in ix]
    coeff = np.zeros((13, 21), dtype=np.int64)
    coeff[:, ix] = F.neg[h[:9, [-1] + free].T]
    coeff[1:, free] = I
    S = mm(coeff, R.reshape(21, 144))
    S[0] = F.add[S[0], Z.ravel()]
    assert not mm(phi, S.T).any()
    return (mm(S.reshape(-1, 12, 12), g), phi, H, ij)


# Variable zero pads the affine monomials to the requested degree.
mons = [list(combinations_with_replacement(range(13), k)) for k in range(5)]
into = []
for k in range(4):
    loc = {a: i for i, a in enumerate(mons[k + 1])}
    into.append(np.array([[loc[tuple(sorted(t + (v,)))] for t in mons[k]] for v in range(13)]))


# For singular anchors, work directly with the exterior dyad P.
def sing_pencil(t, kind, edge):
    G = anchor(t)
    I4 = np.eye(4, dtype=np.int64)
    if kind == 0:
        V, U = (I4, G)
    elif kind == 1:
        V, U = (G, I4)
    else:
        R, ix = rref(G)
        assert len(ix) == 3 and kind == 2
        V = I4 * 0
        V[:, :3] = G[:, ix]
        U = R.copy()
    assert np.array_equal(mm(V, U), G)
    tau = I4.ravel()

    def functional(x, y):
        return F.mul[x[:, None], y].ravel()
    rows = F.add[F.mul[5 % p, np.array([functional(V[i], U[:, i]) for i in range(4)])], F.neg[tau]]
    A, ix = rref(rows)
    assert len(ix) == 4
    free = [j for j in range(16) if j not in ix]
    C = np.zeros((16, 12), dtype=np.int64)
    C[free] = I
    C[ix] = F.neg[A[:, free]]
    assert not mm(rows, C).any()
    B = C.reshape(4, 4, 12)
    tau = mm(tau, C)
    g = F.mul[F.inv[4 % p], F.add[F.mul[5 % p, mm(C.T, B.transpose(1, 0, 2).reshape(16, 12))], F.neg[F.mul[tau[:, None], tau]]]]
    H = F.inverse(g)
    assert H is not None
    u, v = np.array(edges).T

    def pairs(y, z):
        return F.mul[B[u[:, None], y][:, :, :, None], B[v[:, None], z][:, :, None, :]]
    phi = F.add[pairs(u, v), F.neg[pairs(v, u)]].reshape(36, 144)
    assert not mm(phi, H.reshape(-1, 1)).any()

    def forms(i, j):
        return mm(np.array([functional(V[i], e) for e in I4] + [functional(e, U[:, j]) for e in I4]), C)
    i, j = edge
    ctrl = forms(j, i)
    rhs = mm(forms(i, j), H)
    R = np.zeros((78, 12, 12), dtype=np.int64)
    for r, (a, b) in enumerate(combinations_with_replacement(range(12), 2)):
        R[r, a, b] = R[r, b, a] = 1
    eq = np.vstack((mm(ctrl, R).reshape(78, -1).T, mm(phi, R.reshape(78, -1).T)))
    rhs = np.r_[rhs.ravel(), np.zeros(36, dtype=np.int64)]
    h, ix = rref(np.column_stack([eq, rhs]), 78)
    if h[len(ix):, -1].any():
        return 'empty'
    if len(ix) != 66:
        return len(ix)
    free = [j for j in range(78) if j not in ix]
    coeff = np.zeros((13, 78), dtype=np.int64)
    coeff[:, ix] = h[:66, [-1] + free].T
    coeff[1:, ix] = F.neg[coeff[1:, ix]]
    coeff[1:, free] = I
    S = mm(coeff, R.reshape(78, 144))
    assert not mm(phi, S.T).any()
    return (mm(S.reshape(-1, 12, 12), g), phi, H, None)


# Multiply the inverse metric by successive powers of the edge operator.
# Retain a row basis of the minor constraints at each degree.
def equations(pen):
    M, phi, H, ij = pen
    old = H[None]
    selected = []
    for d, idx in enumerate(into, 1):
        new = np.zeros((len(mons[d]), 12, 12), dtype=np.int64)
        for B, pos in zip(M, idx):
            new[pos] = F.add[new[pos], mm(B, old)]
        old = new
        eq = mm(phi, new.reshape(len(new), 144).T)
        if d == 1:
            assert not eq.any()
            continue
        _, ix = rref(eq.T)
        for j in ix:
            line = np.zeros(1820, dtype=np.uint8)
            line[:len(new)] = eq[j]
            selected.append(line)
    return np.array(selected)


def marked(T, P):
    a, b, c, d = P
    return tuple((int(F.mul[T[a, i], F.mul[T[i, j], T[j, a]]]) for i, j in [(b, c), (b, d), (c, d)]))


# The larger orbit here only determines how to read the first archive.
# Coverage is proved separately by plain(), which does not use Frobenius.
def orbit(t):
    T = F.mul[q, anchor(t)]
    ob = {marked(T, P) for P in permutations(range(4))}
    return ob | {tuple(map(int, F.inv[list(u)])) for u in ob} | {tuple(map(int, F.bar[list(u)])) for u in ob} | {tuple(map(int, F.bar[F.inv[list(u)]])) for u in ob}


# Reference points and the order of the certificate systems.
k = K()
T = model(k)
arrays = {9: T, int(k.mul[3, k.inv[9]]): model(k, int(k.mul[3, k.inv[9]]))}
data = defaultdict(list)
for x, H in arrays.items():
    for P in permutations(range(16), 4):
        i, b, c, d = P
        t = tuple((int(k.mul[H[i, j], k.mul[H[j, l], H[l, i]]]) for j, l in [(b, c), (b, d), (c, d)]))
        if max(t) < 9:
            data[t].append((x, P))
todo = set(product(range(1, 9), repeat=3))
table = {}
while todo:
    t = min(todo)
    group = orbit(t)
    todo -= group
    table[t] = (len(data.get(t, [])) // 48, F.inverse(anchor(t)) is None)


def normalized(T, P):
    P = list(P) + sorted(set(range(16)) - set(P))
    Y = T[np.ix_(P, P)]
    d = Y[0].copy()
    d[0] = 1
    return k.mul[k.mul[Y, d[:, None]], k.inv[d][None, :]]


def completions(data, t):
    models_by_point = {}
    _, _, _, ij = pencil(t)
    for x, P in data[t]:
        T = normalized(arrays[x], P)
        assert np.array_equal(T[:4, :4], k.mul[q, anchor(t)])
        B = k.mul[T[:4, None, 4:], T[None, 4:, :4].transpose(0, 2, 1)]
        c = np.array([B[i, j] for i, j in ij])
        Z = k.dot(k.mul[c, B[0, 1]], c.T)
        key = tuple(Z.ravel())
        rays = tuple(sorted(map(tuple, c.T)))
        if key in models_by_point:
            assert models_by_point[key] == rays
        models_by_point[key] = rays
    return models_by_point


def plain(t):
    A = F.mul[q, anchor(t)]
    s = {marked(A, P) for P in permutations(range(4))}
    return s | {tuple(F.inv[list(x)]) for x in s}


# Cover the remaining triples using relabelling and reciprocation only.
todo = set(product(range(1, 9), repeat=3))
for t in table:
    todo -= plain(t)
extra = {}
while todo:
    t = min(todo)
    extra[t] = (0, F.inverse(anchor(t)) is None)
    todo -= plain(t)


def more_tasks():
    assert Counter(extra.values()) == {(0, False): 7, (0, True): 1}
    covered = set()
    for t, (n, s) in list(table.items()) + list(extra.items()):
        g = plain(t)
        assert not covered.intersection(g)
        covered |= g
    assert covered == set(product(range(1, 9), repeat=3))
    for t, (n, s) in extra.items():
        if s:
            for r in range(3):
                assert sing_pencil(t, r, (1, 0)) == 'empty'
        else:
            yield (t, 0, pencil(t))


def tasks():
    assert set(data) == {(1, 1, 1), (2, 2, 2), (3, 6, 3), (6, 3, 6)}
    for H in arrays.values():
        for r, s in combinations(range(16), 2):
            assert max(Counter((k.mul[H[r, e], H[e, s]] for e in range(16) if e not in (r, s))).values()) <= 2
    assert Counter(table.values()) == {(0, False): 14, (0, True): 4, (2, False): 2, (12, False): 1}
    direct = []
    for t, (n, s) in table.items():
        if n:
            assert len(completions(data, t)) == n
        for r in range(3 if s else 1):
            if t == (4, 5, 4) and r in (1, 2):
                continue
            pen = sing_pencil(t, r, (0, 2) if r == 2 else (0, 1)) if s else pencil(t)
            if isinstance(pen, tuple):
                yield (t, n, pen)
            else:
                assert pen == 'empty'
                direct.append((t, r))
    assert direct == [((1, 2, 4), 1), ((1, 2, 4), 2)]
    t = (4, 5, 4)
    for r, e in ((1, (1, 0)), (2, (1, 2))):
        yield (t, 0, sing_pencil(t, r, e))
    yield from more_tasks()


def check(exe):
    exe = Path(exe).resolve(strict=True)
    b = Path(__file__).with_name('quartet_3_paths.zlib').read_bytes()
    assert hashlib.sha256(b).hexdigest() == 'e85eb32c7d7ede06a193f7e950aa83727ad237162707caabbe60c7448986da56'
    with tempfile.TemporaryDirectory() as where:
        inp = Path(where) / 'input.bin'
        out = Path(where) / 'witnesses.bin'
        b2 = Path(__file__).with_name('quartet_3_extra.zlib').read_bytes()
        assert hashlib.sha256(b2).hexdigest() == '141bbfa34426ff0be520d363eb0922aa11ed8070e38ed06b956bd32f57f9bf4b'
        out.write_bytes(zlib.decompress(b) + zlib.decompress(b2))
        with inp.open('wb') as w, out.open('rb') as f:
            for i, (t, n, pen) in enumerate(tasks(), 1):
                a = equations(pen)
                h = struct.pack('<5H', *t, n, len(a))
                assert f.read(10) == h
                m = struct.unpack('<H', f.read(2))[0]
                path = np.frombuffer(f.read(m * 6), dtype='<u2').reshape(m, 3)
                leads = set(map(int, path[:, 2]))
                assert len(leads) == m and max(leads) < 1820
                if n:
                    assert m == 1820 - n and set(range(91, 1820)) <= leads
                else:
                    assert 0 in leads
                w.write(h)
                w.write(a.tobytes())
            assert i == 34 and (not f.read(1))
        res = subprocess.run([str(exe), 'verify', '3', str(inp), str(out)], capture_output=True, check=True)
        assert len(res.stdout.splitlines()) == 34
        print('3 standard orbits. 21 regular and 15 singular cases excluded, including five linear contradictions.')


if __name__ == "__main__":
    check(sys.argv[1])
