"""Six-point moment obstruction over F_3(r,P). Run with python-flint 0.9.0.

The polynomial vectors used at the end are generated and checked here.
"""

from flint import nmod_mpoly_ctx
from itertools import combinations_with_replacement as cr
from functools import reduce

C = nmod_mpoly_ctx.get(("r", "P"), 3)
rr, pp = C.gens()
one = rr**0
zero = rr * 0


class F:
    """An element of the fraction field of C, reduced by polynomial gcd."""

    __slots__ = ("numer", "denom")

    def __init__(s, a, b=one):
        if isinstance(a, int):
            a = one * (a % 3)
        if not b:
            raise ZeroDivisionError()
        if not a:
            s.numer = zero
            s.denom = one
            return
        if not b.is_one():
            f = a.gcd(b)
            if not f.is_one():
                a = a // f
                b = b // f
            if int(b.leading_coefficient()) == 2:
                a = -a
                b = -b
        s.numer = a
        s.denom = b

    def __neg__(s):
        return F(-s.numer, s.denom)

    def __add__(s, x):
        if not x:
            return s
        if type(x) != F:
            x = F(x)
        if not s:
            return x
        if s.denom == x.denom:
            return F(s.numer + x.numer, s.denom)
        return F(s.numer * x.denom + x.numer * s.denom, s.denom * x.denom)

    def __sub__(s, x):
        return s + (-x)

    def __rsub__(s, x):
        return x + (-s)

    def __mul__(s, x):
        if not x:
            return o
        if not s:
            return s
        if type(x) != F:
            x = F(x)
        return F(s.numer * x.numer, s.denom * x.denom)

    def __truediv__(s, x):
        if type(x) != F:
            x = F(x)
        return F(s.numer * x.denom, s.denom * x.numer)

    def __rtruediv__(s, x):
        return F(x) / s

    def __pow__(s, n):
        return F(s.numer**n, s.denom**n)

    def __bool__(s):
        return bool(s.numer)

    def __repr__(s):
        return "(" + str(s.numer) + ")/(" + str(s.denom) + ")"

    __radd__ = __add__
    __rmul__ = __mul__


o = F(0)
i1 = F(1)
r = F(rr)
P = F(pp)


def lcm(a, b):
    return (a // a.gcd(b)) * b


def clean(row):
    D = reduce(lcm, [e.denom for e in row], one)
    p = [e.numer * (D // e.denom) for e in row]
    g = reduce(lambda a, b: a.gcd(b), p, zero)
    return ([x // g for x in p], g, D) if g else (p, one, D)


# Lowercase d here denotes the squared, rescaled step D of the proof.
j = r**2
a = r - 1
s = 1 + 1 / r
d = (j**2 + j - 1) / j**2
Y = (j**2 + 1) / (j**2 + j - 1)
H = j - j / d
E = j + a
det = -d * P - E * E
# 0=1 1=L 2=p 3=o 4=n 5=q
G = [[o for x in range(6)] for y in range(6)]
G[0][5] = G[5][0] = -s * j
G[4][5] = G[5][4] = -j
G[1][1] = -d
G[2][2] = G[5][5] = P
G[1][2] = G[2][1] = -E
G[3][3] = a / Y
G[4][4] = -a / Y
W = [[o for x in range(6)] for y in range(6)]
W[0][5] = W[5][0] = -1 / (s * j)
W[4][4] = -Y / a
W[3][3] = Y / a
W[1][1] = P / det
W[2][2] = -d / det
W[1][2] = W[2][1] = E / det
W[0][4] = W[4][0] = -W[0][5] * (-j) * W[4][4]
W[0][0] = -W[0][5] * ((-j) * W[0][4] + P * W[0][5])
assert all(
    not (sum(G[k][i] * W[i][l] for i in range(6)) - int(k == l))
    for k in range(6)
    for l in range(6)
)


def opp(m):
    return sum(i in [1, 2, 3] for i in m) % 2


def vec(*args):
    return [i1 * i for i in args]


def sym(a, b):
    return {
        (x, y): a[x] * b[y] + (a[y] * b[x] if x != y else o) for x, y in cr(range(6), 2)
    }


def ssum(*args):
    return {m: sum(a.get(m, o) * v for a, v in args) for m in cr(range(6), 2)}


diag = {(0, 0): i1, (0, 5): s, (1, 2): -i1, (4, 4): Y, (3, 3): -Y}


def anchor(q):
    B = vec(-1 - s * q, q, 1, Y, Y, -1)
    C = vec(-1 - s * q, -q, -1, -Y, Y, -1)
    return ssum((sym(B, C), 1), ({(0, 0): i1}, 1))


M = vec(-s * j / d, j / d, 1, 0, 0, -1)
N = vec(s * j / d, j / d, 1, 0, 0, 1)
L = vec(-1 - s * (H + j), H + j, 1, Y, Y, -1)
R = vec(-1 - s * (H + j), -H - j, -1, -Y, Y, -1)
eqs = [
    diag,
    anchor(H),
    ssum((anchor(H + j), 1), (sym(M, N), d)),
    ssum((sym(M, R), 1), (sym(L, N), 1)),
]
Q = {(x, y): W[x][y] * (1 if x == y else -1) for x, y in cr(range(6), 2)}
Q[0, 0] -= 1
eqs.append(Q)
for _f in eqs:
    assert not sum(c * G[x][y] for (x, y), c in _f.items())


def tr(g):
    """Return a cubic moment name or its known value, using Frobenius."""
    m = tuple(sorted([a for a in g if a]))
    if len(m) <= 2:
        return None, G[tuple(sorted(g))[-2]][tuple(sorted(g))[-1]]
    if m[0] == m[2]:
        return None, G[0][m[0]] ** 3
    return m, o


def linear_system(parity):
    mons = [m for m in cr(range(1, 6), 3) if opp(m) == parity and m[0] != m[2]]
    rows = []
    for q, f in enumerate(eqs):
        for z in range(1, 6):
            if (opp([z]) + (q == 3)) % 2 != parity:
                continue
            row = [o] * (len(mons) + 1)
            for (x, y), coeff in f.items():
                if not coeff:
                    continue
                m, b = tr((x, y, z))
                if m:
                    row[mons.index(m)] += coeff
                else:
                    row[-1] += coeff * b
            rows.append(row)
    return mons, rows


e0 = rr**4 + rr**2 - 1
units = rr * (rr - 1) * (rr + 1) * (rr**4 + 1) * e0 * det.numer


def unit(a, allowed=units):
    assert a
    while not a.is_constant():
        g = a.gcd(allowed)
        assert not g.is_constant(), a
        a = a // g


def solve(parity, free):
    # The minors are computed in the function field. Only their final values
    # and the reduced answer need to specialize at the target parameters.
    names, A = linear_system(parity)
    old = [v[:] for v in A]
    cols = [i for i, n in enumerate(names) if n not in free]
    assert len(cols) == len(A)
    for row in A:
        for x in row:
            unit(x.denom)
    determinant = i1
    for step, j in enumerate(cols):
        idx = next(i for i in range(step, len(A)) if A[i][j])
        A[step], A[idx] = A[idx], A[step]
        scale = A[step][j]
        determinant = determinant * scale
        A[step] = [x / scale for x in A[step]]
        for k, row in enumerate(A):
            if k != step and row[j]:
                A[k] = [x - row[j] * v for x, v in zip(row, A[step])]
    # Row swaps affect only the sign. r^8+e0 P = -r t e0 is nonzero.
    unit(determinant.numer, units * (rr**8 + e0 * pp))
    unit(determinant.denom)
    ans = {v: [o] + [i1 * int(v == y) for y in free] for v in free}
    for i, j in enumerate(cols):
        ans[names[j]] = [-A[i][-1]] + [-A[i][names.index(v)] for v in free]
    for row in ans.values():
        for x in row:
            unit(x.denom)
    for row in old:
        for k in range(len(free) + 1):
            assert not sum(
                (row[g] * ans[m][k] for g, m in enumerate(names)),
                row[-1] if k == 0 else o,
            )
    return ans


def build():
    # Coefficient order is 1, three even mixed moments, two odd ones.
    b0 = solve(0, [(1, 1, 5), (1, 2, 5), (4, 4, 5)])
    b1 = solve(1, [(1, 4, 5), (2, 4, 4)])
    assert len(next(iter(b0.values()))) == 4 and len(next(iter(b1.values()))) == 3

    def abc(k, l, t):
        g = tuple(sorted((k, l, t)))
        m, v = tr(g)
        if not m:
            return [v] + [o] * 5
        if opp(m):
            assert not b1[m][0]
            return [o] * 4 + b1[m][1:]
        return b0[m] + [o, o]

    pairs = list(cr(range(1, 6), 2))
    A = {e: [abc(e[0], e[1], t) for t in range(6)] for e in pairs}
    B = {
        e: [
            [
                sum(
                    W[v][t] * A[e][v][col] for v in range(6) if W[v][t] and A[e][v][col]
                )
                or o
                for col in range(6)
            ]
            for t in range(6)
        ]
        for e in pairs
    }
    lin = list(cr(range(6), 2))

    def pair(e, f):
        out = []
        for i, j0 in lin:
            vec0 = [
                A[e][t][i] * B[f][t][j0] for t in range(6) if A[e][t][i] and B[f][t][j0]
            ]
            if i != j0:
                vec0.extend(
                    A[e][t][j0] * B[f][t][i]
                    for t in range(6)
                    if A[e][t][j0] and B[f][t][i]
                )
            out.append(sum(vec0) or o)
        return out

    rec = {}
    eq = []
    for e, f in cr(pairs, 2):
        k = tuple(sorted(e + f))
        if opp(k):
            continue
        row = pair(e, f)
        if k not in rec:
            rec[k] = row
        else:
            eq.append([x - y for x, y in zip(row, rec[k])])

    li = [(i, j0) for i, j0 in lin if (i >= 4) == (j0 >= 4)]
    assert len(li) == 13
    return [[row[lin.index(t)] for t in li] for row in eq]


def matrix():
    B = []
    for row in build():
        if not any(row):
            continue
        for e in row:
            unit(e.denom)
        v, g, d0 = clean(row)
        assert g.is_constant()
        B.append(v)
    assert len(B) == 28
    return B


# Each list specifies 11 equations, 11 columns and five further equations.
# Polynomial row combinations certify the constant in every specialization,
# including points where a pivot of this elimination vanishes.
cols = [7, 3, 8, 9, 11, 4, 10, 5, 6, 1, 2]
tests = [
    ([0, 1, 3, 27, 5, 2, 6, 8, 26, 11, 13], [4, 10, 12, 17, 21]),
    ([0, 1, 3, 27, 5, 2, 12, 15, 21, 10, 24], [4, 7, 8, 16, 20]),
]


def witnesses(B, base, extra):
    ids = base + extra
    A = [B[k] + [one * int(u == v) for v in range(len(ids))] for u, k in enumerate(ids)]
    for i, c in enumerate(cols):
        v = A[i]
        d = v[c]
        assert d
        for k in range(i + 1, len(A)):
            w = A[k]
            if not w[c]:
                continue
            g = d.gcd(w[c])
            a0 = d // g
            b0 = w[c] // g
            p = [x * a0 - y * b0 for x, y in zip(w, v)]
            h = reduce(lambda x, y: x.gcd(y), p, zero)
            A[k] = [x // h for x in p]
    polys = []
    for row in A[len(base) :]:
        assert row[0] and not any(row[1:13])
        for j in range(13):
            assert sum((u * B[k][j] for k, u in zip(ids, row[13:])), zero) == row[j]
        polys.append(row[0])
    g = reduce(lambda a, b: a.gcd(b), polys)
    unit(g)
    return [f // g for f in polys]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    B = matrix()
    print("Verified both cubic systems and the 28 by 13 quartic matrix.", flush=True)
    g = zero
    for base, extra in tests:
        h = witnesses(B, base, extra)
        for f in h[1:]:
            assert h[0].degrees()[1] > 0 and f.degrees()[1] > 0
            g = g.gcd(h[0].resultant(f, 1))
        print("Cumulative resultant gcd degrees", g.degrees(), flush=True)
    expected = (
        rr**566
        * (rr + 1) ** 50
        * (rr - 1) ** 77
        * (rr**2 - rr - 1) ** 17
        * (rr**2 + rr - 1) ** 29
        * e0**232
    )
    assert g == expected
    print(g.factor())
    assert g.degrees()[1] == 0
    unit(g, rr * (rr**2 - 1) * (rr**4 + 1) * e0)
    print("No full-rank six-point level on the indicated open set.")
