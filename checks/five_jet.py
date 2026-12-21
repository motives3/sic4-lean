"""Exact five-ray minor for Walsh labels 0,1,2,3,4 (Sic4.Example).

Reduce sqrt(5), t = sqrt(2+sqrt(5)), D = sqrt(5+sqrt(5)), and i to
11, 10, 4, and 12 in F_29. These specify a place of the coefficient ring:
over Q(sqrt(5)) the radicands for t and D and their ratio have nonsquare
norms -1, 20 and -1/20. The resulting real field does not contain i.
D is invertible at this place. Conjugate the Walsh seeds before reduction.

The 64 entries N[j][r][c] are ordered lexicographically, then come the
four coordinates of L. The jet determinant uses the five anchor rows,
the variable row, and the two border rows, in that order. This is an even
permutation of the Lean order (r, k, A0, A1, s, A2, A3, A4).
"""
from itertools import product

P, T, IM, D = 29, 10, 12, 4
R = range(4)
TERMS = list(product(R, repeat=3))
ANCHORS = range(5)
OUTSIDE = range(5, 16)
MINOR = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17,
         18, 19, 21, 22, 23, 26, 34, 35, 64, 65, 66, 67]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def dot(v, w):
    return sum(x*y for x, y in zip(v, w)) % P


def det(rows):
    a = [list(row) for row in rows]
    n = len(a)
    check(all(len(row) == n for row in a), "nonsquare determinant")
    out = 1
    for j in range(n):
        k = next((k for k in range(j, n) if a[k][j] % P), None)
        if k is None:
            return 0
        if k != j:
            a[j], a[k] = a[k], a[j]
            out = -out
        out = out*a[j][j] % P
        inv = pow(a[j][j], -1, P)
        for k in range(j+1, n):
            t = a[k][j]*inv % P
            if t:
                a[k] = [(x-t*y) % P for x, y in zip(a[k], a[j])]
    return out


def normal(rows):
    return [(-1)**i * det([row[:i]+row[i+1:] for row in rows]) % P for i in R]


def walsh(i, j):
    seed = [[T, 1, 1, 1], [j, T, 1, -j], [j, j, T, -1], [j, 1, -j, T]][i//4]
    a, b = (-1)**((i//2) % 2), (-1)**(i % 2)
    return [t*w*pow(D, -1, P) % P for t, w in zip(seed, [1, a, b, a*b])]


def row(M, x, y):
    return [dot(y, col) for col in zip(*M)] + [dot(r, x) for r in M]


def value(x, y):
    return [x[j]*y[r]*x[c] % P for j, r, c in TERMS]


def jet(x, y, j, r, c):
    # N(x) = x[j] E_rc. The second summand on the left differentiates x[j].
    return [y[r]*(x[j]*(k == c) + x[c]*(k == j)) % P for k in R] + [
        x[j]*x[c]*(k == r) % P for k in R]


def main():
    check(11**2 % P == 5 and T*T % P == 13 and IM**2 % P == P-1
          and D**2 % P == (T*T+3) % P and D % P, "wrong place")
    X = [walsh(i, IM) for i in range(16)]
    Y = [walsh(i, -IM) for i in range(16)]
    A = [[[(5*x[i]*y[j] - (i == j)) % P for j in R] for i in R] for x, y in zip(X, Y)]
    for i, j in product(range(16), repeat=2):
        check(dot(Y[i], X[j])*dot(Y[j], X[i]) % P == (1 if i == j else pow(5, -1, P)),
              "incorrect Walsh overlaps")
    z = normal(Y[:3])
    w = normal(X[3:5] + [z])
    check(any(z) and any(w) and not dot(w, z), "invalid boundary point")
    check(all(not dot(w, row(A[i], z, w)[4:]) for i in ANCHORS), "boundary equation")
    print("boundary", z, w)

    equations = [value(X[i], Y[i]) + [0]*4 for i in OUTSIDE]
    for i in OUTSIDE:
        x, y = X[i], Y[i]
        fixed = [row(A[j], x, y) for j in ANCHORS]

        def jac(r):
            return det(fixed + [r, y+[0]*4, [0]*4+x])

        equations.append([jac(jet(x, y, *c)) for c in TERMS] + [-v % P for v in x])
    equations.extend([value(z, w)+[0]*4, [0]*64+z])
    check(len(equations) == 24 and all(len(r) == 68 for r in equations), "matrix size")
    minor = det([[r[k] for k in MINOR] for r in equations])
    check(minor == 20, "selected minor")
    print("24 by 68 matrix, rank 24, selected determinant", minor, "mod", P)


if __name__ == "__main__":
    main()
