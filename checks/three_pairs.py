"""An exact obstruction to three prescribed pairs at one edge in characteristic three.

Run with Python 3.9 or newer. The polynomial variables range over the algebraic
closure. Only the coefficients use the nine-element field.
"""

from itertools import permutations
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


# Encode a+b*i by a+3*b for residues 0,1,2 with i^2=-1.
def add(x, y):
    return (x % 3 + y % 3) % 3 + 3*((x//3 + y//3) % 3)


def mul(x, y):
    a, b = x % 3, x//3
    c, d = y % 3, y//3
    return (a*c-b*d) % 3 + 3*((a*d+b*c) % 3)


ADD = [[add(x, y) for y in range(9)] for x in range(9)]
MUL = [[mul(x, y) for y in range(9)] for x in range(9)]
INV = [0] + [row.index(1) for row in MUL[1:]]
unit = (0, 0, 0)


class P(dict):
    """Sparse polynomials with exponents in the order r,s,X."""

    def __init__(self, value=0):
        if isinstance(value, int):
            value = {unit: value % 3} if value % 3 else {}
        super().__init__(value)

    def accumulate(self, other, scale=1, shift=unit):
        table = MUL[scale]
        h, k, l = shift
        for (u, v, w), x in other.items():
            pos = h+u, k+v, l+w
            z = ADD[self.get(pos, 0)][table[x]]
            if z:
                self[pos] = z
            else:
                self.pop(pos, None)
        return self

    def __add__(self, other):
        return P(self).accumulate(P(other))

    __radd__ = __add__

    def __sub__(self, other):
        return P(self).accumulate(P(other), 2)

    def __rsub__(self, other):
        return P(other) - self

    def __neg__(self):
        return P() - self

    def __mul__(self, other):
        out = P()
        other = P(other)
        for m, k in self.items():
            out.accumulate(other, k, m)
        return out

    __rmul__ = __mul__

    def coeff(self, n):
        return P({(u,v,0):k for (u,v,w),k in self.items() if w == n})

    def degree(self):
        return max(map(sum, self))


r, s, X = (P({m:1}) for m in ((1,0,0), (0,1,0), (0,0,1)))
i = P({unit:3})
a, b, c, d = i, -i, i-1, -i-1
R, S = r+c*s, s+c*r


def det(B):
    out = P()
    for perm in permutations(range(4)):
        parity = sum(perm[k] > perm[l] for k in range(4) for l in range(k+1, 4))
        term = prod(B[k][perm[k]] for k in range(4))
        out.accumulate(term, 1 + parity % 2)
    return out


def minors(l):
    A, B = 1+a+l-a*l, 1+b+l-b*l
    p, q = -a*l-A*A, -b*l-B*B

    def phi(u, v, t, T):
        h, k = B*v+t*u, T*(q*v-B*t*u)
        return p*h-A*k, A*h+k

    N, D = phi(X, P(1), r, R)
    n, m = phi(N, D, s, S)
    F = n-X*m
    Z = (s*(p-A*X)*(r*X*D-i*R*N)*(A*D+N)
         + r*(p*D-A*N)*(s*N-i*S*X*D)*(A+X))
    assert max(w for _,_,w in F) <= 2 and max(w for _,_,w in Z) <= 4
    rows = [[F.coeff(k), F.coeff(k-1), F.coeff(k-2), Z.coeff(k)] for k in range(5)]
    return F, N, D, [det(rows[:k]+rows[k+1:]) for k in range(5)]


def internal(l, F, N, D):
    A = 1+a+l-a*l
    p = -a*l-A*A
    f0, f1, f2 = (F.coeff(k) for k in range(3))
    n0, n1, d0, d1 = N.coeff(0), N.coeff(1), D.coeff(0), D.coeff(1)
    H = s*(p-A*X)*D
    K = (1-i)*(A+X)*(i*S*X*D-s*N)

    def reduced(poly):
        assert max(w for _,_,w in poly) <= 3
        z0, z1, z2, z3 = (poly.coeff(v) for v in range(4))
        v = f2*f2*z1-f1*f2*z2+(f1*f1-f2*f0)*z3
        w = f2*f2*z0-f0*f2*z2+f1*f0*z3
        assert f2*f2*poly-v*X-w == F*(f2*z2+(f2*X-f1)*z3)
        return v, w

    h, t = reduced(H)
    k, u = reduced(K)

    def norm(a, b):
        return a*a*f0-a*b*f1+b*b*f2

    delta = f1*f1-f0*f2
    W = n1*d1*f0-n0*d1*f1+n0*d0*f2
    ND = norm(d1, d0)
    return (l*l*f2*f2*ND*ND*norm(k, u)
            - l*(h*u-k*t)*f2*delta*W*ND + norm(h, t)*delta*W*W)


def strip(poly):
    """Cancel s and r-k*s. Check each successful division by multiplication."""
    assert poly and all(w == 0 for _,_,w in poly)
    for k in range(9):
        factor = r-P({unit:k})*s
        while True:
            work, out = P(poly), P()
            while work:
                u, v, w = max(work)
                if u == 0:
                    break
                z = work.pop((u, v, w))
                out[u-1, v, w] = z
                work.accumulate({(u-1, v+1, w):z}, k)
            if work:
                break
            assert out*factor == poly
            poly = out
    while all(v > 0 for u,v,w in poly):
        out = P({(u,v-1,w):z for (u,v,w),z in poly.items()})
        assert out*s == poly
        poly = out
    return poly


def check():
    F, N, D, rows = minors(c)
    sixth = internal(c, F, N, D)
    assert [f.degree() for f in rows] == [17,16,15,14,13]
    assert sixth.degree() == 42 and strip(sixth).degree() == 30
    basis = {}
    pending = []

    def store(poly, cancel=False):
        while poly:
            degree = poly.degree()
            while poly:
                pos = max(poly, key=lambda x: (sum(x), x))
                if pos not in basis:
                    break
                poly.accumulate(basis[pos], MUL[2][poly[pos]])
            if not poly:
                return
            if cancel and poly.degree() < degree:
                poly = strip(poly)
                continue
            pivot = max(poly, key=lambda x: (sum(x), x))
            basis[pivot] = P().accumulate(poly, INV[poly[pivot]])
            pending.append(basis[pivot])
            return

    for f in [sixth]+rows:
        store(strip(f))
    cursor = 0
    while unit not in basis and cursor < len(pending):
        f = pending[cursor]
        cursor += 1
        if f.degree() < 30:
            store(f*r, True)
            store(f*s, True)
        u = strip(f)
        if u.degree() < f.degree():
            store(u, True)
    assert basis[unit] == P(1) and len(basis) == 495
    print("Five minors and the internal relation force 1 = 0.")
    print("Pivot rows:", len(basis), "Rows processed:", cursor)


if __name__ == "__main__":
    check()
