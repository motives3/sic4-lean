"""Verify the two-triple and singleton calculations for rational edge levels.

Use ordered pairs of residues for a + b*i modulo three. The checks
in the remaining parameter use interpolation, not a field restriction.
"""

from itertools import combinations
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


class K:
    """Gaussian integers modulo three."""

    def __init__(self, x=0, y=0):
        if isinstance(x, K):
            self.x, self.y = x.x, x.y
        else:
            self.x, self.y = x % 3, y % 3

    def __bool__(self):
        return bool(self.x or self.y)

    def __eq__(self, t):
        t = K(t)
        return self.x == t.x and self.y == t.y

    def __add__(self, t):
        t = K(t)
        return K(self.x+t.x, self.y+t.y)

    __radd__ = __add__

    def __neg__(self):
        return K(-self.x, -self.y)

    def __sub__(self, t):
        return self + (-t)

    def __rsub__(self, t):
        return (-self) + t

    def __mul__(self, t):
        t = K(t)
        return K(self.x*t.x-self.y*t.y, self.y*t.x+self.x*t.y)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        return prod([self]*n, start=K(1))

    def __truediv__(self, x):
        assert K(x)
        return self*K(x)**7

    def __rtruediv__(self, x):
        return K(x)/self


one, i = K(1), K(0, 1)
a, b, c, d = i, -i, i-1, -i-1
p, p1, q, q1 = d, c, 1-i, 1+i
points = (a, b, c, d, one, -one, 1+i, 1-i)
for x in points:
    assert x**8 == 1
    u, v = (p+1)*x-p, (p1+1)/x-p1
    # Degree at most two after multiplying by x.
    assert 1+u*(1+1/x)+(1+u+x)*v == 0

table = [
    (one, i, -i, -i, -one, one),
    (-i, i, -one, 1-i, 1+i, 1+i),
    (i, -i, -one, c, d, 1-i),
    (-one, -one, -one, c, 1-i, 1-i),
    (one, one, -one, 1-i, c, 1+i),
    (-i, one, i, -one, -one, -one),
]


def check(row, e, f):
    levels = (a, b, c, d, e, f)

    def k(z):
        return z**2/prod(z-l for l in levels if l != z)

    def g(z):
        return (1-e/z)*(1-f/z)

    W = (k(c)*(b-c)/(k(a)*(b-a)))**2
    V = (k(d)*(b-d)/(k(a)*(b-a)))**2
    t = k(a)*(c-a)/(k(b)*(b-c))
    assert k(a)*(d-a)/(k(b)*(b-d)) == -t
    T = t*t
    X, Y = -g(b)*q1/(g(a)*q), g(d)/(g(c)*c*c)
    E = W*V*T*(X-1)**2/X+(Y+1)**2/Y
    assert (W, V, T, X, Y, E) == table[row] and E

    def F(x, y):
        A, B = q*(p+1)*(x-1), q1*(p+1)*(x-1)/x
        return x*y*(c*(1-y)/W+d*(1-1/y)/V+A+T*B)

    # After the indicated clearing the degrees are at most three in y.
    for y in points:
        h = (c*c*y/W-1/V)**2 - c*c*(y+1)**2*(a+T*b)**2/(W*V*T)
        if row in (1, 2):
            assert h == (1-i)*(y-1)*(y+i)
        elif row in (3, 4):
            assert h == (-1-i)*(y-1)*(y-i)
        elif row == 0:
            assert W*V*T == 1
            assert F(-y, y) == y*(y-1)*(y+i)
            assert y*F(-1/y, y) == (1-y)*(i*y+1)
        else:
            assert W*V*T == 1
            assert F(-y, y) == (1+i)*y*(y*y+1)
            assert y*F(-1/y, y) == (1+i)*(y*y+1)



def det(matrix):
    if not matrix:
        return K(1)
    return sum((-1)**j*t*det([row[:j]+row[j+1:] for row in matrix[1:]])
               for j, t in enumerate(matrix[0]))


def singleton_block(A, expected):
    B = i
    doubles = (1+i, 1-i)
    singles = (-A, c, d)

    def g(l):
        return (1-A/l)*(1-B/l)

    def C(x, y):
        return 1+x+y-x*y

    def alpha(l, x):
        return (l/x)**2*prod((x-v)/(l-v) for v in (A, B)+doubles if v != l)

    F = [[(g(x) if x == y else K(0))
          - sum(g(l)*alpha(l, x)*alpha(l, y) for l in doubles)
          for y in singles] for x in singles]
    D = det(F)
    assert D and C(A, B)

    def T(x, y):
        a, b = singles.index(x), singles.index(y)
        return C(A, B)*(-1)**(a+b)*det([r[:a]+r[a+1:]
                                         for j, r in enumerate(F) if j != b])/D

    x, y = -A, -1-A*i
    u, t, v = T(x, x), T(x, y), T(y, y)
    dx, dy = u-(x*x-x-1), v-(y*y-y-1)
    assert (C(A, B), D, u, t, v, dx, dy) == expected
    assert dx*dy == t*t
    # (s+t)^2=t^2 gives s=0 or s=t over any extension.
    delta = [(C(x, y)-s)**2+x*y for s in (K(0), t)]
    assert delta == ([one, i] if A == 1 else [i, -one])
    assert all(any(z*z == disc for z in points) for disc in delta)


def check_singletons():
    singleton_block(one, (-one, c, K(0), one, -one, -one, -one))
    singleton_block(-one, (-i, d, K(0), 1-i, i, one, i))
    print("Both singleton minors and their discriminants verified.")


if __name__ == "__main__":
    check_singletons()
    for row, (e, f) in enumerate(combinations(points[4:], 2)):
        check(row, e, f)
    print("Six choices of the two triple levels. All factorizations verified.")
