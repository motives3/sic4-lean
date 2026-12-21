"""Exact residual-polynomial certificate for the 443111 edge profile.

Check the exceptional orbit and the irreducible cubic over the base field.
The level occupied by three labels is left as a polynomial indeterminate.
"""

from functools import reduce

import numpy as np

from field81 import k, power

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def add(*a):
    return reduce(lambda x, y: k.add[x, y], a, 0)


def mul(*a):
    return reduce(lambda x, y: k.mul[x, y], a, 1)


inv, neg = k.inv, k.neg
all_elements = np.arange(81)
phi = mul(add(all_elements, 1), inv[add(all_elements, 2)])
level_product = mul(power(all_elements, 3), power(inv[phi], 2))
roots = set(all_elements[(all_elements > 2) & (all_elements != phi)
                         & (level_product == level_product[phi])])
a, b, s = 31, 77, 41
orbit = {int(power(t, 3**j)) for t in (a, b) for j in range(4)}
assert len(orbit) == 8 and orbit == roots
assert phi[a] == b and phi[b] == a and level_product[a] == level_product[b] == s

# X^3 - b1 X^2 + b2 X + b0 is P_5 / ((X-a)(X-b)).
b0 = mul(neg[s], inv[mul(a, b)])
b1 = neg[add(1, a, b)]
b2 = add(1, neg[mul(a, b)], neg[mul(add(a, b), b1)])
assert not np.any(add(power(all_elements, 3), mul(neg[b1], power(all_elements, 2)),
                      mul(b2, all_elements), b0) == 0)


class E:
    """Elements of the resulting cubic extension in ascending basis order."""

    def __init__(self, x=0):
        self.c = x.c if isinstance(x, E) else (x if isinstance(x, tuple) else (x, 0, 0))

    def __add__(self, y):
        return E(tuple(add(x, t) for x, t in zip(self.c, E(y).c)))

    __radd__ = __add__

    def __neg__(self):
        return E(tuple(neg[x] for x in self.c))

    def __sub__(self, y):
        return self + -E(y)

    def __rsub__(self, y):
        return E(y) + -self

    def __mul__(self, y):
        r = [0] * 5
        for i, x in enumerate(self.c):
            for j, t in enumerate(E(y).c):
                r[i+j] = add(r[i+j], mul(x, t))
        for i in [4, 3]:
            for j, t in enumerate([neg[b0], neg[b2], b1]):
                r[i-3+j] = add(r[i-3+j], mul(r[i], t))
        return E(tuple(r[:3]))

    __rmul__ = __mul__

    def __pow__(self, n):
        if n == 0:
            return E(1)
        if n < 0:
            assert self != 0
            return self ** (n % (3**12 - 1))
        u = self ** (n // 2)
        return u * u * (self if n % 2 else 1)

    def __eq__(self, y):
        return self.c == E(y).c


x = E((0, 1, 0))
y = x**81
z = y**81
assert x != y and x == z**81
for t in (x, y, z):
    assert t**3 * (t - 1)**2 == E(s) * (t + 1)**2


def values(r):
    t = [x, y, z]
    c = [(u-a) * (u-b) * (u-r) * u**(-2) for u in t]
    f = [(u*u - u - 1) * v*v for u, v in zip(t, c)]
    out = []
    for i in range(3):
        j = (i+1) % 3
        ell = (i+2) % 3
        offset = 1 + t[i] + t[j] - t[i]*t[j]
        out.append((offset*c[i]*c[j] + f[i] + f[j] - f[ell])**2
                   + t[i]*t[j]*(c[i]*c[j])**2)
    return out[0]-out[1], out[1]-out[2]


def product(p, q):
    r = [E() for _ in range(len(p) + len(q) - 1)]
    for i, t in enumerate(p):
        for j, u in enumerate(q):
            r[i+j] += t*u
    return r


def interpolate(y):
    # The five field elements encoded by 0 to 4 are distinct.
    result = [E() for _ in y]
    for i, v in enumerate(y):
        f = [v]
        for j in range(len(y)):
            if i != j:
                invd = (E(i) - j)**-1
                f = product(f, [-E(j)*invd, invd])
        result = [a+b for a, b in zip(result, f)]
    return result


def norm(p):
    while p and p[-1] == 0:
        p = p[:-1]
    return [t * p[-1]**-1 for t in p]


def gcd(p, q):
    p, q = norm(p), norm(q)
    while q:
        while len(p) >= len(q):
            shifted = [E()] * (len(p) - len(q)) + q
            p = norm([a-b*p[-1] for a, b in zip(p, shifted)])
        p, q = q, p
    return p


f, g = map(interpolate, zip(*(values(E(i)) for i in range(5))))
assert gcd(f, g) == [E(1)]
print("Eight ordered exceptional pairs in one orbit. Singleton differences have gcd 1.")
