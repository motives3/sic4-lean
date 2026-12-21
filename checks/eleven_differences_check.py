"""Exact coefficient checks for the four double-fiber equations in characteristic 3.

Requires python-flint and assertions enabled. All fractions use rational
functions in independent indeterminates. No finite-field sample is used.
"""
from flint import nmod_mpoly_ctx
from eleven_differences import (rows, rank_rows, determinant, polynomial_ring,
                                rank_condition)

ring = nmod_mpoly_ctx.get(("K", "w", "i", "rho", "A", "se", "sb", "h", "g"), 3)
one = ring.constant(1)


class F:
    """Fraction field of ring, with nonzero denominator checked on construction."""
    def __init__(self, n, d=one):
        if isinstance(n, int):
            n = one*n
        assert d
        common = n.gcd(d)
        self.n, self.d = n//common, d//common

    @staticmethod
    def cast(v):
        return v if isinstance(v, F) else F(v)

    def __add__(self, v):
        v = F.cast(v)
        return F(self.n*v.d+v.n*self.d, self.d*v.d)

    __radd__ = __add__

    def __neg__(self):
        return F(-self.n, self.d)

    def __sub__(self, v):
        return self+(-v)

    def __rsub__(self, v):
        return v+(-self)

    def __mul__(self, v):
        v = F.cast(v)
        return F(self.n*v.n, self.d*v.d)

    __rmul__ = __mul__

    def __truediv__(self, v):
        v = F.cast(v)
        return F(self.n*v.d, self.d*v.n)

    def __rtruediv__(self, v):
        return F.cast(v)/self

    def __pow__(self, r):
        assert r >= 0
        return F(self.n**r, self.d**r)

    def __eq__(self, v):
        return not (self-v).n


def add(a, b):
    return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))]


def scale(a, c):
    return [c*p for p in a]


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, p in enumerate(a):
        for j, q in enumerate(b):
            out[i+j] = out[i+j]+p*q
    return out


def evaluate(a, r):
    return sum(c*r**i for i, c in enumerate(a))


def divide_linear(a, r):
    out = [0]*(len(a)-1)
    c = 0
    for i in range(len(a)-1, 0, -1):
        c = c*r+a[i]
        out[i-1] = c
    return out


def rem(a, monic):
    work = list(a)
    for i in range(len(a)-len(monic), -1, -1):
        v = work.pop()
        for j, c in enumerate(monic[:-1]):
            work[i+j] = work[i+j]-v*c
    return work


def dot(a, b):
    return sum(p*q for p, q in zip(a, b))


def check():
    K, w, i, rho, A, se, sb, h, g = map(F, ring.gens())
    q, e, b = 1/K, 1-K, -1-K
    N, t = K*w**2, i**2
    p, d = t+q, q*w
    ell = A*w/K
    S, X, Y = K**2, K*p, K*t
    Z = (t/w**2-1)/rho
    L = w*Z
    Q = Z*(rho*Z-1)-rho**2
    j = Y**2*Z*(1+rho*Z)/Q/K**3
    r, a0 = w+K*ell, -t*w-e*b*ell
    D = [p*t, d, p, 0, 1]
    R = add([0, j], [0, 0, 0]+D)
    U, V = [b*r-a0, b, 0, 1], [e*r-a0, e, 0, 1]
    # At infinity, [1/(s-z)] = (s²-t)/(D(s)R(s)).
    denrev = mul(D, R)[::-1]
    powers = [0]*8
    for n in range(8, 13):
        v = {8:1, 10:-t}.get(n, 0)
        powers.append(v-sum(denrev[j]*powers[n-j] for j in range(1, min(n+1, len(denrev)))))
    poles = []
    phiD = []
    for z in [i, -i]:
        residue = -(1+(L-w)/z)
        Dz = evaluate(D, z)
        weight = z/(Dz*evaluate(R, z))
        poles.append((z, residue, weight))
        phiD = add(phiD, scale(divide_linear(D, z), -residue/Dz))

    def moment(j, a):
        """Return [phi**j a] for a polynomial in increasing powers of z."""
        if j == 0:
            assert len(a) <= len(powers)
            return dot(a, powers)
        if j == 1:
            return sum(c*moment(0, divide_linear(a, z)) for z, c, H in poles)
        if j == 2:
            assert len(a) <= 7
            return sum(c**2*H*evaluate(a, z) for z, c, H in poles)
        assert j == 3 and len(a) <= 4
        return sum(c**3*H*evaluate(divide_linear(a, z), z) for z, c, H in poles)

    # Means are phi minus (K/b)V, phi minus (K/e)U.
    x0, y0 = scale(V, -K/b), scale(U, -K/e)
    xD, yD = add(phiD, x0), add(phiD, y0)

    def full(a, *factors):
        """Expand [a product(phi + polynomial)] by powers of phi."""
        polys = [a]
        for poly in factors:
            polys = [add(mul(c, poly), polys[k-1] if k else []) for k, c in enumerate(polys)]+[polys[-1]]
        return sum(moment(j, c) for j, c in enumerate(polys))

    M0 = moment(2, [1])
    M1 = moment(2, [0, 1])
    h0 = -S**2*Q/(rho**2*(rho-Z-1)*Y**2)
    assert M0/h0 == -K*(rho+1)/Y
    assert M1/h0 == 1/w
    assert moment(2, D)/h0 == (rho-1)/K
    assert moment(3, [0, 1])/h0 == K*(rho-Z-1)/Y
    g0 = K*h0*g
    moments = [M0, M1, t*M0, t*M1]

    def functional(s, gamma):
        data = add(moments, [-gamma, gamma*r, h0*s, -gamma*a0])
        def apply(a):
            return dot(data, rem(a, D))
        return apply, data

    u, du = functional(se, 0)
    v, dv = functional(sb, 0)
    a, da = functional(h, g0)
    UV = mul(U, V)
    orig = rows(K, N, X, Z, rho, A)
    val = [dot(row, [se, sb, h, g, 1]) for row in orig]
    assert val[0] == Q*e*b*S/h0*(a(UV)-full(UV, x0, y0))
    for j, c, f, other, x, y, xx, yy, sq in [(1, e, b, V, x0, y0, xD, yD, u), (3, b, e, U, y0, x0, yD, xD, v)]:
        other2 = mul(other, other)
        quad = sq(other2)-full(other2, x, x)
        cubic = sq(mul(yy, other))-a(mul(xx, other))-full(other, x, x, y)
        assert val[j] == Q*f**2*S/h0*quad
        assert val[j+1] == e*b*rho*Y*K/h0*(cubic-K/c*quad)

    # The polynomial interpolating D'(z) times each weight vector.
    def interp(data):
        out = [0]*4
        for i in range(1, 5):
            for j in range(i):
                out[i-1-j] = out[i-1-j]+D[i]*data[j]
        return [v*w**i*N*Y/(h0*w) for i, v in enumerate(out)]

    u0, v0, a0 = map(interp, [du, dv, da])
    disc = add(mul(u0, v0), scale(mul(a0, a0), -1))
    direct = rem(disc, [c*w**i/w**4 for i, c in enumerate(D)])
    column = [se+sb+h, g, se*sb-h**2, h*g, g**2]
    assert len(direct) == 4
    for row, expected in zip(rank_rows(K, N, X, Z, rho, A), direct):
        assert dot(row, column) == N**6*expected
    # Compare the direct determinant with the signed-minor expansion.
    args = polynomial_ring().gens()
    K1, N1, X1, _, _, _ = args
    mixed = rows(*args)[0]
    zero = 0*K1
    last = [zero, mixed[4], zero, mixed[2], mixed[3]]
    raw = determinant(rank_rows(*args)+[last])
    assert raw == N1**30*(X1-1)**7*rank_condition(*args)
    print("All five marked rows and four rank rows verified symbolically over F3.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check()
