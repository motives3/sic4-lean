"""Elimination for the independent-difference branch in characteristic three.

Python 3 with python-flint 0.9.0. All resultants are over F3.
The last step is the Euclidean algorithm in F9[m], with m unrestricted.
"""
from itertools import combinations
from flint import nmod_mpoly_ctx
from edge_field import K as Field9

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

ring = nmod_mpoly_ctx.get(("x", "u", "v", "m", "z"), 3)
x, u, v, m, z = ring.gens()


def coeff(f, j, power):
    return ring.from_dict({a[:j]+(0,)+a[j+1:]: b
                           for a, b in f.to_dict().items() if a[j] == power})


def bracket(f, h):
    return f.derivative(4)*h - f*h.derivative(4)


def monic(f):
    return f if f.is_zero() else f*int(f.leading_coefficient())  # inverse in F3


P = x**4 - x**3 + m*x + m
L = x*x - u*x + v
A = 1+u-v
# Product of the two evaluations of a polynomial on roots of L.
def pair_product(f):
    r = f % L
    a, b = coeff(r, 0, 0), coeff(r, 0, 1)
    return a*a + a*b*u + b*b*v


D0 = pair_product(P)
# Recurrence for the scaled moments: check uniqueness first.
c, h = [ring.constant(1), ring.constant(0)], [ring.constant(0), ring.constant(1)]
for row in (c, h):
    for j in range(4):
        row.append(u*row[-1] - v*row[-2])


def recurrence(row, j):
    return row[j+4]-row[j+3]+m*(row[j+1]+row[j])


assert recurrence(c, 0)*recurrence(h, 1)-recurrence(h, 0)*recurrence(c, 1) == D0
B0 = -m*u**2-m*u*v+m*u-m*v-u*v**2+v**3+v**2
B1 = -m*u**3-m*u**2*v+m*u**2+m*v**2-m*v
B = [B0, B1]
for rhs in (1, 0, 0, -m):
    B.append(u*B[-1]-v*B[-2]+D0*rhs)
assert not recurrence(B, 0) and not recurrence(B, 1)
N = -m*(u*u+u*v-u+v)
assert B[0]*B[2]-B[1]**2 == D0*N

W = x*x*(x-1)+z*L
K = x*x*B[0]+x*B[1]+B[2]-N*L
g = A*x**3 + L*(x**3-x*x-x)-A*x*x*(x*x-1)
rem = (A*W*K*(1+x)+N*g*L) % P
assert rem.degrees()[0] < 4
E = [coeff(rem, 0, j) for j in range(4)]
Z = A*(1-x**2)*(m+x**2)*z + m*(1-x-x**2)**2

# Check the divided difference identity at x=b modulo L.
n, d = x+1, x-1
Pe = n**4-n**3*d+m*n*d**3+m*d**4
We = d*(n*n*(n-d)+z*d*(n*n-u*n*d+v*d*d))
Ab = 1-x-x*x
numer = (1-x*x)*(m+x*x)*(We*P-W*Pe) - x**4*(1-x)**2*Ab*Pe
assert (numer - Ab*P*d*d*Z) % L == 0
assert (Z % L).degrees()[0] < 2
p, q = (coeff(Z % L, 0, j) for j in (0, 1))
assert all(e.degrees()[4] <= 1 for e in [p, q]+E)
cond = bracket(p, q)//(m*A)
assert m*A*cond == bracket(p, q) and cond.degrees()[3] == 1
c0, c1 = coeff(cond, 3, 0), coeff(cond, 3, 1)
assert monic(c0.resultant(c1, 1)) == (v*v+1)*(v+1)**7
assert monic(c0.resultant(c1, 2)) == (u*u-u-1)*u**3*(u+1)**4


def substitute(f):
    n = f.degrees()[3]
    b = sum(coeff(f, 3, j)*(-c0)**j*c1**(n-j) for j in range(n+1))
    w = A*(u*u+u*v-u+v)*c0
    assert (b//w)*w == b
    return b//w


r1, r2, r3, r4 = map(substitute, (bracket(p, E[2]), bracket(q, E[3]),
                                  bracket(E[1], E[2]), bracket(E[0], E[1])))
assert monic(r1.resultant(r2, 1).gcd(r1.resultant(r3, 1))) == v**10*(v*v+1)**11*(v+1)**37
assert monic(r1.resultant(r2, 2).gcd(r1.resultant(r4, 2))) == (u-1)**4*(u*u-u-1)**10*u**19*(u+1)**26
print("Both exceptional and regular resultant bounds verified.")

exclude = (m*(m+1)*A*(v-u*u)*v*N*D0*(1+u+v)*(1-u+v)
           *(v*v+(u*u+v)*m+m*m))
equations = [cond]+[bracket(f, g) for f, g in combinations([p, q]+E, 2)]


def normalize(row):
    while row and not row[-1]:
        row.pop()
    return [t/row[-1] for t in row] if row else []


def fiber(f, s, t):
    row = [Field9(0)]*(f.degrees()[3]+1)
    for (a, b, c, d, e), w in f.to_dict().items():
        assert a == e == 0
        row[d] += int(w)*s**int(b)*t**int(c)
    return normalize(row)


def divmod9(f, g):
    assert g and g[-1] == 1
    r = f.copy()
    d = [Field9(0)]*max(len(f)-len(g)+1, 0)
    while len(r) >= len(g):
        a, t = len(r)-len(g), r[-1]
        d[a] = t
        for j, b in enumerate(g):
            r[a+j] -= t*b
        while r and not r[-1]:
            r.pop()
    return normalize(d), normalize(r)


def gcd(f, g):
    while g:
        f, g = g, divmod9(f, g)[1]
    return f


i = Field9(0, 1)
count = 0
for s in (Field9(0), Field9(1), Field9(-1), i-1, -i-1):
    for t in (Field9(-1), i, -i):
        ex = fiber(exclude, s, t)
        if not ex:
            continue
        count += 1
        g0 = []
        for f in equations:
            g0 = gcd(g0, fiber(f, s, t))
        assert g0
        while len(g0) > 1:
            common = gcd(g0, ex)
            assert len(common) > 1
            g0, rest = divmod9(g0, common)
            assert not rest
        assert g0 == [Field9(1)]
print(f"15 fibers covered, including {count} univariate gcd checks over F9.")
