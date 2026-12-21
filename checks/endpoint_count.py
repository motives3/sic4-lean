"""Verify the marked contractions and the nine-, ten- and eleven-pair eliminations."""
from itertools import product

import sympy as sp

t, j, d, l, K, p, r, u0, v0, s, w, z = sp.symbols("t j d l K p r u0 v0 s w z")
symbols = (t, j, d, l, K, p, r, u0, v0, s, w, z)


def md(f):
    return sp.Poly(f, *symbols, modulus=3).as_expr()


def zero(f):
    value = md(f)
    if value != 0:
        raise AssertionError(value)


# Reconstruct the lower-block contractions from the two cubic tables.
T = {(1, 3, 3): -1, (2, 2, 3): -1}
U = {(1, 1, 3): 1, (1, 2, 2): 1, (1, 1, 2): -w}


def terms(i, k):
    return [(a, b, T.get(tuple(sorted((a, b, k))), 0),
             U.get(tuple(sorted((a, b, i))), 0))
            for a, b in product((1, 2, 3), repeat=2)]


for i, k, row, col in [(3, 1, {(3, 3, 3): -1}, {(1, 1, 1): 1}),
                        (3, 2, {(2, 3, 3): 1}, {(1, 1, 2): 1}),
                        (2, 1, {(2, 3, 3): -1}, {(1, 1, 1): -w, (1, 1, 2): -1})]:
    B, A = {}, {}
    for a0, b0, t0, u1 in terms(i, k):
        for slots, val, target in [((a0, b0, i), t0, B), ((a0, b0, k), u1, A)]:
            key = tuple(sorted(slots))
            target[key] = target.get(key, 0) + val
    for actual, expected in ((B, row), (A, col)):
        for key in actual.keys() | expected.keys():
            zero(actual.get(key, 0) - expected.get(key, 0))

# At ten pairs the three pole derivatives force a unique joint value.
ur, vr = u0 + s*z + d*z**3, v0 + s*z + l*z**3
for test, value in ((ur*vr, u0+v0), (ur-vr**2, 1+v0), (vr+ur**2, 1-u0)):
    zero(sp.diff(test, z).subs(z, 0) - s*value)
zero((u0 + v0) - (1 + v0) - (u0 - 1))

# Eleven values, e=1. Generate moments from P'/P directly.
D = t**4 + l*t + d
R = D*(t**3+p) + j*t
P = md(D**2*R)
zero(sp.diff(P, t) - j*d*D)
zero(P.coeff(t, 12) - p)
moments = []
for m in range(22):
    value = D.coeff(t, 14-m) if 10 <= m <= 14 else 0
    for off in range(1, min(m, 15) + 1):
        value -= P.coeff(t, 15-off)*moments[m-off]
    moments.append(md(value))


def mean(f):
    return md(sum(c*moments[q[0]] for q, c in sp.Poly(f, t).terms()))


a = l-K-p
U, V = t**3-t-a, -(t**3+t-a)
for power in [0, 1, 2, 3, 5]:
    for q in [0, 1, 2, 3, 4, 6]:
        zero(moments[power+q])
zero(mean(t**6*U*V))
zero(mean(t**15*U*V) + p*d)
zero(mean(t**6*(K*U-V**2))-1)
moments = [m.subs(p, 0) for m in moments]
U, V = U.subs(p, 0), V.subs(p, 0)
zero(mean(t**15*(K*U-V**2)) - j*l + l**3)
for f, rhs in [(U*V**2, (0, 1, 0, 1, d-1)), (U**2*V, (0, -1, 0, 1, 1-d))]:
    for power, val in zip((0, 1, 2, 3, 5), rhs):
        zero(mean(t**power*f)-val)
X = t**5 + r*t**2 + (1-d)*t
B = K*d*(l-r) + (d+1)*(l**2-l*r-j)
for f, adj, sign in ((K*V**4 + U**2*V**3, U, 1), (K*U**4 - V**2*U**3, V, -1)):
    zero(mean(f))
    zero(mean(f*adj))
    zero(mean(f*X)-B-sign*(d+1)**2)
zero(B.subs(d, -1) + K*(l-r))
zero((r**3-l**3+j*l).subs(r, l) - j*l)
Z = t**6-t**2
zero(Z*(Z+j) - t*D.subs({l: 0, d: -1})*R.subs({l: 0, d: -1, p: 0}))
zero(U+V-t)
zero(V-U-(t**3-l+K))
zero(U*V-(t**2-(t**3-l+K)**2))

# At nine pairs the coefficient of degree five distinguishes the odd parts.
q, a0, c0 = sp.symbols("q a0 c0")
symbols += (q, a0, c0)
Q = t**6 + q*t**4 + c0*t**3 + q*(c0-r)*t - a0**2-c0*a0
S = t**3 + q*t + r
zero(sp.rem(Q, S, t) - (a0+r)*(r-c0-a0))
zero(sp.rem(t**9, Q, t).expand().coeff(t, 5)-q**2)
zero(sp.rem(t**7, Q, t).expand().coeff(t, 5)+q)
e = w
b = e+1
zero((q**2-q-e + e**2*b*q**2).subs(q, 1/(1-e)).cancel().as_numer_denom()[0])
zero((q**2+q+b - e*b**2*q**2).subs(q, 1/(1-e)).cancel().as_numer_denom()[0])
print("OK: marked contractions, nine and ten pairs, and the eleven-pair boundary.")
