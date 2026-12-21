"""Check the normalization of the three-point level over F3 with SymPy."""

import sympy as sp

t, b, d, U, l, C, i, W, X, Y, h, c, P, Q, L = sp.symbols(
    "t b d U l C i W X Y h c P Q L"
)
v = (t, b, d, U, l, C, i, W, X, Y, h, c, P, Q, L)


def test(expr):
    num, den = sp.cancel(expr).as_numer_denom()
    assert not sp.Poly(den, *v, modulus=3).is_zero
    y = sp.Poly(num, *v, modulus=3)
    assert y.is_zero, y


eta = t / b
j = t * eta
u_i = U + d * i
v_i = u_i - t
c_i = C + (-j / d - l) * i - eta * i**2
h_i = h + l * i + eta * i**2
Gdiff = u_i * (h_i.subs(i, i + 1) - h_i) + c_i * d
test(Gdiff - U * (l + eta) - d * C - eta * (d - U - t) * i - d * eta * i**2)
H = eta - t * j / d**2
special = {U: -t, C: -H, h: H, l: j / d}
u1, v1, c1, h1 = [f.subs(special) for f in (u_i, v_i, c_i, h_i)]
diag = u1 * h1 + c1 * v1
test(diag - t * H)
test(1 + Gdiff.subs(special) - (1 - j - d * eta + d * eta * (i + i**2)))
for r in [-1, 0, 1]:
    polynomial = 1 + u1 * (h1.subs(i, i + r) - h1) + c1 * d * r
    if r:
        opposite = (
            1 + u1.subs(i, i + r) * (h1 - h1.subs(i, i + r)) - c1.subs(i, i + r) * d * r
        )
        test(polynomial + opposite - 2 - j)
        for t0 in [-1, 0, 1]:
            test((polynomial * opposite).subs(i, t0) - ((1 - j) ** 2 - d**2 * eta**2))
test((1 - j) ** 2 + 1 - (j * j + j - 1))
test((-1 - t * H) * d**2 * eta**2 - ((-1 - j) * d**2 * eta**2 + j**3))
test((-1 - j) * (j * j + j - 1) + j**3 - (j**2 + 1))

# Cubic contractions used in comparing the two possible triples.
# Variables P,Q,L implement the two middle shears and the outer shear.
a = sp.symbols("a1 a2 a3")
z = sp.symbols("z1 z2 z3")
s = a[0] - z[2]
w = z[0] + a[2] + P * (z[1] - Q * z[2]) + Q * a[1] + L * (z[2] - a[0])
x = a[1] - P * a[0]
y = z[1] - Q * z[2]


def third(f):
    m0 = sp.Poly(f.expand(), a + z)
    return (
        -m0.coeff_monomial(a[0] * a[2] ** 2)
        - m0.coeff_monomial(a[1] ** 2 * a[2])
        + m0.coeff_monomial(z[0] ** 2 * z[2])
        + m0.coeff_monomial(z[0] * z[1] ** 2)
        - W * m0.coeff_monomial(z[0] ** 2 * z[1])
    )


for f in (x * a[0], y * a[0], x**2, y**2, x * y):
    test(third(s * f))
test(third(s * w**2) - 1)
print("OK: triple entries, diagonal, Gram products and shifted cubic signs over F3")
