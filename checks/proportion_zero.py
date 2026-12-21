"""Two triples and one further label over the algebraic closure of F3."""

from sympy import symbols, groebner, Poly

X, Y, C, H, z, p, a, h, c = symbols("X Y C H z p a h c")
gens = (C, H, X, Y, z, p)


def reduce_index(poly):
    t = Poly(poly, a, c, h, p, modulus=3)
    return t.rem(Poly(a**3 - a, a, c, h, p, modulus=3))


cross = (1 + h + (1 - p) * a + a**2) * (1 + c + (-1 - p) * a + a**2) + 1
rem = reduce_index(cross)
# Reducing the cross products and the diagonal determines h and c.
rel = groebner(
    [rem.as_expr().expand().coeff(a, i) for i in range(3)] + [h + c - 1 + p**2],
    h,
    c,
    p,
    modulus=3,
    order="lex",
)
ht = p**2 - 1 - p**3 - p
ct = p**2 - 1 + p**3 + p
f = p**6 + p**4 + p**2 - 1
for q in (h - ht, c - ct, f):
    assert rel.reduce(q)[1] == 0
# z,w=z,-z in the first two endpoint slots. The middle term is -XY.
eq = [f, z * H - X * Y - C * z + 1, z * (X + Y) - (1 - z**2)]
for a0, b0, d, e, t in [(1, 1, 1, -1, 0), (ht, ct, 1 - p, -1 - p, p)]:
    w = 1 if t == 0 else -1
    for i in (0, 1, -1):
        left = -1 + z * (a0 + d * i - w * i**2) - X * (t + i) + C * w
        right = -1 + H * w - Y * (t + i) - z * (b0 + e * i - w * i**2)
        eq.append(left * right + 1)
if not __debug__:
    raise SystemExit("Run with assertions enabled.")
basis = groebner(eq, *gens, modulus=3, order="grevlex", method="f5b")
assert [g.as_expr() for g in basis.polys] == [1]
print(
    "Two triple blocks verified. The nine equations for a further label generate (1)."
)
