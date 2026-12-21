"""Exclude rho^2 Z - rho + Z^2 = 0 by two norms and calculations in F9."""
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from eleven_frobenius import rho, Z, v, trivs

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

H = rho**2*Z - rho + Z**2


def reduce_z(f):
    # Exchange the first two variables for monic division in Z.
    return (f.compose(Z,rho,v) % H.compose(Z,rho,v)).compose(Z,rho,v)


def norm(f):
    a = reduce_z(f)
    b = a.compose(rho,-rho**2-Z,v)
    h = reduce_z(a*b)
    assert h and h.degrees()[1:] == (0,0)
    return h


def remove_one(f, multiplicity):
    g = reduce_z(f)
    quotient, rem = divmod(g, (v-1)**multiplicity)
    assert not rem and quotient.subs({2:1})
    return quotient


polys = [remove_one(f,m) for f,m in zip(trivs, (5,6,5,5))]
assert [f.degrees()[2] for f in polys] == [8,7,6,5]
a = norm(polys[2].resultant(polys[3], 2))
b = norm(polys[0].resultant(polys[3], 2))
assert a.degrees()[0] == 668 and b.degrees()[0] == 834
quadratic = rho**2 + rho - 1
common = rho**63*(rho-1)**30*(rho+1)**404*quadratic**5
assert a.gcd(b) == common

# rho=0 and rho=1 are forbidden. For rho=-1 the sole root Z=1 gives P=0.
assert H.subs({0:2}) == (Z-1)**2
assert not (1+rho*Z).subs({0:2, 1:1})

# For either quadratic root both Z values belong to the same field.
assert H - (Z+1)*(Z-rho) == Z*quadratic
fp = fmpz_mod_poly_ctx(3)
field = fq_default_ctx(modulus=fp([2,1,1]), var="a")
ring = fq_default_poly_ctx(field)
V = ring.gen()


def specialize(f, r, z):
    out = ring.zero()
    for (i,j,k), c in f.to_dict().items():
        out += ring([int(c)*r**int(i)*z**int(j)]) * V**int(k)
    return out


h = field.gen()
assert h != h**3
for r in (h, h**3):
    assert r**2+r-1 == 0
    for z, expected in ((field(-1), (V-1)**2), (r, ring.one())):
        g = ring.zero()
        for f in polys:
            g = g.gcd(specialize(f,r,z))
        assert g == expected
print("Exceptional locus excluded. Both F9 roots and both Z branches checked.")
