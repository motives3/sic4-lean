"""Check the rank-two branch via multiplication modulo a monic quartic.
Python with python-flint 0.9.0. No choice of a splitting field is needed.
"""
from itertools import permutations

from flint import nmod_mpoly_ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

ring = nmod_mpoly_ctx.get(("x", "t", "z"), 3)
x, t, z = ring.gens()
one = ring.constant(1)


def multiply_det(f, p):
    """Determinant of multiplication by f modulo p on 1, x, x^2, x^3."""
    cols = []
    for j in range(4):
        r = (x**j*f) % p
        assert r.degrees()[0] < 4
        cols.append([ring.from_dict({(0, b, c): w for (a, b, c), w
                                     in r.to_dict().items() if a == h})
                     for h in range(4)])
    ans = ring.constant(0)
    for perm in permutations(range(4)):
        term = one
        for j, v in enumerate(perm):
            term = term*cols[j][v]*(-1)**sum(w > v for w in perm[:j])
        ans = ans+term
    return ans


def characteristic(a, b, m):
    def P(d):
        return d**4-d**3+m*d+m

    A = 1+a+b-a*b
    L = (x-a)*(x-b)
    # J is the matrix B multiplied by den0.
    den0 = (a-b)*m*P(a)*P(b)
    J = [a**(k+2)*(1-a)*P(b)-b**(k+2)*(1-b)*P(a) for k in range(3)]
    J[2] += (a-b)*P(a)*P(b)
    det = J[0]*J[2]-J[1]**2
    assert den0 and det
    top = A*den0*(1-x**2)*x*(J[2]+J[0]*x**2-2*J[1]*x)-m*L**2*(x**2-x-1)*det
    bot = m*x**2*L*det
    h = multiply_det(bot*z-top, P(x))
    coeff = [ring.from_dict({(0, b, 0): w for (a, b, c), w in h.to_dict().items()
                             if c == i}) for i in range(5)]
    assert h.degrees()[2] == 4 and coeff[4] and not coeff[3]
    return coeff[1], coeff[2]**2-4*coeff[0]*coeff[4], coeff[4]


u, v, h = characteristic(one, -one, t)
assert t*v == -(t-1)**2*h**2
u, v, h = characteristic(one, t, -t**2)
assert t**4*u == h*(-t**9+t**7-t**6-t**4+t**3+t**2-1)
assert t**3*v == h**2*(-t**9-t**8+t**7-t**4-t**3-t**2+t-1)
u, v, h = characteristic(t, -t, -t**2)
assert t**6*u == h*(-t**18+t**16-t**12+t**10+t**8-t**6+t**2-1)
assert t**6*v == h**2*(-t**20+t**18+t**16+t**14-t**12-t**10-t**8+t**6+t**4+t**2-1)
print("All three rank-two parameter families verified.")
