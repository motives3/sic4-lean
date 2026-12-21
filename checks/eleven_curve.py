"""Verify the dimension-one bound in the eleven-pair problem.

Run with Python, python-flint and assertions enabled.
Variables in the polynomial ring are rho, Z, g, S, in that order.
"""
from flint import nmod_mpoly_ctx

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

ring = nmod_mpoly_ctx.get(("r", "z", "g", "s"), 3)
r, z, g, s = ring.gens()
P = 1+r*z
Q = z*(r*z-1)-r**2
H = P*Q*s**2 + z*(P**2+Q)*s*g**2 + (r-1)*z*Q*g

# X=x/d, Y=y/d, tau=t/d, A=a/b, B=B1/B0 and N=N1/N0.
d, t = g-1, s-1
x, y = g*s-1, g*t
a, b = t**3*(1-r), s*x*d
B1, B0 = y**2*z*P, d**2*Q
N1, N0 = y, d*P
theta1 = N1*a*((N1-y*P)*b**3+N1*a**3)
theta0 = N0**2*b**4

# Multiply the two outer equations by d^6 theta0 B0^2 and
# d^3 theta0 B0^2, respectively.
F1 = (-s*x**3*t**4*N1**2*a**4*B0**2
      + B1**2*d**4*(t**2*y*theta1 - s**2*x*t**2*theta0
                     - x*y*N1*a**2*N0*b**2))
F2 = (-s**2*t**3*(t+d)**3*N1**2*a**4*B0**2
      + B1**2*d*(t**2*x*theta1 - s*x*(s**2*t+y)*theta0))

# Remove only factors proved nonzero.
h = a*((1-P)*b**3+a**3)
C1 = (-s*x**3*Q**2*a**4
      + g**2*z**2*P**2*(t**3*g**3*h - s**2*x*d**2*P**2*b**4
                         - x*g**2*a**2*d*P*b**2))
C2 = (-s**2*(t+d)**3*d**3*Q**2*a**4
      + g**2*z**2*P**2*x*(t**3*g**2*h - s*(s**2+g)*d**2*P**2*b**4))
assert F1 == g**2*d**4*t**6*C1
assert F2 == g**2*d*t**5*C2
assert H.degrees()[3] == 2
assert C1.degrees() == (8,6,13,16)
assert C2.degrees() == (8,6,14,17)

# Eliminate only S. The roots in the two resultant tests need not coincide.
U = C1.resultant(H,3)
V = C2.resultant(H,3)
assert U.degrees() == (64,60,40,0)
assert V.degrees() == (67,63,41,0)
common = U.gcd(V)
expected = g*z*Q*(r-1)**4
assert common == expected or common == -expected
print("Resultant degrees:", U.degrees()[:3], V.degrees()[:3])
print("GCD up to a unit:", common)
