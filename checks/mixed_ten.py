"""Symbolic identities in the ten-active-point residual argument."""
from sympy import Poly, expand, symbols

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def zero(z):
    p=expand(z)
    assert not p or Poly(p,*sorted(p.free_symbols,key=str),modulus=3).is_zero


def verify():
    t,rho,q,r,b,c,B,D,eta,z=symbols('t rho q r b c B D eta z')
    # Nodal parameter and residual function.
    U=D*rho*t**2*(1-t)
    V=D*t*(1-t)**2
    zero(U**3+rho**3*V**3-(D*rho**2)*U*V)
    zero((0-q)*(1-q)-q*(q-1))
    zero((1-q)*(-q)-q*(q-1))
    # Infinity case, b = -rho^2*c, gamma=-rho*B, d=c/rho.
    zero(B**2*(-rho**2*c)+(-rho*B)**2*c-D*(-B*rho**3*c+B*c)+D*B*(1-rho**3)*c)
    # Normalize each non-affine coefficient to one and clear b, c.
    zero(rho**3*c*D*eta**3 - (rho*eta)**3*D*c)
    zero(D*rho**6*eta**3*b+(-rho**2*eta)**3*D*b)
    # Tangent identities after division by dv.
    zero(1+r**2*z-r**2*(z-r)-(1+r)**3)
    profiles={(a,b,c) for a in range(11) for b in range(11) for c in range(11)
              if a+b+c==10 and a+2*b+4*c==15}
    assert profiles=={(5,5,0),(7,2,1)}


if __name__=="__main__":
    verify()
    print("Profiles, nodal parameter, residue factors and characteristic-three signs passed.")
