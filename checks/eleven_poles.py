"""Coefficient checks for the two poles and the normal form on eleven pairs."""

from sympy import GF
from sympy.polys.rings import ring

ring0, e, ell, q, d, j, z, p, i, Z, C, X0, Y0 = ring(
    "e,l,q,d,j,z,p,i,Z,C,X0,Y0", GF(3)
)
b = e + 1
K = 1 - e
r = K * (ell + d)
w = K * d
t = p - q
a0 = -t*w - e*b*ell  # a-r^3
U = z**3 + b*z + b*r - a0
V = z**3 + e*z + e*r - a0
D = z**4 + p*z**2 + d*z + p*t
R = D*z**3 + j*z
n8 = -j*p


def check(f):
    if not f:
        return
    n = f.degree(q)
    g = sum(f.coeff_wrt(q, j0) * K**(n-j0) for j0 in range(n+1))
    g.strip_zero()
    assert not g, g


# Constant C before assigning the pole determinant zero.
D0 = D + C*z
R0 = R + C*D0 + C*z**4
full = D0**2 * R0
check(full.diff(z) - n8 * D0 * (z**2-t))
assert full.coeff_wrt(z, 12) == C
# Translate coefficients of P and its derivative back from z to T.
check(C - 5*r**3 - (C+r**3))
check(r**3 - q*r + C+d - (C+r**3-ell))
check(-q*r**3 - t*(C+d) - q*(a0-K*p*C+r**3+e*b*ell+C+r**3))
psi = K*p*(C+d)-d
check((D0*(z**2-t)).coeff_wrt(z, 3) - (C+q*r-ell))
check((D0*(z**2-t)).coeff_wrt(z, 1) - q*(C-psi))
check((b*w+psi)*(e+t) - (e*w+psi)*(b+t) - (t*w-psi))
check(psi-t*w-K*p*C)
check(D.compose(z,i) - (i**2-t)*(i**2+t+p) + q*i*(i-w)
      - q*(i**2-t))
check((D**2*R).diff(z) - n8*D*(z**2-t))

# Divide by z-i and evaluate with the normalized moments.
S0 = D*R
mu = [ring0.zero]*8+[ring0.one]
for n in range(9,19):
    mu.append(-sum(mu[n-11+k]*S0.coeff_wrt(z,k) for k in range(11)
                   if n-11+k >= 0) - (t if n == 10 else 0))


def m(f):
    assert f.degree(z) <= 18
    return sum(mu[n]*f.coeff_wrt(z,n) for n in range(8,19))


def pole(f):
    assert f.degree(z) <= 18
    return sum(mu[n]*sum(f.coeff_wrt(z,n+1+k)*t**(k//2)*i**(k%2)
                         for k in range(f.degree(z)-n))
               for n in range(8,19))


# The unshifted power sums and the endpoint identities.
T = z + r
for u in range(8):
    check(m(T**u))
check(m(T**8)-1)
check(m(T**10)-q)
check(m(T**11)+ell)
check(m(T**13)-q*(a0+r**3+e*b*ell))
check(m(U**2*V**2))
check(m(U**4)-b*q)
check(m(V**4)-e*q)
check(m(U**5)+b*ell*m(U**4))
check(m(V**5)-e*ell*m(V**4))
check(m(U**4*V))
check(m(U*V**4))
check(b*m(U**3*V**2)-e**2*ell*m(U**4))
check(e*m(U**2*V**3)+b**2*ell*m(V**4))
check(m(U*V**3)-b*q)
check(m(U**3*V)-e*q)
check(pole(U*V**2)-1)
check(pole(U**2*V)-1)
ax = b**2*ell*V**4 + e*U**2*V**3
ay = e**2*ell*U**4 - b*U**3*V**2
for f0 in (ax, ay, U*ax, V*ay):
    check(m(f0))
px = b*pole(ax)-K*m(V*ax)
py = e*pole(ay)-K*m(U*ay)
sx, sy = px.diff(i), py.diff(i)
check(b*px.compose(i,-w) - e*py.compose(i,-w) - e*b*K*(p-K)**2*(t-w**2))
check(e**2*sx+b**2*sy-e*b*K**2*d*p*(p-K))
check(px.compose(p,K)-b**2*K*ell*(i+w))
check(py.compose(p,K)+e**2*K*ell*(i+w))

# The excluded branch.
check(D.compose(p,K).compose(d,0)-(z**2+b)*(z**2+e))
check((U*V+e*b*ell**2-ell*z**3-z**2*D).compose(p,K).compose(d,0))

# Rescaled identities.
X = K*p
Y = X-1
S = K**2
N = K*w**2
L = w*Z
B = K**3*j
ex = px.compose(i,L-w)
ey = py.compose(i,L-w)
eq1 = S*X*K**2*ell*w*Z - (S-1)*(X-S)**2*((1+Z)*N-Y)
eq2 = S*B+(S**2+1)*X**2+(S**3-S-1)*X+S*(S**3+1)+(S-X)*N+(S-1)*X*N*Z
check((b*ex-e*ey)*K**2-eq1)
check((e**2*ex+b**2*ey)*K-(p-K)*eq2)
# Constant coefficient of the cleared cubic equation, modulo i^2=t.
fp3 = (i+L-w)**3*(i+w)**2*(j-q*t**2-q*t*w*i)
even = sum(fp3.coeff_wrt(i,2*k)*t**k for k in range(4))
check(even-L**3*(j*(t+w**2)-q*t**3)+w*j*(t-w**2)**2)
check(K**5*even-w*(N*Z**3*(B*(Y+N)-Y**3)-B*(Y-N)**2))

# Outer tests.
O = K*(p-K)
jc = O*(e**2*ell*U-b*V**2)-e*b*(e+t)*U*V
jh = O*(b**2*ell*V+e*U**2)+e*b*(b+t)*U*V
check(jc.diff(z)-e**2*b*(z**3-t*z))
check(jh.diff(z)-e*b**2*(z**3-t*z))
z0 = X0-Y0-r
z3 = -e*X0+b*Y0+a0
W = z3**2+p*z0*z3+d*z3+p*t*z0**2
check(W.diff(X0).compose(X0,0).compose(Y0,0)-ell*((e+p)*O+e))
check(W.diff(Y0).compose(X0,0).compose(Y0,0)+ell*((b+p)*O+b))
print("OK: eleven-value normal form, two exclusions and coefficient tests")
