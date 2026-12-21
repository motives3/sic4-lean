"""Reduction of the outer moments and the dimension bound over F3."""

from sympy import GF
from sympy.polys.rings import ring

R, e, ell, q, d, j, z, p, k0 = ring("e,l,q,d,j,z,p,k", GF(3))
b = e + 1
K = 1-e
t = p-q
r = K*(ell+d)
a0 = -t*d*K-e*b*ell
U = z**3+b*z+b*r-a0
V = z**3+e*z+e*r-a0
omega = K*(p-K)
jc = omega*(e**2*ell*U-b*V**2)-e*b*(e+t)*U*V
jh = omega*(b**2*ell*V+e*U**2)+e*b*(b+t)*U*V
W = z**6+p*z**4+d*z**3+p*t*z**2


def outer(poly, lam, slot, other, sign):
    # Output p j^2/(slot*l)^2 times the left minus right side in the outer moment equation.
    Q = p*poly-lam*W
    out = lam*sign*slot*ell**4*((other+p)*omega+other)**3
    out += j**2*sign*slot*ell*(Q.coeff_wrt(z, 3)+Q.coeff_wrt(z, 6)*r**3)
    return out+j**2*p*other**2*(slot+t)


C = outer(jc, e**2*b, e, b, -1)
H = outer(jh, e*b**2, b, e, 1)
R1, k, S, X, N, A, B, Z = ring("k,s,x,n,a,b,z", GF(3))


def scale(poly):
    # Substitute e=1-K, q=1/K, d=w/K, p=X/K, l=A*w/K,
    # j=B/K^3 and w^2=N/K, then multiply by K^11.
    value = R1.zero
    for (ee,ll,qq,dd,jj,zz,pp,kk), coeff in poly.compose(e,1-k0).items():
        assert ee == zz == 0 and (dd+ll)%2 == 0
        nn = (dd+ll)//2
        value += coeff*k**(kk+36-qq-pp-3*jj-3*nn)*N**nn*X**pp*A**ll*B**jj
    value.strip_zero()
    assert not value % k**25
    return value // k**25


def fold(poly):
    assert poly.compose(k,-k) == poly
    return sum(poly.coeff_wrt(k,i)*S**(i//2) for i in range(0,poly.degree(k)+1,2))


pc, ph = scale(C), scale(H)
assert pc.compose(k,-k) == -ph
even = fold(ph-pc)
odd = fold((pc+ph)//k)
Y, T = X-1, X-S
theta = N*A*(N-Y+N*A**3)
D1 = -S*X**3*(S-1)*T**3*N**2*A**4
D1 += B**2*((S-1)*Y*T*theta-S**2*X*(S-1)*T-X*Y*N*A**2)
D2 = -S**2*(S-1)**3*(T+1)**3*N**2*A**4
D2 += B**2*((S-1)*X*T*theta-S*X*(S**2*T+Y))
assert even+S*odd == D1
assert even+(S+1)*odd == D2

# Here Rho is a new indeterminate. N is now Y/(1+Rho*Z).
Rho = k
P = 1+Rho*Z
Q = Z*(Rho*Z-1)-Rho**2
basic = (S**2+1)*X**2+(S**3-S-1)*X+S*(S**3+1)
assert basic-T*Y == S**2*T**2
assert (1+Z)*Y-Y*P == (1-Rho)*Z*Y
assert Y*Z**3*(Y*P+Y)-(Y*P-Y)**2 == Y**2*Z**2*Q
eq2 = S*Y**2*Z*P**2+Q*(P*basic+(-T+(S-1)*X*Z)*Y)
alpha = P*Q
beta = Z*(P**2+Q)
gamma = (Rho-1)*Z*Q
assert eq2 == alpha*S**2*T**2+beta*S*Y**2+gamma*T*Y
print("OK: the two outer equations and the quadratic reduction over F3")
