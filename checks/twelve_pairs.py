"""Verify the symbolic identities in the twelve-pair argument over F3.

Uses SymPy and Python assertions. No arithmetic data files are read.
"""
from sympy import Poly, symbols

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def reduce3(f):
    return Poly(f, *variables, modulus=3).as_expr()


def eq(f, g=0):
    assert not reduce3(f-g), (f, g)


def coeff(f, i):
    return f.expand().coeff(z, i)


def moment(f):
    # Unsheared moments through degree three.
    terms = Poly(f, u, x, c, h, y, v).as_dict()
    ans = 0
    for p, q in [(u,h), (x,y), (c,v)]:
        ans += terms.get(Poly(p*q, u, x, c, h, y, v).monoms()[0], 0)
    for mon, w in [(u*c**2,-1),(x**2*c,-1),(h**2*v,1),
                   (h*y**2,1),(h**2*y,-delta)]:
        ans += w*terms.get(Poly(mon, u, x, c, h, y, v).monoms()[0], 0)
    assert max(map(sum,terms)) <= 3
    return ans


variables = symbols("u x c h y v delta a b lam C M N O z d q H J t s r k e w P")
u,x,c,h,y,v,delta,a,b,lam,C,M,N,O,z,d,q,H,J,t,s,r,k,e,w,P = variables
X = x+a*u
Y = lam*(y+b*v)
h1 = h-a*y
c1 = c-b*X
L = M+N*u+O*v
f = X-Y+C
for g, value in [(X, -lam*M), (Y,lam*M),(h1,C*N),(c1,C*O),(f,lam*M)]:
    eq(moment(f*g*L),value)
eq(moment(f*(X+Y)*c1),-1)
# e=1. The coefficient at degree ten gives the only surviving moment
# through twelve of the two test polynomials.
U,V = z**3-z-a,z**3+z-a
eq(coeff(z**6*(k*U-k**2*V**2),10),k**2)
eq(coeff(z**6*(-k**2*U*V),10),0)

# The triple pole. z=T-r. The local h,c below are polynomial coefficients.
Z = z**3
D = Z+q*z+d
R = D*(Z**2+c*Z+H)+J*Z
prod = reduce3(D*R)
eq(R.diff(z)*D-R*D.diff(z),-q*J*Z)
eq(coeff(D**2*R,12), c)
eq(coeff((z+r)**15,12),-r**3)
eq(D.subs(z,z-r)*(z-r)**3,
   z**6+q*z**4+(d-q*r+r**3)*z**3-q*r**3*z-r**3*(d-q*r-r**3))
for i,val in [(12,1),(11,0),(10,-q),(9,c-d),(8,q**2),(7,-q*(c+d))]:
    eq(coeff(prod,i),val)
quot = t*D*(Z-c)+s
full = reduce3(prod*quot)
for i in [17,16,15,14,13]:
    eq(coeff(full,i))
eq(sum(coeff(full,i)*z**i for i in range(2,19,3)),
   q**2*z**2*(s*(Z**2+c*Z+H)+t*J*Z*(Z-c)))
eq(coeff(prod,0),d**2*H)
eq(coeff(prod,1),-q*d*H)

# r=w+(1-e)/S with S=k e(e+1), a=r^3-1/k.
S = k*e*(e+1)
U = 1+S*(z+w)+k*e*Z
V = -1+S*(z+w)+k*(e+1)*Z
eq(e+S*(z+w)+1-e+k*e*Z,U)
eq(e+1+S*(z+w)+1-e+k*(e+1)*Z,V)
phi = reduce3(U-V**2+V+U**2)
eq(coeff(phi,4),S*k)
for i in [0,1,2,5]:
    eq(coeff(phi,i))
# After multiplication by z^4, only the constant term can pair nontrivially.
eq(coeff((M*z+N)**2*D,0),N**2*d)
print("Twelve-pair identities verified over F3.")
