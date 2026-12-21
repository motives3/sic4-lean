"""Exact coefficient and sign checks for endpoint-multiplicities.md."""
import sympy as sp

a,e,k,z,N,n,q,D,D0,L,H,r,U0,V0,tau,Z0,alpha,p,A0,B0,C0,D1,E1,F1,w=sp.symbols(
    "a e k z N n q D D0 L H r U0 V0 tau Z0 alpha p A0 B0 C0 D1 E1 F1 w")
variables=(a,e,k,z,N,n,q,D,D0,L,H,r,U0,V0,tau,Z0,alpha,p,A0,B0,C0,D1,E1,F1,w)

def test(x):
    num, den = sp.cancel(x).as_numer_denom()
    assert not sp.Poly(den,*variables,modulus=3).is_zero
    y=sp.Poly(num,*variables,modulus=3)
    assert y.is_zero, y

def moment(f, tab):
    expr=sp.expand(f)
    val=0
    for term in sp.Add.make_args(expr):
        coeff,power=term.as_coeff_exponent(z)
        assert not coeff.has(z)
        assert -3<=power<=18
        val+=coeff*tab.get(power,0)
    return sp.expand(val)

b=e+1
Q=1/(1-e)
test(e-Q+Q*b**2)
test(b-Q+Q*e**2)
test(e*b+1-(1-e)**2)
test(sp.expand((z+p)**12-p**3*(z+p)**9).coeff(z,9))

# Section 2. P'/N in the branch e != 1, using n_11/N = -1/S.
S=k*e*b
J=z**3+Q*z-a-1/k-1/S
pp=-r**3-a-1/k
Pprime=sp.expand((z-r)**3*J)
for i,c in [(6,1),(5,0),(4,Q),(3,pp-1/S),(2,0),(1,Q*(a+1/k+pp))]:
    test(Pprime.coeff(z,i)-c)

# Section 3. Combine the two cubic tests at a simple pole.
u=k*e*(z**3+b*z-a)
v=k*b*(z**3+e*z-a)
test(e**3*(1+v)+b**3*(1-u)+S*J/Q)
test(e**3*(H*(1+v)+S*L)+b**3*(H*(1-u)-S*L)+S*(H*J/Q+L))
u=U0+S*z+k*e*z**3
v=V0+S*z+k*b*z**3
f=u-v**2
g=v+u**2
test(f-g-u*v-(u-v)+(u-v)**2)
for F,linear,square in [(f,S*(1+V0),-S**2),(g,S*(1-U0),S**2)]:
    test(F.expand().coeff(z,1)-linear)
    test(F.expand().coeff(z,2)-square)

# Double pole at the triple value. Check the quadratic and quartic signs.
F=sp.Poly(e**3*f+b**3*g,z)
test(F.nth(1)-S*(e**3*(1+V0)+b**3*(1-U0)))
test(F.nth(2)-S**2)
test(F.nth(4)+S**2/Q)
test(F.nth(5))
Pr=D0-N*q*z**2+D*z**3+N*z**4
h=-N*q/D0
h4=h/q-h**2
res=sp.Poly(Pr*(-h*z-h4*z**3)-Pr.diff(z),z)
for i in range(4):
    test(res.nth(i))

# Unshifted versus shifted powers: from P0'/P0 at infinity.
P0=z**12+D*z**6+N*z**4-q*N*z**2+D0
test(P0.diff(z)-N*(z**3+q*z))
tab={8:N,10:q*N,14:-D*N,16:-q*D*N-N**2}
for j in range(19):
    test(sum(sp.expand(P0).coeff(z,i)*tab.get(j+i-12,0)
             for i in range(13))-P0.diff(z).coeff(z,11-j))

# The three moments in each row of (8). Simple fractions at
# +/-alpha have zero sum, so polynomial division suffices.
A=z**3+b*z
B=z**3+e*z
P=z**2+q
table=[
    (-D+e**3+q*b**2,-D+e**3,D*(q-b)+e**4-e**3*q+e**3+N),
    (-D+e**3+1+q*e**2,-D+e**3+1,D*(e-q)-e**4+e**3*q-e-N+q)]
for (W,Z),row in zip([(B,A),(A,B)],table):
    numer=W**3*Z**2
    test(moment(numer/z,tab)-N*row[0])
    test(moment(sp.div(sp.expand(z*numer),P,z)[0],tab)-N*row[1])
    test(moment(W*numer,tab)-N*row[2])

R=tau-1
L0=-tau-1
I=tau*table[0][0]-table[0][1]-R*table[0][2]/(q*b)
K=-tau*table[1][0]-table[1][1]-L0*table[1][2]/(q*e)
test(((e**2-1)*(tau+1)*I-(e**2-e)*(tau-1)*K-e**3+1+tau).subs(q,Q))

# Residue products on the distinguished pole and the other two.
def residues(f, mixed):
    return sp.rem(((-1 if mixed else 1)*f.subs(z,0)+f.subs(z,alpha)
                   +f.subs(z,-alpha)).expand(),alpha**2+q,alpha)

U=A+U0
V=B+V0
test((residues(V**2,False)-q**3*b**4).subs(q,Q))
test(residues(U,True)-U0)
test(residues(V,True)-V0)
test((residues(U*V,True)-q**3*e**2*b**2-U0*V0).subs(q,Q))
test(moment(B**2*V**2,tab)-e*q*N)
test(moment(A*B*U*V,tab).subs(q,Q))
# Each monic ninth-degree product divided by a simple pole sums to N.
for f in (B*V**2,A*U*V,B*U*V):
    test(moment(sp.div(f.expand(),z-p,z)[0],tab)-N)
test((-2/(q*b)+e*q/(q*b)**2-1/(q**2*b**2)).subs(q,Q))
test((1/(q*b)+1/(q*e)-1/(q**2*e*b)).subs(q,Q))
test(R.subs(tau,e**3-1)-b**3)
test(L0.subs(tau,e**3-1)+e**3)
test(-N/q**5*q**3*b**4+b**6*N/(q**2*b**2))
test(-N/q**5*q**3*e**2*b**2+b**3*e**3*N/(q**2*e*b))

# Section 6. The e=1 branch with either a triple or a fourfold fiber.
test(2*r*L*(L-1/r)-L+r*L**2)
Pr=D0-n*z**2+D*z**3
h=-n/D0
h4=-h**2
res=sp.Poly(Pr*(-h*z-h4*z**3)-Pr.diff(z),z)
for i in range(4):
    test(res.nth(i))
for P0 in (z**12+A0*z**9+B0*z**6+C0*z**3-n*z**2+D0,
           z**12+A0*z**9+B0*z**6+C0*z**3-n*z**2):
    test(P0.diff(z)-n*z)
    den=sp.Poly(P0,z)
    co=[1]
    for i in range(1,8):
        co.append(-sum(den.nth(12-j)*co[i-j] for j in range(1,i+1)))
    test(co[4])
    test(co[7])

ell=a+1/k
tab={-2:H,10:n,13:ell*n,16:w*n}
def m(f):
    return moment(f,tab)
X=A0*(z**5+z)+B0*z**2+C0/z
Y=D1*(z**5+z)+E1*z**2+F1/z
U=z**3-z-a
V=z**3+z-a
for prod in (X**2,Y**2,X*Y):
    test(m(prod*z))
test(m(z*U*V**2)-n)
test(m(z*U**2*V)-n)
test(m(X*U*V**2))
test(m(Y*U**2*V))
test(m(X**2*z**3)-n*A0*(ell*A0-B0))
test(m(Y**2*z**3)-n*D1*(ell*D1-E1))
test(m(X*Y*z**3)-n*(ell*A0*D1+A0*E1+B0*D1))
test(m(X**2*(z**3+z)**2)-n*((w+1)*A0**2-ell*A0*B0-A0*C0+B0**2))
test(m(Y**2*(z**3-z)**2)-n*((w-1)*D1**2-ell*D1*E1-D1*F1+E1**2))
test(m(((U/k-V**2)/z**3).subs(a,0))+H/k)
print("OK: pole tests, mixed products and the e=1 boundary in characteristic three")
