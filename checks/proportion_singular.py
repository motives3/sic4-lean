"""Cubic certificates for the singular four-anchor case in characteristic three."""
from sympy import GF
from sympy.polys.rings import ring

R,P,Q,z,w,t,j = ring("P,Q,z,w,t,j", GF(3))


def red(f):
    """Reduce modulo j^2+1."""
    out = R.zero
    for (p0,q0,z0,w0,t0,i),c in f.items():
        out += c*(-1)**(i//2)*P**p0*Q**q0*z**z0*w**w0*t**t0*j**(i%2)
    out.strip_zero()
    return out


T = j-1
D = -1-j
A = 1+j
E = 1-j
B = (1-j)*(1+t)
Delta = D-t
a = z-T
b = z+T
M = P+Q-z-w
F = D*(P*(b-1)+Q*(a+1)+a*b)+T+M*(D*(1-Q)+b)
G = Q*(a-1)-P*(b+1)+j*z+M*(Q+j*b)
L = P*Q-1
H = Delta*(T*(-P+Q+1-T)-1-T**2*z*w-(1-T**2)*(A+t*(T-1)))
H -= A*T**2*(B*z**2+E*z*w-D*w**2)
assert not red(T**2-j)
assert not red(-D*B-E**2-Delta)
assert not red(B-1+j+j*t*(T-1))
assert not red(j*(1-T**2)-A)
assert not red(j+A-E)
assert not red(D*j-E)

# Reduce the two nonconstant coefficients in the opposite products.
# delta^2 = D. For a triple label i write the entries as
# P+(X/delta)i+j a i^2 and -Q+(Y/delta)i-j b i^2.
X = D*(P+1-M)-a
Y = D*(Q-1)-b
assert not red(X*(-Q-j*b)+Y*(P+j*a)-D*G)
assert not red(X*Y+D*(-j*a*Q-j*b*P+a*b)-D*F-D**2*L)

# Conditional moments and the inverse Gram identity.
gram = {
    R.one: R.zero, P: j*T, Q: -j*T, z: R.zero, w: R.zero,
    P**2: j*T+t*j*(T-1), Q**2: j*T+t*j*(T-1), P*Q: R.zero,
    P*z: j*T**2-1, Q*z: j*T**2-1, P*w: -E-B, Q*w: -E-B,
    z**2: -D, z*w: E, w**2: B
}
mu = {next(iter(m))[:4]: red(f) for m,f in gram.items()}
mu.update({tuple(3*k for k in m):red(f**3)
           for m,f in list(mu.items()) if sum(m)==1})


def moment(f):
    value = R.zero
    for ex,c in red(f).items():
        assert ex[:4] in mu, ex
        value += mu[ex[:4]]*t**ex[4]*j**ex[5]*c
    return red(value)


# Reverse the linear change of coordinates and verify the moment table.
# M=xY, c0=t c, h0=t h. All values below are sums over six labels.
c0 = P+1+a-M
h0 = Q-1+b
for f,value in (
    (a,0), (b,0), (c0,j*T), (h0,-j*T),
    (a**2,-D), (a*c0,j), (a*h0,A),
    (c0*h0,0), (c0**2,-B), (h0**2,-B),
    (M,0), (M*a,0), (M**2,0), (M*c0,0), (M*h0,0),
):
    assert not red(moment(f)-value)
r0 = -P+Q+1-T
assert not red(c0+w-M-r0)
assert not red(moment(r0)-j*T)
assert not red(moment(r0**2)-B)
assert not moment(r0*z)
assert not moment(r0*w)
dot = T*r0-z*w-1
lower = B*z**2+E*z*w-D*w**2
# This is the diagonal adjugate identity with denominators cleared.
test = Delta*((j*T)**2*A+B*A+r0*(j*T)*A+dot*(j*T)**2)-(j*T)**2*A*lower
assert not red(test-j**2*H)

rF = t*((1+j+t)*P+(-1+(1-j)*t)*z+(j-(1+j)*t)*w)
rG = t*((1+(j-1)*t)*P+(1+j+t)*z+(1-j-j*t)*w)
rH = (j-1)*(1-t)*z-(j+t)*w
rL = t*((j-1+j*t)*(P+Q)+(-1-j-t)*z+(1-j-j*t)*w)
assert not red(moment(rF*F+rG*G+rH*H+rL*L)+t*(t-D)**2)

h = P*((j-1)*F+j*G+D*L)+Q*(F+(1+j)*G)+z*((1+j)*F+G)
assert not red(moment(h.compose(w,-j*z)).compose(t,D)-j)
print("OK: the two cubic contradictions in F9[t]")
