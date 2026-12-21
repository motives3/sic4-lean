"""Descent to the purely inseparable coordinate v = gS in characteristic 3."""
from flint import nmod_mpoly_ctx
from eleven_differences import condition, rank_condition

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

c = nmod_mpoly_ctx.get(("r","z","g","s"), 3)
r,z,g,s = c.gens()
P,Q = 1+r*z, z*(r*z-1)-r**2
alpha,beta,gamma = P*Q, z*(P**2+Q), (r-1)*z*Q
d,t,x = g-1, s-1, g*s-1
a,b = t**3*(1-r), s*x*d
h = a*((1-P)*b**3+a**3)

# Two outer equations after clearing denominators as in the curve bound.
T1 = (-s*x**3*Q**2*a**4
      + g**2*z**2*P**2*(t**3*g**3*h-s**2*x*d**2*P**2*b**4
                         -x*g**2*a**2*d*P*b**2))
T2 = (-s**2*(t+d)**3*d**3*Q**2*a**4
      + g**2*z**2*P**2*x*(t**3*g**2*h-s*(s**2+g)*d**2*P**2*b**4))


from eleven_curve import C1, C2
assert T1 == C1 and T2 == C2


def exact(f, divisor):
    q, remainder = divmod(f, divisor)
    assert not remainder
    return q


def substitute(f, n_max, d_max):
    # N=gt/(dP), X=x/d, A=a/(sxd). Clear P^n_max d^d_max s^4 x^4.
    cache = {}
    result = 0*s
    for (l,n,i,j,k,h), value in f.to_dict().items():
        assert l % 2 == 0 and n <= n_max and n+i+h <= d_max and h <= 4
        key = (n,i,h)
        if key not in cache:
            cache[key] = ((g*t)**n * P**(n_max-n) * x**(i+4-h) * a**h
                          * d**(d_max-n-i-h) * s**(4-h))
        result += int(value)*s**(l//2)*z**j*r**k*cache[key]
    return result


det = condition()
K0,N0,X0,Z0,r0,A0 = det.context().gens()
Q0 = Z0*(r0*Z0-1)-r0**2
det = exact(det, K0**3*(K0**2-1)**3*Q0**2)
rank = rank_condition(*det.context().gens())
T3 = exact(substitute(det,1,15), s*g*d**5*t**7)
T4 = exact(substitute(rank,3,14), g**3*d**4*t**6)

ctx = nmod_mpoly_ctx.get(("rho","Z","v"), 3)
rho,Z,v = ctx.gens()


def reduce_to_three(f):
    terms = f.to_dict()
    assert len({int(m[3]) for m in terms}) == 1
    return ctx.from_dict({tuple(k[:3]):int(h) for k,h in terms.items()})


# In the expressions below, the third variable of c now stands for v.
u = beta*g+gamma
units = reduce_to_three(r*z*g*(r-1)*alpha*u*(g-1)*(g*u+alpha)*(g**2*alpha+u))


def descend(f, weight):
    groups = {}
    for (i,j,k,l), value in f.to_dict().items():
        q,w = divmod(l-k, 3)
        assert w == weight
        groups.setdefault(q, {})[i,j,k,0] = int(value)
    lo,hi = min(groups),max(groups)
    result = sum(c.from_dict(x)*(-g*u)**(q-lo)*alpha**(hi-q)
                 for q,x in groups.items())
    # Remove only factors of v alpha u Z (rho-1).
    assert result
    while True:
        factor = result.gcd(g*alpha*u*z*(r-1))
        if factor.is_constant():
            return reduce_to_three(result)
        result = exact(result, factor)


trivs = [descend(f,w) for f,w in zip((T1,T2,T3,T4), (1,2,2,1))]
assert [f.degrees() for f in trivs] == [(24,20,13),(25,23,13),(20,17,11),(21,18,10)]
if __name__ == "__main__":
    print([(f.degrees(),len(f)) for f in trivs])
