"""Check full rank on the six-point levels when XY is nonzero.

Run python -B checks/proportion_rank.py with SymPy and assertions enabled.
All operations take place over F3(m) or an explicitly checked residue field.
"""
from functools import lru_cache
from itertools import product

import sympy as sp
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.rings import ring

m = sp.Symbol("m")
K = sp.GF(3).frac_field(m)
M = K.convert(m)
j = M**2
tau = 1 + 1/M
A = M - 1
D = (j**2+j-1)/j**2
Y = (j**2+1)/(j**2+j-1)
H = j-j/D
lam = (j+A)/D
t = -(j-1)*(M+1)/(M*D)
P = -j**2/D + (1-tau)*j*t
R = H+lam
G = R+j
C = A-j

assert A == j*(1-tau**2)
assert -D*P == (j+A)**2
assert -D*(-j**2/D)-(j+A)**2 == (j-1)*(M+1)
assert -D*(1-tau)*j == M*D
assert C == j+D*lam


def det3(a):
    return sum(a[0][i]*(a[1][(i+1)%3]*a[2][(i+2)%3]
                         - a[1][(i+2)%3]*a[2][(i+1)%3]) for i in range(3))

Q = [[lam, K.zero, Y], [R**2, -R*Y, Y**2], [G**2-C**2/D, -G*Y, Y**2]]
det = det3(Q)


def right_hand_side(q, n):
    E0 = -q + Y*n - (1+tau*H)
    E1 = E0 - tau*j
    L = D*q + tau*j
    rhs = [1+tau*q+Y*n**2, 1+E0**2, 1+E1**2-L**2/D]
    return rhs, C*E1+G*L, Y*L

# Moment elimination after projecting to q,n.
R2, q, n = ring("q,n", K)
rhs, a, b = right_hand_side(q, n)


def cramer(i):
    B = [list(row) for row in Q]
    for k in range(3):
        B[k][i] = rhs[k]
    return det3(B)/det

U, V, W = [cramer(i) for i in range(3)]
for coeffs, r in zip(Q, rhs):
    assert sum(c*z for c, z in zip(coeffs, (U,V,W))) == r

relations = [(a*U+b*V, 3), (a*V+b*W, 3), (U*W-V**2, 4)]
given = {(0,0): K.zero, (1,0): -tau*j, (0,1): K.zero,
         (2,0): P, (1,1): -j, (0,2): -A/Y}


def with_cubes(values):
    out = values.copy()
    for mon, c in values.items():
        out[tuple(3*i for i in mon)] = c**3
    return out

mom = with_cubes(given)


def equations(p):
    for form, degree in relations:
        for i in range(p-degree+1):
            yield form * q**i * n**(p-degree-i)


def sparse(form, values, names):
    row = {}
    N = len(names)
    for mon, c in form.items():
        if mon in values:
            row[N] = row.get(N, K.zero) + c*values[mon]
        else:
            row[names.index(mon)] = c
    return row


def determinant(rows):
    a = [r[:] for r in rows]
    det = K.one
    for j in range(len(rows)):
        i = next((i for i in range(j,len(rows)) if a[i][j]), None)
        if i is None:
            return K.zero
        if i != j:
            a[i],a[j] = a[j],a[i]
            det = -det
        det *= a[j][j]
        for i in range(j+1,len(rows)):
            if a[i][j]:
                ratio = a[i][j]/a[j][j]
                for k in range(j,len(rows)):
                    a[i][k] -= ratio*a[j][k]
    return det

names4 = [(1,2), (2,1), (1,3), (2,2), (3,1), (4,0)]
rows4 = [sparse(F, mom, names4) for d in (3,4) for F in equations(d)]
assert len(rows4)==7
assert all(not f.get((0,4)) for d in (3,4) for f in equations(d))
delta = determinant([[row.get(i,K.zero) for i in range(7)] for row in rows4])

# Factorization identities and the four possible residue fields.
phis = [m**5-m**3+m**2-m-1, m**5-m**3-m**2-1,
        m**6-m**4+m**3+m**2-m+1,
        m**9-m**8+m**6+m**5+m**4-m**3-m**2-m+1]
assert all(sp.Poly(f,m,modulus=3).is_irreducible for f in phis)
p0,p1,p2,p3 = map(K.convert, phis)
F = M**4+M**2-1
Gm,Gp = M**2-M-1, M**2+M-1
assert Gm*Gp == M**4+1
assert det == M**6*(M-1)*Gm**3*Gp**2*p0/F**4
assert delta == ((M+1)*Gp**4*F**11*p1*p2*p3 /
                 (M**47*(M-1)**3*Gm**2*p0**6))

# If det=0, use the four local quadrics directly. Keep the monomials
# even under (l,o) -> (-l,-o). This is a projection of equations only.
def unprojected():
    R4, q, n, l, o = ring("q,n,l,o", K)
    rhs, a, b = right_hand_side(q,n)
    forms = [sum(c*z for c,z in zip(row,(l*l,l*o,o*o)))-r
             for row,r in zip(Q,rhs)]
    forms.append(a*l+b*o)
    vals = {(i,jj,0,0):v for (i,jj),v in given.items()}
    vals.update({(0,0,2,0):-D, (0,0,1,1):K.zero, (0,0,0,2):A/Y})
    vals = with_cubes(vals)
    names = [e for e in product(range(5),repeat=4)
             if sum(e)<=4 and sum(e[2:])%2==0 and e not in vals]
    eqs = []
    for ii,form in enumerate(forms):
        for ex in product(range(3),repeat=4):
            if sum(ex)>2 or sum(ex[2:])%2 != int(ii==3):
                continue
            term = R4.one
            for z,k in zip((q,n,l,o),ex):
                term *= z**k
            eqs.append(sparse(term*form,vals,names))
    assert len(names)==27
    return eqs,len(names)


def projected():
    names = [(i,p-i) for p in range(3,7) for i in range(p+1)
             if (i,p-i) not in mom]
    eqs = [sparse(F,mom,names) for p in range(3,7) for F in equations(p)]
    assert len(names)==17
    return eqs,len(names)


def check_inconsistent(phi, rows, N):
    E = MonogenicFiniteExtension(sp.Poly(phi,m,modulus=3))

    @lru_cache(None)
    def reduce(c):
        denominator = E.convert(c.denom.as_expr())
        assert denominator
        return E.convert(c.numer.as_expr())/denominator

    pivots = {}
    for sr in rows:
        v = {j:reduce(c) for j,c in sr.items() if reduce(c)}
        while v:
            j = min(v)
            if j == N:
                print(f"{phi}: inconsistent ({N} unknowns)")
                return
            if j not in pivots:
                pivots[j] = {i:u/v[j] for i,u in v.items()}
                break
            factor = v[j]
            for i,c in pivots[j].items():
                v[i] = v.get(i,E.zero)-factor*c
                if not v[i]:
                    del v[i]
    raise AssertionError(f"unresolved residue field: {phi}")

check_inconsistent(phis[0], *unprojected())
for phi in phis[1:]:
    check_inconsistent(phi, *projected())
print("OK: determinant identities and all four residue fields")
