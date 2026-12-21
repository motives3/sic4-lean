"""Rectangles of fourth roots. Python 3.9+, no packages."""
from collections import Counter
from itertools import combinations as choose, product
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")

p = 65537
roots = tuple(pow(256, e, p) for e in range(4))
assert len(set(roots)) == 4 and roots[2] == p-1
points = [(1, *v) for v in product(roots, repeat=3)]
# Index nonzero coefficients up to multiplication by a fourth root.
exponent = [-1]*p
a = 1
for k in range(p-1):
    assert exponent[a] < 0
    exponent[a] = k % 16384
    a = 3*a % p
assert a == 1 and all(exponent[r] == 0 for r in roots)


def det(a,b,c,d):
    # All rows start with 1.
    _,x,y,z = a
    i,j,k = b[1]-x, b[2]-y, b[3]-z
    l,m,n = c[1]-x, c[2]-y, c[3]-z
    u,v,w = d[1]-x, d[2]-y, d[3]-z
    return (i*(m*w-n*v)-j*(l*w-n*u)+k*(l*v-m*u)) % p


def key(c):
    # Sorted cyclic gaps, up to cyclic shift.
    u,v,w,z,t = sorted(exponent[i] for i in c)
    d = (v-u,w-v,z-w,t-z,16384+u-t)
    return min(d,d[1:]+d[:1],d[2:]+d[:2],d[3:]+d[:3],d[4:]+d[:4])


def planes():
    # A dephased five-by-four pivot has first row (1,1,1,1).
    minors = {t:det(points[0],*(points[i] for i in t)) for t in choose(range(1,64),3)}
    reps = {}
    seen = legal = 0
    for i,j,k,l in choose(range(1,64),4):
        seen += 1
        tail = (-minors[j,k,l], minors[i,k,l], -minors[i,j,l], minors[i,j,k])
        if 0 in tail:
            continue
        a = det(points[i],points[j],points[k],points[l])
        if a:
            c = (a, *(u % p for u in tail))
            assert sum(c) % p == 0
            legal += 1
            reps.setdefault(key(c),c)
    print("Pivots:", seen, "admissible:", legal, "plane orbits:", len(reps))
    assert seen == comb(63,4)
    return list(reps.values())


def scalar(a,b):
    return sum(x*y for x,y in zip(a,b)) % p


def inverse(a):
    t = [list(r)+[int(i==j) for j in range(4)] for i,r in enumerate(a)]
    for i in range(4):
        k = next(k for k in range(i,4) if t[k][i])
        t[k],t[i] = t[i],t[k]
        z = pow(t[i][i],-1,p)
        t[i] = [z*u % p for u in t[i]]
        for k in range(4):
            if k != i:
                t[k] = [(x-t[k][i]*y) % p for x,y in zip(t[k],t[i])]
    return [v[4:] for v in t]


def arcs(selected,left):
    if len(selected)==8:
        yield selected,left
        return
    for i,v in enumerate(left):
        if len(selected)+len(left)-i < 8:
            break
        pairs = list(choose(selected,2))
        options = [u for u in left[i+1:] if all(det(a,b,v,u) for a,b in pairs)]
        yield from arcs(selected+[v],options)


def extensions(f,arc):
    inv = inverse(arc[:4])
    for u in points:
        r = [scalar(x,u) for x in inv]
        if 0 in r or any((r[i]*f[j]-r[j]*f[i])%p==0 for i,j in choose(range(4),2)):
            continue
        if all(scalar(r,q) in roots for q in arc[4:]):
            yield r


def catalogue():
    sizes, counts = Counter(), Counter()
    for c in planes():
        f = [(-x*pow(c[4],-1,p))%p for x in c[:4]]
        options = [v for v in points if scalar(f,v) in roots]
        sizes[len(options)] += 1
        for arc,tail in arcs([],options):
            counts[len(tail),len(list(extensions(f,arc)))] += 1
    print("Plane section sizes:", sorted(sizes.items()))
    print("(Further columns, possible sixth rows):",sorted(counts.items()))
    assert all(t == 0 and n <= 1 for t,n in counts)


if __name__ == "__main__":
    catalogue()
