"""Finish the eight-label equilibrium classification over the closure of F3.
Pass the 60 lines printed by mixed_products.cpp on standard input.
No graph canonicalization is needed in this last step.
"""
from itertools import combinations
from collections import Counter
import sys
import numpy as np
from field81 import k, ker

TRI = list(combinations(range(8),3))
QUAD = np.array([[TRI.index(t) for t in combinations(u,3)]
                 for u in combinations(range(8),4)])
SIGNS = np.array([1,-1,1,-1])


def linear(h):
    rows = np.zeros((8,8,57),int)
    skew = np.zeros((8,8,56),int)
    for i in range(8):
        for j in range(8):
            if i == j:
                continue
            for l in range(8):
                if l not in (i,j):
                    col = TRI.index(tuple(sorted((i,j,l))))
                    rows[i,j,col] = h[i,l]
                    sign = (-1)**((i>j)+(j>l)+(i>l))
                    skew[i,j,col] = sign*h[i,l]
            rows[i,j,-1] = h[i].sum()+h[i,j]
    s = ker(rows.reshape(-1,57)%3)
    b = ker(skew.reshape(-1,56)%3)
    assert s[-1,-1] == 1 and not s[:-1,-1].any()
    return s[:,:56].T,b.T


def product(x,y,symmetric):
    a = x[:,:,None]*y[:,None,:]
    if symmetric:
        v,w = np.triu_indices(x.shape[1])
        return a[:,v,w]+a[:,w,v]*(v!=w)
    return a.reshape(len(x),-1)


def systems(s,b):
    # The last s parameter is one. Products of this coordinate with
    # itself supply the inhomogeneous term of every triangle identity.
    ns = s.shape[1]*(s.shape[1]+1)//2
    sq = np.hstack((product(s,s,True),-product(b,b,True)))
    sq[:,ns-1] += 1
    even = [sq]
    odd = []

    def terms(i,j):
        a,c = QUAD[:,i],QUAD[:,j]
        e = np.hstack((product(s[a],s[c],True),
                       SIGNS[i]*SIGNS[j]*product(b[a],b[c],True)))
        o = (SIGNS[j]*product(s[a],b[c],False) +
             SIGNS[i]*product(s[c],b[a],False))
        return e,o

    for j in (1,2,3):
        e,o = terms(0,j)
        f,p = terms(*(i for i in (1,2,3) if i!=j))
        even.append(e-f)
        odd.append(o+p)
    return np.vstack(even)%3,np.vstack(odd)%3


def screen(h,r0,q0):
    s,b = linear(h)
    assert (s.shape[1],b.shape[1]) == (r0+1,q0)
    while True:
        r,q = s.shape[1],b.shape[1]
        even,odd = systems(s,b)
        z = ker(even)
        loc = np.flatnonzero(np.triu_indices(r)[1] == r-1)
        if not z[:,loc[-1]].any():
            return "even"
        # Multiplication by one records the original parameters.
        xs = ker(ker(z[:,loc]))
        y = ker(odd)
        xb = ker(ker(y[:,-q:]))
        if not len(xb):
            return "odd"

        # Rechoose the last homogeneous coordinate to have value one.
        j = np.flatnonzero(xs[:,-1])[0]
        xs[[j,-1]] = xs[[-1,j]]
        xs[-1] = xs[-1]*xs[-1,-1]%3
        xs[:-1] = (xs[:-1]-xs[:-1,[-1]]*xs[-1])%3
        assert xs[-1,-1] == 1 and not xs[:-1,-1].any()
        s = s@xs.T%3
        b = b@xb.T%3
        fixed = ~s[:,:-1].any(axis=1) | ~b.any(axis=1)
        if (fixed[QUAD].sum(axis=1) >= 3).any():
            return "quartet"
        if (r,q) == (s.shape[1],b.shape[1]):
            break

    # In each row the single exception to the background sign
    # must be the same kind of exception. Symmetry gives a matching.
    for sign in (-1,1):
        a = sign*h
        if not ((a == 1).sum(axis=1) == 6).all():
            continue
        if not a.min():
            return "zero matching"
        if ((a == -1).sum(axis=1) == 1).all():
            return "signed matching"
    raise AssertionError(h)


if __name__ == "__main__":
    counts = Counter()
    for line in sys.stdin:
        n,r,q,w = line.split()
        assert n == "8" and len(w) == 28
        h = np.zeros((8,8),int)
        i,j = np.triu_indices(8,1)
        h[i,j] = h[j,i] = [{"-":-1,"0":0,"+":1}[a] for a in w]
        counts[screen(h,int(r),int(q))] += 1
    assert sum(counts.values()) == 60
    assert counts["signed matching"] and counts["zero matching"]
    print("PASS 60 remaining graphs",dict(counts))
