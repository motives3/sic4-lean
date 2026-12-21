"""Arithmetic in F81 and the four-dimensional reference array.

The columns follow equation (32) of https://arxiv.org/abs/1103.2030.
The row factor replaces the square root of -1 by its negative.
"""

from itertools import combinations

import numpy as np


def vectors(i, x):
    return np.array([
        [x,x,x,x,i,i,-i,-i,i,i,-i,-i,i,i,-i,-i],
        [1,1,-1,-1,x,x,x,x,i,-i,i,-i,1,-1,1,-1],
        [1,-1,1,-1,1,-1,1,-1,x,x,x,x,-i,i,i,-i],
        [1,-1,-1,1,-i,i,i,-i,-1,1,1,-1,x,x,x,x],
    ], dtype=np.int64)


class QuadraticField:
    """Encode a+b*j by a+p*b, where j^2 is the chosen quadratic nonsquare."""

    def __init__(self, prime, nonsquare):
        assert pow(nonsquare, (prime-1)//2, prime) == prime-1
        elements = np.arange(prime**2)
        a, b = elements % prime, elements // prime
        self.add = (a+a[:, None]) % prime + prime*((b+b[:, None]) % prime)
        self.mul = ((a*a[:, None] + nonsquare*b*b[:, None]) % prime
                    + prime*((a*b[:, None] + b*a[:, None]) % prime))
        self.neg = (-a) % prime + prime*((-b) % prime)
        self.bar = a + prime*((-b) % prime)
        self.norm = self.mul[elements, self.bar]
        self.units = np.flatnonzero(self.norm == 1)
        self.inv = np.r_[0, np.argmax(self.mul[1:] == 1, axis=1)]
        assert len(self.units) == prime+1
        assert np.all(self.mul[elements[1:], self.inv[1:]] == 1)

    def dot(self, left, right):
        result = 0
        for i in range(left.shape[-1]):
            result = self.add[result, self.mul[left[..., i, None], right[i]]]
        return result

    def inverse(self, matrix):
        size = len(matrix)
        work = np.column_stack((matrix, np.eye(size, dtype=int)))
        for i in range(size):
            possible = np.flatnonzero(work[i:, i])
            if not len(possible):
                return None
            k = i + possible[0]
            work[[k, i]] = work[[i, k]]
            work[i] = self.mul[work[i], self.inv[work[i, i]]]
            multipliers = self.neg[work[:, i]].copy()
            multipliers[i] = 0
            work = self.add[work, self.mul[multipliers[:, None], work[i]]]
        return work[:, size:]


def dephase(f,t):
    v = t[:,0].copy()
    v[0] = 1
    return f.mul[f.inv[v, None], f.mul[t, v]]


class K(QuadraticField):
    """F81=F9[t]/(t^2-2-s), s^2=-1."""
    def __init__(self):
        f = QuadraticField(3, 2)
        assert f.norm[5] == 2
        idx = np.arange(81)
        x, y = idx % 9, idx // 9
        self.add = f.add[x[:, None], x]+9*f.add[y[:, None], y]
        self.neg = f.neg[x]+9*f.neg[y]
        self.mul = f.add[f.mul[x[:, None], x], f.mul[5, f.mul[y[:, None], y]]]
        self.mul += 9*f.add[f.mul[x[:, None], y], f.mul[y[:, None], x]]
        self.inv = np.r_[0, np.argmax(self.mul[1:] == 1, axis=1)]
        assert np.all(self.mul[idx[1:], self.inv[1:]] == 1)


def model(f,x=9,i=3,q=3):
    def array(i):
        d = {3:x,2:i,-2:f.neg[i],1:1,-1:2}
        return np.array([[d[a] for a in row] for row in vectors(2,3)])
    z=f.dot(array(f.neg[i]).T,array(i))
    t=dephase(f,f.mul[f.mul[q,f.inv[z[0,0]]],z])
    assert np.array_equal(f.mul[t,t.T], 1+np.eye(16,dtype=int))
    assert np.array_equal(f.dot(t,t),f.mul[q,t])
    return t


k = K()


E = np.eye(16, dtype=int)


eq = np.array_equal


def power(x, n):
    t = 1
    for _ in range(n):
        t = k.mul[t, x]
    return t


def rank(m):
    m = m.copy()
    r = 0
    for column in range(m.shape[1]):
        choices = np.flatnonzero(m[r:, column])
        if len(choices):
            m[[r, r+choices[0]]] = m[[r+choices[0], r]]
            m[r] = k.mul[m[r], k.inv[m[r, column]]]
            t = k.neg[m[:, column]]
            t[r] = 0
            m = k.add[m, k.mul[t[:, None], m[r]]]
            r += 1
    return r


def data(g):
    a = power(g, 3)
    s = t = l = 0
    for h in range(16):
        z = k.mul[g[:, h, None], g[h, :]]
        l, t, s = k.add[l, k.mul[z, t]], k.add[t, k.mul[z, s]], k.add[s, z]
    assert eq(s, g) and not t.any()
    d = k.add[a, k.neg[l]]
    w = k.mul[d, k.inv[a]]
    return a, d, w


def ker(a):
    t = a.copy()
    r=0; piv=[]
    for j in range(t.shape[1]):
        p=np.flatnonzero(t[r:,j])
        if not len(p):continue
        i=r+p[0]
        t[[r,i]]=t[[i,r]]
        t[r]=k.mul[t[r],k.inv[t[r,j]]]
        u=k.neg[t[:,j]]; u[r]=0
        t=k.add[t,k.mul[u[:,None],t[r]]]
        piv.append(j);r+=1
    free=np.setdiff1d(np.arange(t.shape[1]),piv)
    b=np.eye(t.shape[1],dtype=int)[free]
    b[:,piv]=k.neg[t[:r,free]].T
    return b


def get(g):
    pairs=list(combinations(range(16),2))
    i,j=np.array(pairs).T
    h,l=i[:,None],j[:,None]
    d=k.add[k.mul[g[h,i],g[l,j]], k.neg[k.mul[g[h,j],g[l,i]]]]
    D=k.mul[d,d.T]
    a=np.zeros((120,16,2,16),int)
    for r,(b,c) in enumerate(pairs):
        for x,y in [(b,c),(c,b)]:
            a[r,x,0]=k.add[k.mul[g[x,y],g[y]],g[x]]
            a[r,x,1]=k.add[k.mul[g[y,x],g[:,y]],g[:,x]]
    T=a.reshape(120,-1)
    H=ker(np.hstack((T,D)).T)
    return D,H,T


def mat(z):
    m=np.zeros((16,16),int)
    i,j=np.array(list(combinations(range(16),2))).T
    m[i,j]=m[j,i]=z
    return m
