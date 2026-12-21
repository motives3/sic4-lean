"""Confirm the residual seven-vertex cases of graphs_seven.cpp.
Pass the path to its executable as the only argument.
"""
from pathlib import Path
from itertools import combinations
import subprocess
import sys
import numpy as np
from field81 import k, ker
import sympy as sp

x = sp.Symbol("x")


def check(w):
    # Recover all solutions for symmetric triangle traces over the closure.
    h = np.zeros((7,7),int)
    ii,jj = np.triu_indices(7,1)
    h[ii,jj] = h[jj,ii] = [{"-":2,"0":0,"+":1}[a] for a in w]
    ind = list(combinations(range(7),3))
    mat = np.zeros((7,7,36),int)
    for i in range(7):
        for j in range(7):
            if i == j:
                continue
            for l in range(7):
                if l not in (i,j):
                    mat[i,j,ind.index(tuple(sorted((i,j,l))))] = h[i,l]
            mat[i,j,-1] = (h[i].sum()+h[i,j]) % 3
    bas = ker(mat.reshape(-1,36))
    assert bas.shape == (2,36)
    assert np.array_equal(bas[:,-1],[0,1])
    s = {i:sp.Poly(int(a)*x+int(b),x,modulus=3) for i,a,b in zip(ind,*bas)}
    q = sp.Poly(0,x,modulus=3)
    for v in combinations(range(7),4):
        a,b,c,d = [s[i] for i in combinations(v,3)]
        e = a*c-b*d
        f = (a*a+1)*(c*c+1)
        g = (b*b+1)*(d*d+1)
        p = e**4-2*e**2*(f+g)+(f-g)**2
        q = sp.gcd(q,p)
    assert not q.is_zero
    assert (sp.Poly(x**3-x,x,modulus=3)**3).rem(q).is_zero
    return q.as_expr()


if __name__ == "__main__":
    exe = Path(sys.argv[1]).resolve(strict=True)
    data = subprocess.check_output([str(exe)], text=True).splitlines()
    assert len(data) == 4 and data[0] == "7 15 20 " + "-"*21
    polynomials = []
    for line in data[1:]:
        n,r,s,w = line.split()
        assert (n,r,s,len(w)) == ("7","1","7",21)
        polynomials.append(check(w))
    print("PASS one constant graph and three trace gcds:",polynomials)
