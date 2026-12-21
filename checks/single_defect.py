"""The exceptional pair test for rank-two Frobenius differences in arbitrary gauges.

Requires Python and NumPy, with field81.py available on the Python path.
"""
from field81 import K
import numpy as np
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")

field = K()
mul, add, neg, inv = field.mul, field.add, field.neg, field.inv
nonzero = np.arange(1,81)
all_elements = np.arange(81)
squares = set(mul[all_elements,all_elements])
assert len(squares) == 41


tau2 = 9
assert tau2 not in squares


def candidates(p, opposite):
    z = add[1,neg[p]]
    w = add[1,mul[p,z]]
    # Both pair scales are normalized independently.
    c = neg[mul[p,inv[tau2]]] if opposite else mul[w,inv[z]]
    x = all_elements[None,:]
    q = nonzero[:,None]
    y = mul[mul[c,x],inv[q]]
    valid = add[add[1,mul[p,q]],add[mul[x,y],mul[(0 if opposite else q),y]]] == 0
    assert np.all(valid.sum(axis=1)<=2)
    i,j = np.nonzero(valid)
    return i+1, j, y[i,j]


def check_pair(p1,p2,opposite):
    z1,z2 = add[1,neg[[p1,p2]]]
    q1,x1,y1 = candidates(p1,opposite)
    q2,x2,y2 = candidates(p2,opposite)
    i,j = np.nonzero(q1[:,None] == q2)
    q,x,y,t,u = q1[i], x1[i], y1[i], x2[j], y2[j]
    b1,b2 = mul[x,inv[z1]], mul[t,inv[z2]]
    R = add[add[1,neg[q]],neg[add[mul[y,b1],mul[u,b2]]]]
    counts=Counter()
    # Normalize V=1 for one pivot outside both coordinate planes.
    for h in np.flatnonzero(R):
        # w = G_{j,h} and -1/w = G_{h,j} determine U_j and V_j.
        alpha = add[add[mul[y,b1[h]],mul[u,b2[h]]],q[h]]
        beta = add[add[mul[y[h],b1],mul[u[h],b2]],q]
        w = nonzero[None,:]
        U = add[w,neg[alpha[:,None]]]
        V = mul[inv[R[h]],neg[add[inv[w],beta[:,None]]]]
        k,l = np.nonzero(mul[U,V] == R[:,None])
        rows = np.column_stack((y[k],u[k],U[k,l],np.ones_like(k)))
        cols = np.column_stack((b1[k],b2[k],V[k,l],q[k]))
        G = field.dot(rows,cols.T)
        assert np.all(np.diag(G)==1)
        adj = (mul[G,G.T]==2)
        assert not np.any(np.diag(adj))
        size=len(k)
        assert len(np.unique(np.column_stack((rows,cols)),axis=0))==size
        # A clique of seven more labels survives each deletion.
        while len(adj):
            keep = adj.sum(axis=1)>=6
            if np.all(keep): break
            adj = adj[keep][:,keep]
        counts[size,len(adj)] += 1
    return counts


def check(opposite):
    count=Counter()
    pairs=0
    for p in nonzero:
        w=add[1,mul[p,add[1,neg[p]]]]
        if not (w == 0 if opposite else w not in squares): continue
        p2 = neg[inv[p]]
        if p > p2: continue
        assert p != p2 and (add[1,mul[p2,add[1,neg[p2]]]] == 0 if opposite else add[1,mul[p2,add[1,neg[p2]]]] not in squares)
        assert p != 1 and p2 != 1
        pairs+=1
        count.update(check_pair(p,p2,opposite))
    assert pairs == (1 if opposite else 20)
    result = (sum(count.values()),sum(a*n for (a,b),n in count.items()),
              max(a for a,b in count),max(b for a,b in count))
    print("Opposite:",opposite,"parameters, total candidates, largest graph, largest 6-core:",result)
    assert result == ((80,5760,80,0) if opposite else (1592,127156,161,0))


if __name__=="__main__":
    check(True)
    check(False)
