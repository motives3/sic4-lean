"""F81 certificate for the four-neighbour local equilibrium test at 3.
Only the five specified labels are defined over F81. All other
solutions are excluded over the algebraic closure, by degree three.
"""
from itertools import product, combinations, combinations_with_replacement
import numpy as np
from field81 import k, ker

mul, add, d = k.mul, k.add, k.dot


def candidates():
    # c is the common row sum of the signed off-diagonal array.
    # Normalize it to one, then undo the scaling and both signs.
    for a,b,w in product(range(1,81), range(1,81), [3,6]):
        if mul[a,b] != 2 or add[add[a,b],w] != 1:
            continue
        M = np.array([np.roll([0,a,w,b],i) for i in range(4)])
        for h,c in (([1]*4,2), ([1,1,2,2],1), ([1,2,1,2],1)):
            N = mul[c,mul[mul[M,h],np.array(h)[:,None]]]
            T = np.ones((5,5),int)
            T[1:,1:] = add[np.eye(4,dtype=int),k.neg[N]]
            T[1:,0] = 2
            assert np.array_equal(mul[T,T.T],2-np.eye(5,dtype=int))
            yield T


def pencil(G):
    # G=VU. The first four columns and rows are independent.
    V = G[:,:4]
    U = d(k.inverse(G[:4,:4]),G[:4,:])
    assert np.array_equal(d(V,U),G)

    def form(v,u):
        return mul[v[:,None],u].ravel()

    tau = np.eye(4,dtype=int).ravel()
    rows = np.array([add[form(v,u),tau] for v,u in zip(V,U.T)])
    C = ker(rows).T
    B = C.reshape(4,4,11)
    t = d(tau[None],C)
    m = k.neg[add[d(C.T,B.transpose(1,0,2).reshape(16,11)),d(t.T,t)]]
    inv = k.inverse(m)
    assert np.array_equal(d(m,inv),np.eye(11,dtype=int))
    x,y = np.array(list(combinations(range(4),2))).T

    def pairs(v,w):
        return mul[B[x[:,None],v][:,:,:,None],B[y[:,None],w][:,:,None,:]]

    phi = add[pairs(x,y),k.neg[pairs(y,x)]].reshape(36,121)
    assert not d(phi,inv.reshape(121,1)).any()

    def controls(i,j):
        return d(np.array([form(V[i],p) for p in np.eye(4,dtype=int)] +
                          [form(p,U[:,j]) for p in np.eye(4,dtype=int)]),C)

    # Symmetric unknown Z. Linear conditions on its rows use edge 0,1.
    l = controls(1,0)
    l1 = controls(0,1)
    sym = np.zeros((66,11,11),int)
    u,v = np.triu_indices(11)
    sym[np.arange(66),u,v] = sym[np.arange(66),v,u] = 1
    ctrl = d(l,sym.transpose(1,0,2).reshape(11,-1))
    ctrl = ctrl.reshape(8,66,11).transpose(0,2,1).reshape(88,66)
    sl = np.vstack((ctrl,d(phi,sym.reshape(66,121).T)))
    rhs = np.r_[d(l1,inv).ravel(),np.zeros(36,int)]
    sol = ker(np.column_stack((sl,k.neg[rhs])))
    assert np.any(sol[:,-1]) and sol.shape == (7,67)
    v = sol[np.flatnonzero(sol[:,-1])[0]]
    v = mul[v,k.inv[v[-1]]]
    affine = np.vstack([v[:-1],ker(sl)])
    assert affine.shape == (7,66)
    assert np.array_equal(d(sl,affine.T),np.column_stack((rhs,np.zeros((124,6),int))))
    Z = d(affine,sym.reshape(66,121)).reshape(7,11,11)
    return Z,m,phi


def exclude(Z,m,phi):
    old = k.inverse(m)[None]
    mons = [()]
    eq = np.zeros((0,1),int)
    dims = []
    for deg in range(1,4):
        new = list(combinations_with_replacement(range(7),deg))
        index = np.array([[new.index(tuple(sorted((*mon,s)))) for mon in mons]
                          for s in range(7)])
        a = np.zeros((len(new),11,11),int)
        b = np.zeros((7,len(eq),len(new)),int)
        for s,z in enumerate(Z):
            a[index[s]] = add[a[index[s]],d(old.reshape(-1,11),d(m,z)).reshape(-1,11,11)]
            b[s][:,index[s]] = eq
        r = d(phi,a.reshape(-1,121).T)
        if deg == 1:
            assert not r.any()
        eq = np.vstack((b.reshape(7*len(eq),len(new)),r))
        old,mons = a,new
        basis = ker(eq)
        dims.append(len(mons)-len(basis))
        # Compress redundant equations by taking the double annihilator.
        eq = ker(basis)
    assert not basis[:,0].any()
    return tuple(dims)


if __name__ == "__main__":
    ranks = [exclude(*pencil(G)) for G in candidates()]
    assert len(ranks) == 12
    print("PASS 12 signed five-label cases. Ranks by degree:",sorted(set(ranks)))
