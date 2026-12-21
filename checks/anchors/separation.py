"""A rational separation certificate for the twelve three-anchor Gram differences.

The arrays in witness.npz are integer suggestions, checked here. The proof
only needs an injective map whose trace functional has smaller norm than
its least singular value. See the accompanying proof for the error bounds.
"""

from math import isqrt, lcm
from pathlib import Path
import sys

import numpy as np
from gmpy2 import mpz, pack, unpack

from triangle_flags import build
from reference import columns
from reference_rank import check_ranks
from reduce_graphs import load

P = 539
ONE = 1 << 40
DIMS = [70]*8 + [57, 58, 48, 40]
ROOT = Path(__file__).resolve().parent


def require(test, msg):
    if not test:
        raise ValueError(msg)


def sqnorm(a):
    flat = np.asarray(a, dtype=object).ravel()
    return int(flat @ flat)


def array(cert, key, shape):
    a = cert[key]
    require(a.dtype == np.dtype('<i8') and a.shape == shape, "witness format " + key)
    return a


def reference_kernel(coeff, r, cert, index):
    # N is r x n, selected from the real and imaginary reference columns
    # after scaling the diagram coordinates by the diagonal matrix D.
    b = f"b{index}"
    n = len(coeff)
    require(0 < r < n <= 242 and coeff.shape == (n, 140, 4), "reference size")
    ii = array(cert, b+'i', (r,))
    cc = array(cert, b+'c', (r,))
    for indices, stop in ((ii, n), (cc, 140)):
        require(len(set(indices)) == r and min(indices) >= 0 and max(indices) < stop,
                "pivot indices")
    d = array(cert, b+'d', (n,))
    require(min(d) > 0 and max(d) <= 65536 and not np.any(d & (d-1)), "diagonal")
    shift = np.array([int(t).bit_length()-1 for t in d], dtype=np.int64)
    y = array(cert, b+'y', (n, n-r))
    x = array(cert, b+'x', (r, r)).astype(object)
    require(sqnorm(x) <= 2**(2*(42+20)), "left multiplier")
    require(sqnorm(y) <= (40*ONE)**2 and y.min() >= -ONE and y.max() <= ONE,
            "kernel matrix")

    # Enclose (1,q,t,qt) by truncation at 160 fractional bits.
    # (qt)^2 = 10 + 5q. Each entry of coeff is a signed 64-bit integer.
    a = 1 << 160
    powers = np.array([a, isqrt(5*a*a), isqrt(2*a*a + isqrt(5*a**4)),
                       isqrt(10*a*a + isqrt(125*a**4))], dtype=object)
    norm = a * 4**11
    m = (coeff[:, cc, :].astype(object) @ powers).T * d.astype(object)
    # X=x/2^42. Check X times the pivot submatrix and the residual X N Y.
    # The unrounded N differs from m/norm by less than 2^-80 in Frobenius norm.
    den = norm << 42
    u = x @ m
    e = u[:, ii] - np.eye(r, dtype=object)*den
    require(16*sqnorm(e) < den**2, "pivot inverse")
    require((sqnorm(u @ y.astype(object)) << 54) < (den * ONE)**2, "null residual")
    return shift, y


def expand_maps(raw, maps, coefs):
    matrices = []
    top = [-1]*max(1, (1+max(max(maps[h]) for h in coefs)))
    for h, (shift, k) in coefs.items():
        n = len(raw[h])
        lower = np.tril_indices(n)
        mat = np.empty((n,n), dtype=np.int64)
        mat[lower] = maps[h]
        mat[(lower[1], lower[0])] = maps[h]
        ex = shift[:,None]+shift[None,:]
        for j, t in zip(maps[h], ex[lower]):
            top[j] = max(top[j], int(t))
        matrices.append((h, k, mat, ex))
    return matrices, np.asarray(top, dtype=np.int64)


def transform(rows, top, cert):
    # Collapse two pairs of identical columns of the coefficient matrix.
    # The inequality dim <= P suffices. The input need not have P independent
    # variables, and the proposed change of coordinates need not be inverted.
    active = [i for i in range(len(top)) if top[i] >= 0]
    keys = sorted({j for i in active for j in rows[i][1]})
    for j,k in ((2076,2077),(2102,2103)):
        require(all(rows[i][1].get(j,0) == rows[i][1].get(k,0) for i in active),
                "unequal columns")
        keys.remove(k)
    require(len(keys) == P, "parameter bound")
    hi = array(cert,'hi',(P,P)).astype(object)
    lo = array(cert,'lo',(P,P)).astype(object)
    t = hi*2**48 + lo
    require(np.max(abs(t)) < 2**100, "parameter change")
    # Each entry t/2^96 is dyadic. Pack a whole row into one integer.
    stride = 160
    mid = 2**(stride-1)
    def packed(xs):
        return pack([mpz(x) for x in xs], stride)
    center = packed([mid]*P)
    bias = packed([2**100]*P)
    encoded = {j: packed(v + 2**100) - bias for j,v in zip(keys,t)}
    omit = {2077,2103}
    w = np.zeros((len(top), P), dtype=np.int64)
    for i in active:
        odd, row = rows[i]
        if not row:
            continue
        den = lcm(*(int(x.denominator) for x in row.values()))
        q = center
        size = 0
        for j,x in row.items():
            if j in omit:
                continue
            c = int(x.numerator)*(den//int(x.denominator))
            size += abs(c)
            q += c*encoded[j]
        require((size << 100) < mid, "packed carry")
        den <<= 96-40-int(top[i])
        signeds = unpack(q, stride)
        require(len(signeds) == P, "packed length")
        def trunc(x):
            z = int(x)-mid
            u = isqrt(5*z*z) if odd else abs(z)
            return (1 if z >= 0 else -1)*(u//den)
        entries = [trunc(x) for x in signeds]
        require(max(map(abs,entries)) <= 512*ONE, "scaled entry")
        w[i] = entries
    return w

def exact_product(a, b, use_int):
    # All products and partial sums fit in 53 bits. --integer also avoids
    # binary64 as an implementation of these exact small integer operations.
    if use_int:
        return a @ b
    return (a.astype(np.float64) @ b.astype(np.float64)).astype(np.int64)


def fixed(k, w, use_int):
    # Return k w / ONE, truncating only in the three low limb products.
    # k.ndim == 2, w.ndim == 3. Flattening the batch is optional.
    require(-4096*ONE <= int(w.min()) and int(w.max()) <= 4096*ONE, "dot input")
    def parts(x):
        return [x & (2**20-1), (x >> 20) & (2**20-1), x >> 40]
    # w is stored batch first. Use one right matrix k.T on the full batch.
    n, m, l = w.shape
    u = np.ascontiguousarray(w.transpose(0,2,1)).reshape(n*l,m)
    out = np.zeros((n*l,len(k)), dtype=np.int64)
    left = parts(u)
    for i, a in enumerate(parts(k.T.copy())):
        for j, b in enumerate(left):
            s = (i+j-2)*20
            val = exact_product(b,a,use_int)
            if s >= 0:
                out += val << s
            else:
                out += val >> -s
    return out.reshape(n,l,len(k)).transpose(0,2,1)


def verify_separator(matrices, top, w, use_int=False):
    # The trace vector and the Gram of the flattened coefficient matrices.
    bnd = 1 << 24
    gram = np.zeros((P,P), dtype=np.int64)
    trace = np.zeros(P,dtype=np.int64)
    dim = 0
    for h,k,ids,exp in matrices:
        gap = top[ids] - exp
        require(np.min(gap) >= 0 and np.max(gap) <= 32, "entry scaling")
        n,d = k.shape
        dim += d
        norm = 0
        data = np.empty((P,d*d),dtype=np.int64)
        for t in range(0,P,12):
            b = w[:,t:t+12][ids].transpose(2,0,1).copy()
            # Truncation toward zero gives the entry at this particular scale.
            b = np.sign(b)*(np.abs(b) >> gap)
            up = (np.abs(b)+(1<<28)-1) >> 28
            norm += int(np.sum(up*up))
            c = fixed(k.T,b,use_int)
            y = fixed(k.T,c.transpose(0,2,1),use_int)
            # Round from denominator 2^40 to 2^24.
            small = (y+(1<<15)) >> 16
            require(small.min() >= -2*bnd and small.max() <= 2*bnd, "entry estimate")
            data[t:t+len(b)] = small.reshape(len(b),d*d)
            trace[t:t+len(b)] += small.trace(axis1=1,axis2=2)
        require(norm <= (512 << 12)**2, "input Frobenius norm")
        # Each coordinate vector must have squared length below 2^51.
        # Short slices assure no overflow while checking the bound.
        diag = np.zeros(P,dtype=np.int64)
        for j in range(0,d*d,512):
            u = data[:,j:j+512]
            diag += np.sum(u*u,axis=1)
            require(diag.max() < (1 << 51), "Gram entry bound")
        gram += exact_product(data,data.T,use_int)
        print(f"Charge {h}, compression {n} to {d}, passed.",flush=True)
    require(dim <= 676 and len(matrices) == 12, "total size")
    err = gram - np.eye(P,dtype=np.int64)*(bnd*bnd)
    norm_g, norm_t = sqnorm(err), sqnorm(trace)
    print("Squared Gram error numerator over 2^96:", norm_g)
    print("Squared trace norm numerator over 2^48:", norm_t)
    require(16*norm_g < bnd**4 and 16*norm_t < bnd**2, "separation bounds")


def verify(use_int=False):
    with np.load(ROOT/'witness.npz',allow_pickle=False) as cert:
        resolve = load()
        try:
            raw,maps,rows = build(resolve)
        finally:
            resolve.close()
        print(f"Rebuilt {len(rows)} Gram entries.",flush=True)
        cols = columns(raw)
        require(len(cols) == len(DIMS), "block count")
        check_ranks(cols, dict(zip(cols,DIMS)))
        coefs = {h: reference_kernel(c,r,cert,j)
                 for j,((h,c),r) in enumerate(zip(cols.items(),DIMS))}
        matrices,top = expand_maps(raw,maps,coefs)
        print("Verified reference kernels.",flush=True)
        w = transform(rows,top,cert)
    print("Checked the change of parameters.",flush=True)
    verify_separator(matrices,top,w,use_int)
    print("The separation and transfer checks passed.")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--integer"]):
        raise SystemExit("usage: python separation.py [--integer]")
    verify(bool(sys.argv[1:]))
