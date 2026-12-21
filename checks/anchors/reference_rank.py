"""An upper bound on the real ranks of the reference evaluation matrices.

All computations use the numerators in Z[q,t], where q^2 = 5 and
t^2 = 2+q.  The common denominator 4^11 has no effect on rank.
"""

from math import isqrt, prod

import numpy as np

if __package__:
    from .reference import conjugate_pairs
else:
    from reference import conjugate_pairs


def _multiply(u, v):
    """Broadcast multiplication of exact integer coordinates in 1,q,t,qt."""
    a, b, c, d = np.moveaxis(u, -1, 0)
    x, y, z, w = np.moveaxis(v, -1, 0)
    constant = c*z + 5*d*w
    linear = c*w + d*z
    return np.stack((
        a*x + 5*b*y + 2*constant + 5*linear,
        a*y + b*x + constant + 2*linear,
        a*z + c*x + 5*(b*w + d*y),
        a*w + b*z + c*y + d*x,
    ), axis=-1)


def _small_basis(block):
    """Find spanning column indices by division-free elimination.

    These blocks have at most four columns each.  Every pivot multiplies
    all the remaining columns by a nonzero field element and subtracts
    a multiple of the pivot column.  The selected original columns span.
    """
    work = block.astype(object)
    keep = []
    for j in range(work.shape[1]):
        active = np.flatnonzero(np.any(work[:, j] != 0, axis=-1))
        if not len(active):
            continue
        keep.append(j)
        if j + 1 == work.shape[1]:
            break
        i = active[0]
        rest = work[:, j + 1:]
        rest[:] = (_multiply(work[i, j], rest)
                   - _multiply(work[:, j:j + 1], rest[i]))
    return keep


def _span(matrix, pairs):
    """Use conjugation only to propose groups of columns.

    Each actual rank bound is checked by exact elimination on the input
    matrix.  Possible charge-dependent phases do not need to be known.
    """
    keep = []
    for i, j in enumerate(pairs):
        if j < i:
            continue
        orbit = [i] if j == i else [i, j]
        group = orbit + [k + 70 for k in orbit]
        keep.extend(group[k] for k in _small_basis(matrix[:, group, :]))
    return matrix[:, keep, :]


def _root(x, p):
    """Return one square root modulo p, if one exists, for p = 5 mod 8."""
    x = x % p
    a = pow(x, (p + 3) // 8, p)
    if a*a % p != x:
        a = a * pow(2, (p - 1) // 4, p) % p
    return a if a*a % p == x else None


def _split_primes():
    """Deterministic sieve and four distinct evaluation maps per prime."""
    first = 1_000_000_000
    stop = first + 200_000
    sieve = bytearray(b'\x01') * (stop - first)
    for divisor in range(2, isqrt(stop - 1) + 1):
        start = (-first) % divisor
        sieve[start::divisor] = bytes(len(range(start, len(sieve), divisor)))
    for p in range(first + 5, stop, 8):
        if not sieve[p - first]:
            continue
        q = _root(5, p)
        if not q:
            continue
        a, b = _root(2 + q, p), _root(2 - q, p)
        if not a or not b:
            continue
        embeddings = [(q, a), (q, p - a), (p - q, b), (p - q, p - b)]
        yield p, embeddings


def _bounded_rank_mod(matrix, r, p, q, t):
    """Test rank <= r at one of the four reductions modulo p.

    All factors have already been reduced into [0,p).  Since p < 2^30,
    the four-term dot product is below 2^62, and no elimination product
    or difference reaches 2^60 in absolute value.
    """
    weights = np.array([1, q, t, q*t % p], dtype=np.int64)
    work = (matrix @ weights) % p
    rows, cols = work.shape
    k = 0
    for j in range(cols):
        if k + min(rows - k, cols - j) <= r:
            return True
        pivots = np.flatnonzero(work[k:, j])
        if not len(pivots):
            continue
        if k == r:
            return False
        i = k + pivots[0]
        if i != k:
            work[[k, i], :] = work[[i, k], :]
        pivot = work[k, j]
        below = work[k + 1:, j + 1:]
        below[:] = (pivot * below - work[k + 1:, j:j + 1] * work[k, j + 1:]) % p
        k += 1
    return True


def _squared_bound(matrix, size):
    """A squared Hadamard bound valid at all four complex embeddings."""
    # |q| < 3 and |t| < 3 even when t is imaginary.  Python integer
    # arithmetic avoids overflow in the row sums and in their product.
    bounds = abs(matrix.astype(object)) @ np.array([1, 3, 3, 9], dtype=object)
    norms = (bounds * bounds).sum(axis=1).tolist()
    return prod(sorted(norms, reverse=True)[:size])


def _upper_bound(matrix, r, h):
    if min(matrix.shape[:2]) <= r:
        return
    bound = _squared_bound(matrix, r + 1)
    modulus = 1
    for p, embeddings in _split_primes():
        reduced = matrix % p
        for q, t in embeddings:
            if not _bounded_rank_mod(reduced, r, p, q, t):
                raise ValueError(f"reference rank exceeds {r} in block {h} modulo {p}")
        modulus *= p
        if modulus * modulus > bound:
            return
    raise ArithmeticError("insufficient product of splitting primes")


def check_ranks(cols, limits):
    """Verify each specified rank upper bound.  Raise on any failure.

    The elements 1,q,t,qt are independent over Q because 2+q has
    norm -1 in Q(q) and hence is not a square there.  For any minor
    of size r+1, the four evaluations above give zero modulo p.  The
    two signs of t separate the constant and linear terms in t and the
    two signs of q then separate both pairs of coefficients.  Thus the
    minor belongs to p Z[q,t] for each tested prime.  If nonzero, its
    absolute field norm is at least the fourth power of their product.
    This contradicts the Hadamard bound at all four complex embeddings
    once the product exceeds the bound for a single embedding.
    """
    pairs = tuple(conjugate_pairs())
    if (len(pairs) != 70 or set(pairs) != set(range(70)) or
            any(pairs[j] != i for i, j in enumerate(pairs))):
        raise ValueError("invalid involution on representatives")
    for h, r in limits.items():
        matrix = cols[h]
        if matrix.ndim != 3 or matrix.shape[1:] != (140, 4) or matrix.dtype != np.int64:
            raise ValueError(f"invalid reference matrix in block {h}")
        if not isinstance(r, (int, np.integer)) or r < 0:
            raise ValueError(f"invalid rank bound in block {h}")
        _upper_bound(_span(matrix, pairs), int(r), h)
