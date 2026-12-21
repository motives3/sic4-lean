"""Exact projection test in the proof of three-row descent over F81."""
from field81 import K
import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions.")

f = K()
mul, add, neg, inv = f.mul, f.add, f.neg, f.inv
u = np.arange(81)
square = np.isin(u, mul[u, u])
assert square.sum() == 41
columns = np.array([(1, i, j) for i in u[1:] for j in u[1:]], dtype=int)
rows = neg[inv[columns]]


def dot(A, B):
    return add[add[mul[A[:, 0, None], B[:, 0]], mul[A[:, 1, None], B[:, 1]]],
               mul[A[:, 2, None], B[:, 2]]]


def rowdot(A, B):
    t = mul[A, B]
    return add[add[t[:, 0], t[:, 1]], t[:, 2]]


def check(opposite=False):
    pivots = 0
    pair_count = np.zeros(5 if opposite else 4, dtype=int)
    exceptional_sums = []
    for t in range(1, 81):
        H = np.array([[1, 1, 1], [2, 1, t], [2, neg[inv[t]], 1]])
        F = f.inverse(H)
        if F is None:
            assert add[1, add[neg[t], inv[t]]] == 0
            continue
        assert np.array_equal(f.dot(F, H), np.eye(3))
        pivots += 1
        A = dot(rows, F.T)
        assert np.array_equal(dot(A, H.T), rows)
        p = add[1, neg[rowdot(A, columns)]]
        w = add[1, mul[p, add[1, neg[p]]]]
        if opposite:
            # Ratios -1: consider both equal and different roots for p.
            # The rational gauge need not have identical last row factors.
            ids = np.flatnonzero(w == 0)
            i, j = np.triu_indices(len(ids), k=1)
            i, j = ids[i], ids[j]
            ab = rowdot(A[i], columns[j])
            ba = rowdot(A[j], columns[i])
            mask = (add[mul[ab, ba], mul[p[i], p[j]]] == 2)
            mask &= (p[i] == p[j]) | ((ab == 0) & (ba == 0))
            pairs = list(zip(i[mask], j[mask]))
        else:
            eligible = (p != 0) & (p != 1) & (~square[w])
            # Solve A_i b_j=0 for one free coordinate of b_j=(1,x,y).
            # When both coefficients vanish the constant term is nonzero.
            pairs = []
            for h in (1, 2):
                use = eligible & (A[:, h] != 0)
                if h == 1:
                    use &= (A[:, 2] == 0)
                i = np.repeat(np.flatnonzero(use), 80)
                other = np.tile(u[1:], use.sum())
                found = mul[neg[add[A[i, 0], mul[A[i, 3-h], other]]], inv[A[i, h]]]
                x, y = (other, found) if h == 2 else (found, other)
                j = (x - 1) * 80 + y - 1
                keep = (found != 0) & (j > i)
                i, j = i[keep], j[keep]
                assert not rowdot(A[i], columns[j]).any()
                keep = eligible[j] & (mul[p[i], p[j]] == 2) & (rowdot(A[j], columns[i]) == 0)
                pairs.extend(zip(i[keep], j[keep]))
        if not pairs:
            continue
        assert len(set(pairs)) == len(pairs)
        candidates = np.flatnonzero(p != 0)
        ij = np.array(pairs).ravel()
        z = dot(A[ij], columns[candidates])
        y = dot(A[candidates], columns[ij]).T
        zz = mul[z, y]
        pp = mul[p[ij, None], p[candidates]]
        e = add[add[1, zz], pp]
        s = mul[w[ij], inv[add[w[ij], 2]]]
        good = ((z == 0) == (y == 0)) & (mul[e, e] == mul[s[:, None], mul[zz, pp]])
        if opposite:
            # For nonzero z,y the quantity p_i p_h z y is a nonsquare.
            good &= (z == 0) | (~square[mul[zz, pp]])
        totals = (good[::2] & good[1::2]).sum(axis=1)
        assert totals.max() < len(pair_count)
        pair_count += np.bincount(totals, minlength=len(pair_count))
        for idx in np.flatnonzero(totals == 4):
            keep = good[2*idx] & good[2*idx+1]
            # Each retained projection would have to occur twice.
            projected = list(pairs[idx]) + list(candidates[keep])
            assert len(projected) == 6 and len(set(projected)) == 6
            value = 0
            for label in projected:
                value = add[value, neg[p[label]]]
            assert value != 1
            exceptional_sums.append(int(value))
    print("Opposite ratios:", opposite, "pivots:", pivots, "pairs by #candidates:", pair_count)
    assert pivots == 78
    if opposite:
        assert list(pair_count) == [5922, 1728, 552, 144, 24]
        assert sorted(exceptional_sums) == [4]*12 + [7]*12
    else:
        assert list(pair_count) == [792, 576, 216, 48]


if __name__ == "__main__":
    check()
    check(opposite=True)
