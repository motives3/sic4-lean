"""Two determinant tests for the four repeated pairs in characteristic three.

See ../proofs/eleven_differences.md. Variables are ordered K, N, X, Z, rho, A.
"""
from itertools import permutations, product


def rows(K, N, X, Z, rho, A):
    """Five marked equations in columns s_e, s_b, h, g, 1."""
    S, e, b, Y = K*K, 1-K, -1-K, X-1
    tau = X-S
    chi = S-1
    zero = 0*K
    Q = Z*(rho*Z-1) - rho**2
    T0 = rho-Z-1
    Jn = -rho**2*T0*Y**2
    H = 1+A
    M = Y+chi*A
    Gm = tau*X*Y + N*(chi*H*tau + M*(S*H-M+1))
    result = [[zero, zero, -Q*chi**2*tau, -Q*chi*Gm, Jn-Q*chi**2*(rho-1)]]
    for slot, (c, f, sign) in enumerate([(e, b, -1), (b, e, 1)]):
        Dc = X*(1+c*K) + S*c**2
        sq = [zero, zero, zero, zero, Q*f**2*(1+c*K)*(rho-1) - Jn]
        sq[slot] = Q*f**2*Dc
        result.append(sq)
        Gc = (X+c*K)*X*Y - N*((c*K*H+M)**2 + (X+c*K)*H - M)
        # Acn = rho*Ac, Bcn = rho*Y*K*Bc.
        Acn = rho + (c*K+Y)*(rho-1) + sign*c*A
        Bcn = ((c*K + Y - N*(Z-1)*H)*rho*Y + (X+Y)*(Acn-rho)*Y
               - A*(S-Y)*((c*K+Y)*N*(Z-1)*rho
                          - (c*K+Y-sign*c*A)*(Y-N*(Z-1)*rho)))
        row = [zero, zero,
               Y*(-chi*K*Acn + c*rho*Dc),
               chi*K*Bcn - c*rho*Y*Gc,
               -rho*Y*K**3*(rho-1) - rho*chi*c*S*T0]
        row[slot] = Y*(chi*K*Acn + rho*(chi*f*tau - f*Dc))
        result.append(row)
    return result


def rank_rows(K, N, X, Z, rho, A):
    """Remainders in columns se+sb+h, g, se*sb-h**2, h*g, g**2."""
    chi, Y = K*K-1, X-1
    zero = 0*K
    phi = [Y*(X+Y)-N*(rho+1), -N*(rho+1)*(X+Y), N*Y, -N*N*(rho+1)]
    psi = [N*Y*p for p in (Y-(X+chi)*A, X, -N*(1+A), N)]
    linear = [zero, N*Y]
    divisor = [X*Y, N, X*N, zero]  # Omit the leading coefficient N**2.

    def rem(a, b, sign):
        # Three pseudo-division steps give N**6 times the ordinary remainder.
        coeff = [zero]*7
        for (i, p), (k, q) in product(enumerate(a), enumerate(b)):
            coeff[i+k] = coeff[i+k] + sign*p*q
        for j in (6, 5, 4):
            high = coeff.pop()
            coeff = [c*N**2 for c in coeff]
            for t, dt in enumerate(divisor):
                coeff[j-4+t] = coeff[j-4+t] - high*dt
        return coeff

    cols = (rem(phi, linear, 1), rem(phi, psi, -1), rem(linear, linear, 1),
            rem(linear, psi, -1), rem(psi, psi, -1))
    return list(map(list, zip(*cols)))


def determinant(mat):
    acc = 0*mat[0][0]
    for perm in permutations(range(len(mat))):
        inv = sum(a > b for i, a in enumerate(perm) for b in perm[i+1:])
        prod = (-1)**inv
        for row, j in zip(mat, perm):
            if not row[j]:
                break
            prod = prod*row[j]
        else:
            acc += prod
    return acc


def rank_minors(K, N, X, Z, rho, A):
    """Signed maximal minors divided by a unit N^30 Y^7, in polynomial rings."""
    mat = rank_rows(K, N, X, Z, rho, A)
    den = N**30*(X-1)**7
    out = []
    for i in range(5):
        minor = (-1)**i * determinant([row[:i]+row[i+1:] for row in mat])
        val = minor // den
        assert val * den == minor
        out.append(val)
    return out


def rank_condition(K, N, X, Z, rho, A):
    """Combine the mixed quadratic row with the rank-one conditions."""
    _, u, _, h, g = rank_minors(K, N, X, Z, rho, A)
    _, _, H, G, C = rows(K, N, X, Z, rho, A)[0]
    return u*C + h*H + g*G


def polynomial_ring():
    from flint import nmod_mpoly_ctx
    return nmod_mpoly_ctx.get(("K", "N", "X", "Z", "rho", "A"), 3)


def condition():
    """Determinant of the five marked equations."""
    return determinant(rows(*polynomial_ring().gens()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    args = polynomial_ring().gens()
    for name, f in [("Marked", condition()), ("Rank", rank_condition(*args))]:
        print(name, "determinant degrees", f.degrees(), "terms", len(f))
