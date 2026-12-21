"""Exclude a positive five-set in a nontrivial comparison of marked squares.

Run with Python 3.10 or later. See proofs/square-rigidity.md for the
degree and splitting conditions. No input files or third-party packages.
"""
import itertools as it
from collections import Counter

EDGES = list(it.combinations(range(5), 2))


def bits(xs):
    return sum(1 << x for x in xs)


def members(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x -= b


def check(ok):
    if not ok:
        raise AssertionError("certificate mismatch")


def profiles():
    """Sorted vertex degrees, then lexicographic representatives within tied degrees."""
    # The upper bound from d_ij >= 5 is m_ij <= 11-5.
    valid_perms = {}
    def tuples(prefix, remainder):
        if len(prefix) == 10:
            if remainder == 0:
                yield prefix
            return
        for n in range(min(remainder, 6)+1):
            yield from tuples(prefix+(n,), remainder-n)
    for m in tuples((), 11):
        degrees = tuple(sum(n for e,n in zip(EDGES,m) if i in e) for i in range(5))
        if tuple(sorted(degrees)) != degrees:
            continue
        if not all(5 <= degrees[i]+degrees[j]-2*n <= 9 for (i,j),n in zip(EDGES,m)):
            continue
        if degrees not in valid_perms:
            valid_perms[degrees] = [
                [EDGES.index(tuple(sorted((perm[i],perm[j])))) for i,j in EDGES]
                for perm in it.permutations(range(5))
                if all(degrees[perm[i]] == degrees[i] for i in range(5))
            ]
        if any(tuple(m[k] for k in perm) < m for perm in valid_perms[degrees]):
            continue
        yield m


def row_domains(m):
    """Fixed five positive anchors. Exterior x has precisely two negative spokes E[x]."""
    E = [bits(e) for e,n in zip(EDGES,m) for _ in range(n)]
    A = [bits(x for x,t in enumerate(E) if t>>i&1) for i in range(5)]
    D = [[(r^s).bit_count() for r in A] for s in A]
    domains = []
    for x,p in enumerate(E):
        candidates = []
        neg_pairs = [(i,j) for i,j in EDGES if (p>>i ^ p>>j)&1]
        for u in range(1<<11):
            if u>>x&1:
                continue
            d = []
            for i,a in enumerate(A):
                h = 2+(a^u).bit_count()
                d.append(16-h if p>>i&1 else h)
            if min(d)<5 or max(d)>9:
                continue
            if any(d[i]+d[j]+D[i][j]>22 for i,j in neg_pairs):
                continue
            candidates.append((u,d))
        domains.append(candidates)
    return E,A,domains


def compat(E,domains):
    """Pairwise compatibility, with both directions stored as finite bit sets."""
    table = {}
    for x,y in it.combinations(range(11),2):
        delta = E[x]^E[y]
        p = delta.bit_count()
        fwd = [0]*len(domains[x])
        rev = [0]*len(domains[y])
        for a,(u,d) in enumerate(domains[x]):
            sign = u>>y & 1
            mixed = list(members(delta^(31*sign)))
            for b,(v,e) in enumerate(domains[y]):
                if (v>>x & 1) != sign:
                    continue
                h = (u^v).bit_count() + p
                dxy = 16-h if sign else h
                if not 5<=dxy<=9:
                    continue
                if any(d[i]+e[i]+dxy>22 for i in mixed):
                    continue
                if not delta and not sign:
                    # Positive five-set comprising x,y and the three common anchors.
                    if any((t&~E[x]).bit_count()+(u>>z&1)+(v>>z&1) not in (2,3)
                           for z,t in enumerate(E) if z not in (x,y)):
                        continue
                fwd[a] |= 1<<b
                rev[b] |= 1<<a
        table[x,y] = fwd
        table[y,x] = rev
    return table


def reject_full(g):
    """Use all exterior triangles, then all positive five-sets. g has 16 complete rows."""
    D = []
    for i,r in enumerate(g):
        row = []
        for j,s in enumerate(g):
            check((r>>j&1) == (s>>i&1))
            h = (r^s).bit_count()
            d = 16-h if r>>j&1 else h
            check(5<=d<=9 if i!=j else d==0)
            row.append(d)
        D.append(row)

    def neg(i,j,k):
        return ((g[i]>>j)^(g[j]>>k)^(g[k]>>i))&1

    for i,j,k in it.combinations(range(5,16),3):
        if neg(i,j,k) and D[i][j]+D[j][k]+D[k][i]>22:
            return "degree"
    for Y in it.combinations(range(16),5):
        i = Y[0]
        if all(not neg(i,j,k) for j,k in it.combinations(Y[1:],2)):
            for v in range(16):
                if v not in Y and sum(neg(i,q,v) for q in Y[1:]) not in (2,3):
                    return "split"
    raise AssertionError(("surviving graph", g))


def check_profile(m):
    E,A,domains = row_domains(m)
    table = compat(E,domains)
    stats = Counter()

    def rec(todo,live):
        stats["nodes"] += 1
        if not todo:
            g = [a<<5 for a in A]
            g += [E[x]+(domains[x][u.bit_length()-1][0]<<5) for x,u in enumerate(live)]
            stats[reject_full(g)] += 1
            return
        x = min(todo,key=lambda i:live[i].bit_count())
        rest = [y for y in todo if y != x]
        for a in members(live[x]):
            new = live[:]
            new[x] = 1<<a
            for y in rest:
                new[y] &= table[x,y][a]
                if not new[y]:
                    break
            else:
                rec(rest,new)
    rec(list(range(11)),[(1<<len(r))-1 for r in domains])
    return stats


def positive_five():
    by_size = Counter()
    total = Counter()
    for m in profiles():
        by_size[max(m)] += 1
        s = check_profile(m)
        total.update(s)
        print("".join(map(str,m)),s["nodes"],s["degree"],s["split"],flush=True)
    check(by_size == Counter({2:48,3:50}))
    check(total == Counter(nodes=70479, degree=3848, split=360))
    print("Profiles by largest multiplicity", sorted(by_size.items()))
    print("Overall",sorted(total.items()))


if __name__ == "__main__":
    positive_five()
