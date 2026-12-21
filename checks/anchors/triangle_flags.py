"""Real Gram matrices of diagrams with three ordered, distinct anchors.

A directed edge i -> j contributes H[i,j] = sqrt(5) G[i,j], including
H[i,i] = sqrt(5).  A diagram is evaluated by summing independently over
the sixteen choices for each non-anchor vertex.  Thus an auxiliary label
may coincide with an anchor or with another auxiliary label.

Within a block the outgoing minus incoming degrees agree on the anchors
and vanish elsewhere.  Gluing one diagram to the reverse of another gives
a balanced graph.  Only the real part of its unrestricted graph sum is
needed.  The Gram difference is taken relative to a fixed reference SIC,
so universal constant terms cancel.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product

import numpy as np
from gmpy2 import mpq


def _spokes(incoming, outgoing):
    """Signed multiplicities on the three arcs from anchors to one vertex."""
    for x in range(-outgoing, incoming + 1):
        for y in range(-outgoing, incoming + 1):
            t = (x, y, incoming - outgoing - x - y)
            if sum(max(0, k) for k in t) == incoming:
                yield t


def _interiors():
    """Enumerate the auxiliary vertices and all edges touching them."""
    yield (), 0
    for degree in range(3, 6):
        for x in _spokes(degree, degree):
            yield (x,), 0

    # With two auxiliary vertices of semidegrees a and b, joined by t
    # parallel arcs, the edge cost is 2(a+b)-t.  Direct the arcs from the
    # first to the second.  Under our budget no disconnected pair fits.
    for t in range(1, 4):
        for a in range(3, 5):
            for b in range(3, 5):
                if 2 * (a + b) - t > 11:
                    continue
                for x in _spokes(a, a - t):
                    for y in _spokes(b - t, b):
                        yield (x, y), t


def _boundary(budget):
    """Signed edge counts in the cyclic order 01, 12, 20."""
    for x in range(-budget, budget + 1):
        r = budget - abs(x)
        for y in range(-r, r + 1):
            s = r - abs(y)
            for z in range(-s, s + 1):
                yield x, y, z


def diagrams():
    """Return the sixteen ordered charge blocks used for the Gram test.

    The degree cap, the range of internal multiplicities, the charge
    convention and the minimum block size specify the chosen test set.
    No assertion of completeness among all diagrams is needed.
    """
    blocks = defaultdict(list)
    for spokes, t in _interiors():
        n = 3 + len(spokes)
        core = np.zeros((n, n), dtype=np.int64)
        for j, v in enumerate(spokes, start=3):
            for i, count in enumerate(v):
                if count >= 0:
                    core[i, j] = count
                else:
                    core[j, i] = -count
        if t:
            core[3, 4] = t
        charge = (core.sum(axis=1) - core.sum(axis=0)).tolist()
        if any(charge[3:]):
            raise ValueError("unbalanced auxiliary vertex")
        for a, b, c in _boundary(11 - int(core.sum())):
            h = (charge[0] + a - c, charge[1] + b - a, charge[2] + c - b)
            if h[0] < h[1] or h[1] < 0:
                continue
            graph = core.copy()
            for i, count in enumerate((a, b, c)):
                j = (i + 1) % 3
                if count >= 0:
                    graph[i, j] = count
                else:
                    graph[j, i] = -count
            blocks[h].append(graph)
    result = {h: seq for h, seq in sorted(blocks.items()) if len(seq) >= 24}
    if len(result) != 16 or sum(len(s) * (len(s) + 1) // 2 for s in result.values()) != 109747:
        raise ValueError("unexpected charge blocks")
    return result

def _glue(left, right):
    """Sum a product of two evaluations with the second conjugated."""
    a, b = len(left), len(right)
    n = a + b - 3
    graph = np.zeros((n, n), dtype=np.int64)
    graph[:a, :a] = left
    second = [0, 1, 2, *range(a, n)]
    graph[np.ix_(second, second)] += right.T
    if not np.array_equal(graph.sum(axis=0), graph.sum(axis=1)):
        raise ValueError("charge mismatch")

    # The anchors are distinct, so H[i,j] H[j,i] = 1 there.  This
    # cancellation precedes inclusion-exclusion.  It would be invalid
    # for free indices, which can coincide under a label assignment.
    anchors = graph[:3, :3]
    anchors -= np.minimum(anchors, anchors.T)
    return graph


@lru_cache(maxsize=None)
def _reindexings(n):
    """Flattened indices for two vertex colors and optional reversal."""
    grid = np.arange(n * n).reshape(n, n)
    result = []
    for p, q in product(permutations(range(3)), permutations(range(3, n))):
        order = p + q
        a = grid[np.ix_(order, order)]
        result.append(a.ravel())
        result.append(a.T.ravel())
    return np.array(result)


def _key(graph):
    # A simultaneous permutation acts bijectively on the assignment set
    # provided it preserves the anchor set.  Reversing all arcs conjugates
    # the sum, preserving its real part.
    entries = graph.astype(np.uint8, copy=False).ravel()
    return min(r.tobytes() for r in entries[_reindexings(len(graph))])


def _pairs(raw):
    """Index the lower triangles in row order, reusing equivalent queries."""
    index, maps, queries = {}, {}, []
    for h, seq in raw.items():
        numbers = []
        for i, left in enumerate(seq):
            for right in seq[:i+1]:
                graph = _glue(left, right)
                key = _key(graph)
                if key not in index:
                    index[key] = len(queries)
                    queries.append(graph)
                numbers.append(index[key])
        maps[h] = numbers
    if len(queries) != 11792:
        raise ValueError("unexpected number of distinct anchor queries")
    return maps, queries


# The Mobius coefficients for partitions of three anchors.
_PARTITIONS = (
    (1, (0, 1, 2)),
    (-1, (0, 0, 1)),
    (-1, (0, 1, 0)),
    (-1, (0, 1, 1)),
    (2, (0, 0, 0)),
)


def _quotient(graph, partition):
    """Identify only the prescribed anchors, retaining every other vertex."""
    k = max(partition) + 1
    n = k + len(graph) - 3
    ids = [*partition, *range(k, n)]
    incidence = np.eye(n, dtype=np.int64)[ids]
    out = incidence.T @ graph @ incidence
    # The resolver uses the unit-diagonal G, with the entire H-to-G
    # conversion accounted for outside the graph, including these loops.
    np.fill_diagonal(out, 0)
    if n > 7 or out.max() > 9 or out.min() < 0:
        raise ValueError("graph outside the resolver format")
    return ''.join(str(v) for v in out.flat), int(out.sum())


def build(resolve):
    """Return (raw, maps, rows) for the real triangle Gram differences.

    The callback resolve(keys) receives a list of row-major digit strings
    for balanced adjacency matrices.  For degree c its result represents
    5**(c//2) times the real unrestricted graph sum on G, modulo constants,
    in a common basis.  Each output row here is a pair (is_sqrt5, coeffs).
    Multiply the rational linear combination by sqrt(5) exactly when the
    flag is true.  The basis variables stand for the differences between
    the SIC being tested and the reference SIC.

    For a fixed h, take the rows at maps[h] in lower-triangular row order
    and reflect across the diagonal.  The result is the difference of the
    real Gram matrices of the evaluation rows indexed by raw[h].
    """
    raw = diagrams()
    maps, queries = _pairs(raw)
    keys, factors = [], []
    for graph in queries:
        d = int(graph.sum())
        for mu, partition in _PARTITIONS:
            key, c = _quotient(graph, partition)
            keys.append(key)
            # d counts the H factors before any identifications.  Each
            # contributes sqrt(5), including factors which become loops.
            factors.append(mu * 5 ** (d // 2 - c // 2))

    reduced = resolve(keys)
    if len(reduced) != len(keys):
        raise ValueError("resolver returned the wrong number of rows")
    rows = []
    for i, graph in enumerate(queries):
        row = defaultdict(mpq)
        start = i * len(_PARTITIONS)
        for j in range(start, start + len(_PARTITIONS)):
            for key, coefficient in reduced[j].items():
                row[key] += factors[j] * coefficient
        odd = bool(int(graph.sum()) % 2)
        rows.append((odd, {k: v for k, v in row.items() if v}))
    return raw, maps, rows
