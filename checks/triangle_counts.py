"""Count triples over the nine-element field in both reference arrays."""

from collections import Counter
from itertools import combinations

from field81 import k, model


def check(x):
    # The implementation returns jG in a diagonal gauge with j in F9.
    # This has the same rational triples as G.
    a = model(k, x=x)
    vertices = range(16)
    faces = set()
    for r, s, t in combinations(vertices, 3):
        value = int(k.mul[k.mul[a[r, s], a[s, t]], a[t, r]])
        if value < 9:
            faces.add((r, s, t))

    edge_counts = Counter(sum(r in face and s in face for face in faces)
                          for r, s in combinations(vertices, 2))
    link_counts = Counter(sum(r in face for face in faces) for r in vertices)
    assert len(faces) == 112
    assert edge_counts == {2: 96, 6: 24}
    assert link_counts == {21: 16}
    print(f"Reference parameter {x}. 112 triples, 21 at each label.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for parameter in (9, int(k.mul[3, k.inv[9]])):
        check(parameter)
