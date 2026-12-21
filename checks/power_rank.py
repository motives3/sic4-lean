"""Verify the entrywise-power claim on both standard models only."""
from field81 import K, model
import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions.")

f = K()
for sign in (3, 6):
    x = int(np.flatnonzero(f.mul[np.arange(81), np.arange(81)] == f.add[2, sign])[0])
    T = model(f, x=x)
    G = f.mul[T, f.inv[3]]
    G[0, 1:] = 1
    G[1:, 0] = 2
    assert np.all(f.mul[G, G.T] == 2-np.eye(16, dtype=int))
    powers = np.ones_like(G)
    for _ in range(40):
        powers = f.mul[powers, G]
    assert np.all(powers == 1)
    print("Standard model with x^2 encoded as", f.add[2, sign], "passed.")
