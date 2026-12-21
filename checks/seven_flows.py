"""Classify the remaining unrestricted sums for seven marked triples.

Run with Python 3.10 or later. This does not evaluate these six sums.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_flow16 import canonical, degrees, oriented, require, transpose


EXPECTED = (
    "0300 0050 1004 2200",
    "0300 0006 1300 2040",
    "00003 00003 02010 31000 00330",
    "00003 00003 03000 30100 00240",
    "00003 10020 10020 10003 03300",
    "00004 10020 20010 10002 03300",
)


def remaining():
    found = set()
    for n in (4, 5, 6):
        for deg in degrees(n, 21):
            d = sum(deg)
            if d <= 16 or d-2*max(deg) > 7:
                continue
            for g in oriented(deg):
                u, v = canonical(g), canonical(transpose(g))
                if u != v:
                    found.add(min(u, v))
    return found


if __name__ == "__main__":
    require(remaining() == {bytes(map(int, x.replace(" ", ""))) for x in EXPECTED})
    print("Verified the six remaining reversal pairs for words of length seven.")
