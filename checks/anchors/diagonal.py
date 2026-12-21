"""Check the 637 x 539 diagonal rounding bounds from the Lean data files.

This is an external arithmetic check. It uses neither the fitted floating
point matrices nor any file produced during the search for the witnesses.
Run with Python 3.10 or later and gmpy2. No files are written.
"""

from math import isqrt
from pathlib import Path
import re

from gmpy2 import mpz, pack, unpack

SOURCE = Path(__file__).resolve().parents[2] / "lean" / "Sic4"
WIDTH = 416
N = 539
SIZES = (242, 222, 176, 156, 121, 84, 99, 79, 58, 68, 51, 44)
RANKS = (70, 70, 70, 70, 70, 70, 70, 70, 57, 58, 48, 40)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def source(name):
    return (SOURCE / ("Anchor" + name + ".lean")).read_text(encoding="utf-8")


def literals(text, n):
    numbers = [int(s, 16) for s in re.findall(r"0x[0-9a-fA-F]+", text)]
    require(len(numbers) == n, f"Expected {n} integers, found {len(numbers)}")
    return numbers


def digits(z, width, n, bias=0):
    require(z.bit_length() <= width * n, "Unexpected high bits")
    mask = (1 << width) - 1
    return [((z >> (width * j)) & mask) - bias for j in range(n)]


def coefficients(code):
    radical = isqrt((1 + 4 * (code & 1)) << 160)
    den = 1 + ((code >> 1) & 8191)
    require(4320 % den == 0, "Inexact denominator")
    factor = radical * (4320 // den)
    length = (code >> 14) & 255
    row = []
    for item in digits(code >> 22, 49, length):
        position = item & 1023
        require(position < N, "Bad parameter index")
        row.append((position, factor * ((item >> 10) - (1 << 38))))
    return row


def linear_form(y, table, rows):
    # Collect equal selectors before distributing the sparse coefficients.
    weights = {}
    for r, u in enumerate(y):
        if u:
            for s, w in enumerate(y):
                t = table[r][s]
                weights[t] = weights.get(t, 0) + u*w
    form = [0]*N
    for t, w in weights.items():
        for j, a in rows[t]:
            form[j] += w*a
    return form


def verify():
    data, selects = source("QueryRows").split("def rowNumber", 1)
    rows = [coefficients(z) for z in literals(data, 11792)]
    blocks = source("PivotData").split("namespace Sic4.Anchor.Pivots.B")[1:]
    require(len(blocks) == 12, "Invalid block count")
    selectors = selects.split("private def selectors")[1:]
    require(len(selectors) == 12, "Invalid selector count")
    proposed = literals(source("DiagDigitsDataA"), 637)
    # Subtract the repeated input bias before multiplying an entire row.
    ones = ((mpz(1) << (WIDTH*N)) - 1) // ((mpz(1) << WIDTH) - 1)
    param = [pack([mpz(x) for x in digits(z, 99, N)], WIDTH) - (ones << 98)
             for z in literals(source("Parameters"), N)]
    bound = mpz(1) << (WIDTH-1)
    den = 4320 << 224
    largest = 0
    count = 0
    for b, (n, rank) in enumerate(zip(SIZES, RANKS)):
        block = blocks[b]
        require(block.startswith(str(b) + "\n") and selectors[b].startswith(str(b) + " "),
                "Unexpected block order")
        shift_code, = literals(block.split("def shiftCode")[1].split("def xCode")[0], 1)
        shift = digits(shift_code, 5, n)
        codes = literals(block.split("def yCode")[1].split("def data")[0], n)
        kernel = [digits(z, 41, n-rank, 1 << 40) for z in codes]
        selected = [digits(z, 14, n) for z in literals(selectors[b], n)]
        for col in zip(*kernel):
            y = [u << j for u, j in zip(col, shift)]
            form = linear_form(y, selected, rows)
            # Every digit of the signed product plus bias must be in range.
            require((sum(map(abs, form)) << 98) < bound, "Carry bound")
            total = ones*bound + sum(q*t for q, t in zip(form, param))
            values = unpack(total, WIDTH)
            require(len(values) == N, "Output width")
            actual = digits(proposed[count], 96, N, 1 << 40)
            error = max(abs(int(z - bound) - den*m) for z, m in zip(values, actual))
            require(error <= den//2, f"Rounding error at measurement {count}")
            largest = max(error, largest)
            count += 1
    require(count == 637, "Invalid measurement count")
    print(f"Checked {count*N} diagonal entries in {count} rows.")
    print("Maximum integer residual", largest)
    print("Allowed residual", den//2)


if __name__ == "__main__":
    verify()
