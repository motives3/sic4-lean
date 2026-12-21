"""Exact reduction of real SIC graph differences.

Run 'python reduce_graphs.py' to reconstruct the rank identities. Import
load() for batch queries. This requires gmpy2 and a C++17 compiler.

For an adjacency matrix A with d edges, define
    D_A = 5**(d//2) * Re(hom_A(G) - hom_A(G0)).
Both G and G0 are Gram matrices of sixteen unit vectors forming a SIC in
dimension four. Each homomorphism sum is over ALL maps into the sixteen
labels. Each directed edge i -> j contributes G[label(i), label(j)].

rank_rows.bin is a zlib stream of ASCII lines. After the format identifier
come 12,395 graph names, one per line, numbered starting at one. Then come
11,158 lines of the form 'rows columns graph'. The first two strings list
the five distinct row and column vertices of a minor, indexed from zero.
The graph is the monomial multiplying this determinant. Each graph string
lists the adjacency entries as decimal digits in row-major order. The
file contains no coefficients or results of Gaussian elimination.
"""

import heapq
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import zlib

from gmpy2 import mpq

ROOT = Path(__file__).resolve().parent
NAMES = 12_395
ROWS = 11_158


def _inputs():
    stream = zlib.decompressobj()
    raw = stream.decompress((ROOT / "rank_rows.bin").read_bytes(), 2_000_000)
    if not stream.eof or stream.unused_data or stream.unconsumed_tail:
        raise ValueError("invalid or oversized graph file")
    lines = raw.splitlines()
    if len(lines) != 1 + NAMES + ROWS or lines[0] != b"SIC4-POLYNOMIALS-1":
        raise ValueError("unexpected graph file layout")
    names = lines[1 : 1 + NAMES]
    if any(not name.isdigit() for name in names):
        raise ValueError("expected one graph per line")
    if any(len(line.split()) != 3 for line in lines[1 + NAMES :]):
        raise ValueError("expected two index lists and a graph")
    return names, lines[1 + NAMES :]


def _compile(folder):
    """Build in an isolated temporary directory on each invocation."""
    src = ROOT / "reduce_graphs.cpp"
    exe = Path(folder) / ("graphs.exe" if os.name == "nt" else "graphs")
    cxx = os.environ.get("CXX") or ("cl" if os.name == "nt" and shutil.which("cl") else "c++")
    env = None
    if Path(cxx).name.lower() in {"cl", "cl.exe"}:
        # A standalone MSVC installation may have cl on PATH but no SDK
        # environment. Use the vcvars script belonging to that compiler.
        if not os.environ.get("INCLUDE") or not os.environ.get("LIB"):
            compiler = Path(shutil.which(cxx)).resolve()
            setup = compiler.parents[6] / "Auxiliary" / "Build" / "vcvars64.bat"
            if not setup.is_file():
                raise RuntimeError("run in a Visual Studio Developer Command Prompt")
            result = subprocess.check_output(
                ["cmd.exe", "/d", "/c", "call", str(setup), ">nul", "&&", "set"],
                cwd=folder, encoding="mbcs",
            )
            env = dict(line.split("=", 1) for line in result.splitlines()
                       if "=" in line and not line.startswith("="))
        args = [cxx, "/nologo", "/O2", "/EHsc", "/std:c++17", "/Fe:graphs.exe", src]
    else:
        args = [cxx, "-O3", "-std=c++17", src, "-o", exe]
    subprocess.run(args, cwd=folder, check=True, env=env)
    return exe


def _coefficients(exe, names, mode, lines):
    data = b"\n".join(names + lines) + b"\n"
    out = subprocess.check_output([exe, mode], input=data).splitlines()
    if len(out) != len(lines):
        raise ValueError("wrong number of graph reductions")
    for line in out:
        terms = list(map(int, line.split()))
        if len(terms) % 2:
            raise ValueError("missing coefficient")
        row = {}
        for j, a in zip(terms[::2], terms[1::2]):
            if not 1 <= j <= NAMES or j in row or not a:
                raise ValueError("invalid column or coefficient")
            row[j] = mpq(a)
        yield row


def _basis(rows, names):
    # Higher total degree is eliminated first, breaking ties by larger ID.
    # A basis entry at i gives D_i as a linear combination of smaller terms.
    degree = [0] + [sum(map(int, name.decode("ascii"))) for name in names]
    priority = [(-d, -i) for i, d in enumerate(degree)]
    basis = {}
    for number, row in enumerate(rows, 1):
        queue = [priority[i] for i in row]
        heapq.heapify(queue)
        while queue:
            i = -heapq.heappop(queue)[1]
            if i not in row:
                continue
            c = row.pop(i)
            if i not in basis:
                basis[i] = {j: -a / c for j, a in row.items()}
                break
            for j, v in basis[i].items():
                if j not in row:
                    heapq.heappush(queue, priority[j])
                value = row.get(j, 0) + c * v
                if value:
                    row[j] = value
                else:
                    del row[j]
        else:
            raise ValueError(f"dependent determinant row {number}")
    if len(basis) != ROWS:
        raise ValueError("unexpected number of pivots")

    # Solve from the smallest pivot up. Each right-hand side now contains
    # only columns with no pivot. No independence of those moments is assumed.
    for i in sorted(basis, key=priority.__getitem__, reverse=True):
        if any(priority[j] <= priority[i] for j in basis[i]):
            raise ValueError("nontriangular pivot equation")
        basis[i] = _substitute(basis[i], basis)
    return basis


def _substitute(row, basis):
    out = {}
    for j, a in row.items():
        if j in basis:
            for k, b in basis[j].items():
                out[k] = out.get(k, 0) + a * b
        else:
            out[j] = out.get(j, 0) + a
    return {j: a for j, a in out.items() if a}


def load():
    """Rebuild the exact equations and return a callable resolve(keys).

    Each key encodes a balanced graph on 1 to 7 vertices with at most 24
    edges. Loops and repeated edges are allowed. Its irreducible terms
    must belong to the supplied dictionary. Each output is a sparse dict
    from graph ID to mpq coefficient, expressing D_key in the nonpivot D's.
    """
    names, rows = _inputs()
    temp = tempfile.TemporaryDirectory(prefix="sic4-graphs-")
    exe = _compile(temp.name)
    basis = _basis(_coefficients(exe, names, "rank", rows), names)

    def resolve(keys):
        # Keep the temporary executable alive for subsequent batches.
        if not Path(temp.name).is_dir():
            raise RuntimeError("graph verifier has been closed")
        keys = [key.encode("ascii") for key in keys]
        if any(not k.isdigit() or len(k) > 49 for k in keys):
            raise ValueError("invalid query key")
        reduced = _coefficients(exe, names, "query", keys)
        return [_substitute(row, basis) for row in reduced]

    resolve.close = temp.cleanup
    return resolve


if __name__ == "__main__":
    resolve = load()
    resolve.close()
    print(f"Verified {ROWS} independent determinant equations on {NAMES} graph variables.")
