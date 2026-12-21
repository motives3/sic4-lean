"""Check the seven-label square tests. Requires Python 3.9+, standard library.

Full verification takes the uniform, mixed and complement executables.
Use --certificate-only with the complement executable for the final test alone.
Use --self-test to check the stored record format and rejection of altered data.
"""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import zlib


# Pivots, generator, singular, covered triples, vertices, pairs, edges,
# triangles, retained seven-label blocks, linear failures, commutator failures.
RUNS = {
    160: (9937, 1782, 1536, 3582464, 1432478, 213405030, 21316, 3488, 2357, 23, 2334),
    164: (10701, 3386, 1368, 3858208, 1652071, 264532903, 22663, 2359, 1418, 1, 1417),
    0: (2345, None, 0, 99840, 281415, 36820479, 211265, 2096, 2096, 30, 2066),
}

DIGEST = "b20c9cce9ea95110f67a2bc36382e4a1368fc0c4a1fcc0c19194c5d559aa439f"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def header(m):
    return f"alphabet {m} generator {RUNS[m][1]}" if m else "mixed"


def read_certificate(data):
    records = {m: [] for m in RUNS}
    for line in data.decode("ascii").splitlines():
        m, index, *values = map(int, line.split())
        require(m in RUNS and 0 <= index < RUNS[m][0], "Invalid pivot")
        require(len(values) == 15 and all(0 <= x < (m or 6560) for x in values),
                "Invalid dephased entry")
        records[m].append("matrix " + line.split(" ", 1)[1])
    for m, rows in records.items():
        require(len(rows) == len(set(rows)) == RUNS[m][8], "Missing or duplicate block")
    require(sha256(data).hexdigest() == DIGEST, "Record digest mismatch")
    return records


def coverage(m, lines, certificate):
    count, _, singular, covered, vertices, pairs, edges, triangles, kept, _, _ = RUNS[m]
    require(lines[0] == header(m), "Wrong exponent convention")
    if m:
        summary = f"pivots {count} singular {singular} base {(m//2)**3} total {m**3}"
        require(covered + singular + (m//2)**3 == m**3, "Incomplete orbit sizes")
        tag, *nums = lines[-1].split()
        totals = list(map(int, nums))
        require(tag == "sum" and totals[:3] == [0, count, covered] and
                totals[5:] == [0, pairs, vertices, edges, triangles, kept], "Wrong totals")
        body = lines[2:-1]
    else:
        summary = f"raw {covered} canonical {count}"
        require(covered == (160-4)*(164-4)*4, "Wrong mixed pivot count")
        body = lines[2:]
    require(lines[1] == summary, "Wrong orbit summary")
    pos = 0
    rows = []
    end = []
    for line in body:
        mode, *tail = line.split()
        if mode == "matrix":
            require(pos <= int(tail[0]) < min(count, pos+128), "Misplaced block")
            rows.append(line)
        else:
            require(mode == "block", "Unrecognized record")
            lo, hi, *end = map(int, tail)
            require(lo == pos < hi == min(count, pos+128), "Gap in pivot intervals")
            require(end[-1] == len(rows), "Wrong running count")
            pos = hi
    require(pos == count, "Pivot enumeration ended early")
    expected = ([covered, vertices] if m else [vertices, 0]) + [pairs, edges, triangles, kept]
    require(end == expected, "Unexpected final counts")
    require(rows == certificate, "Retained blocks differ from the certificate")


def checked_counts(m, output):
    kept, linear, commute = RUNS[m][-3:]
    expected = [f"35 linear {linear}", f"36 commute {commute}", f"seen {kept}"]
    require(output.splitlines() == expected and linear + commute == kept,
            "Incomplete exclusion of seven-label blocks")


def self_test(data):
    rows = data.splitlines(keepends=True)
    for bad in (b"".join(rows[1:]), rows[1] + b"".join(rows[1:]),
                b"".join(reversed(rows)), b"-1 0\n" + data):
        try:
            read_certificate(bad)
        except ValueError:
            continue
        raise RuntimeError("Accepted altered certificate data")
    try:
        checked_counts(160, "35 linear 23\n36 commute 2333\nseen 2357\n")
    except ValueError:
        print("Checked the stored records and five rejection tests.")
        return
    raise RuntimeError("Accepted incomplete exclusion counts")


def main():
    data = zlib.decompress(Path(__file__).with_name("blocks.zlib").read_bytes())
    records = read_certificate(data)
    if sys.argv[1:] == ["--self-test"]:
        self_test(data)
        return
    if len(sys.argv) == 3 and sys.argv[1] == "--certificate-only":
        checker = Path(sys.argv[2]).resolve()
        full = False
    elif len(sys.argv) == 4:
        uniform, mixed, checker = (Path(arg).resolve() for arg in sys.argv[1:])
        full = True
    else:
        raise SystemExit("Pass UNIFORM MIXED COMPLEMENT, --certificate-only COMPLEMENT, "
                         "or --self-test.")
    for m, rows in records.items():
        if full:
            command = [uniform, str(m)] if m else [mixed]
            listing = subprocess.check_output(command, text=True)
            coverage(m, listing.splitlines(), rows)
        inputs = "\n".join([header(m), *rows]) + "\n"
        output = subprocess.check_output([checker], text=True, input=inputs)
        checked_counts(m, output)
        print(m or "mixed", len(rows), "seven-label blocks excluded")
    print("Verified coverage and exclusions." if full else "Verified stored blocks only.")


if __name__ == "__main__":
    main()
