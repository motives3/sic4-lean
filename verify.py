"""Verify the snapshot and proof index with Python 3.9+ (standard library only)."""

import hashlib
import json
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(name):
    return (ROOT / name).read_text(encoding="utf-8-sig")


def main():
    hashes = {}
    for entry in read("SHA256SUMS").splitlines():
        sha, name = entry.split("  ", 1)
        file = (ROOT / name).resolve()
        require(file.is_relative_to(ROOT) and name not in hashes, f"Bad path: {name}")
        require(file.is_file(), f"Missing file: {name}")
        digest = hashlib.sha256(file.read_bytes()).hexdigest()
        require(digest == sha, f"SHA-256 mismatch: {name}")
        hashes[name] = sha
    require("README.md" in hashes, "Manifest lacks the main README.")
    print(f"Checked {len(hashes)} file hashes.")

    names = set(hashes) | {"SHA256SUMS"}
    links = 0
    for name in sorted(hashes):
        if not name.endswith(".md"):
            continue
        page = ROOT / name
        for url in re.findall(r"\]\(([^)]+)\)", read(name)):
            if url.startswith(("https://", "http://")):
                continue
            path, _, anchor = url.partition("#")
            target = (page.parent / path).resolve() if path else page
            require(target.is_relative_to(ROOT), f"Invalid link in {name}: {url}")
            if target.is_dir():
                target = target / "README.md"
            require(target.relative_to(ROOT).as_posix() in names,
                    f"Missing link in {name}: {url}")
            if anchor and target.suffix == ".md":
                titles = re.findall(r"^#+ (.+)$", read(target), re.M)
                slugs = {re.sub(r"[^\w -]", "", t.lower()).replace(" ", "-") for t in titles}
                require(anchor in slugs, f"Missing heading in {name}: {url}")
            links += 1
    print(f"Checked {links} local documentation links.")

    imports = re.findall(r"^import (\S+)", read("lean/Sic4.lean"), flags=re.M)
    modules = [p.relative_to(ROOT / "lean").with_suffix("").as_posix().replace("/", ".")
               for p in (ROOT / "lean/Sic4").rglob("*.lean")]
    modules.extend(p.stem for p in (ROOT / "lean/measurements").glob("*.lean"))
    modules.extend(["Targets", "FullClassification"])
    require(len(modules) == 2829 and sorted(modules) == sorted(imports), "Unexpected Lean imports.")
    catalog = json.loads(read("lean/formalization.json"))
    index = read("CONTENTS.md")
    results = catalog["results"]
    names = {row["name"] for row in results}
    require(names and len(names) == len(results), "Empty or duplicate catalogue entries.")
    for row in results:
        file = "lean/" + row["source"]
        line = row["line"]
        require(file in hashes, f"Missing source: {file}")
        text = read(file).splitlines()
        name = row["name"].split(".")[-1]
        pattern = r"\btheorem\s+(?:\w+\.)*" + re.escape(name) + r"(?=\s|$)"
        require(1 <= line <= len(text) and re.search(pattern, text[line - 1]),
                f"Declaration moved: {row['name']}")
        require(f"({file}#L{line})" in index and row["summary"] in index,
                f"Index mismatch: {row['name']}")
    print(f"Checked {len(modules)} module imports and {len(results)} theorem links.")


if __name__ == "__main__":
    main()
