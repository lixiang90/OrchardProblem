"""Prepare the pinned source closure of the 875 upper bound for the local Lean toolchain."""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
SOURCE = "https://github.com/ky-reflection/orchard-problem.git"
REV = "46a95e221073f48e6b0b34f914ef445ecb0571b7"
EXPECTED = "501f7257d4cbf1157afdba024b9163998c5a0e8affda3f32b079c30b564abcf8"
ENTRY = "Orchard.ReverseUpper"
OUT = ROOT / ".lake" / "port875"
IMPORT = re.compile(r"^import ([\w.]+)\s*$", re.M)
HEADER = re.compile(r"^(?:import [\w.]+[ \t]*\n)+")
LOCAL = ("Orchard.", "triples.")


def upstream(repo: Path) -> dict[str, str]:
    """Read Git blobs at REV, never a working tree or a mutable branch."""
    if not repo.exists():
        repo.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "clone", "--no-checkout", "--depth=1", "--single-branch",
                        "--branch", "v1.1.0", SOURCE, str(repo)], check=True)
    commit = subprocess.check_output(
        ["git", "-C", str(repo), "rev-parse", "--verify", REV + "^{commit}"], text=True)
    if commit.strip() != REV:
        raise ValueError("Unexpected upstream commit")
    result: dict[str, str] = {}
    proc = subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    assert proc.stdin and proc.stdout

    def visit(name: str) -> None:
        if name in result or not name.startswith(LOCAL):
            return
        if not re.fullmatch(r"\w+(?:\.\w+)*", name):
            raise ValueError(f"Invalid module {name}")
        path = ("research/" if name.startswith("triples.") else "") + name.replace(".", "/") + ".lean"
        proc.stdin.write(f"{REV}:{path}\n".encode("ascii"))
        proc.stdin.flush()
        header = proc.stdout.readline().split()
        if len(header) != 3 or header[1] != b"blob":
            raise ValueError(f"Missing module {name}")
        data = proc.stdout.read(int(header[2]))
        if proc.stdout.read(1) != b"\n":
            raise ValueError(f"Truncated module {name}")
        text = data.decode("utf-8-sig").replace("\r\n", "\n")
        result[name] = text
        for dep in IMPORT.findall(text):
            visit(dep)

    try:
        visit(ENTRY)
    finally:
        proc.stdin.close()
        proc.stdout.close()
        if proc.wait():
            raise RuntimeError("git cat-file failed")
    return result


def renamed(name: str) -> str:
    if name.startswith("triples."):
        return "KyOrchard.Triples." + name.removeprefix("triples.")
    if name.startswith("Orchard."):
        return "Ky" + name
    if not (name == "Std" or name.startswith("Mathlib.")):
        raise ValueError(f"Unexpected import {name}")
    return name


def port(name: str, source: str) -> str:
    header = HEADER.match(source)
    if not header or IMPORT.search(source[header.end():]):
        raise ValueError(f"Unexpected header in {name}")
    deps = "".join(f"public import {renamed(m)}\n" for m in IMPORT.findall(header.group()))
    body = source[header.end():]
    body = re.sub(r"^#print axioms .*$", "", body, flags=re.M)
    body = re.sub(r"\bOrchard", "KyOrchard", body)
    # Exposed 'marked' uses these helpers in its body. Lean's module system
    # requires them to be visible to consumers reducing the Boolean test.
    if name == "Orchard.NineteenData":
        body = re.sub(r"^private def (arm|throughCenter) ", r"def \1 ", body, flags=re.M)
    return ("module\n\n" + deps + "\n@[expose] public section\n" + body.rstrip() + "\n")


def checked_modules() -> dict[str, Path]:
    """Check the entire generated tree, including names, even when offline."""
    files = {".".join(p.relative_to(OUT).with_suffix("").parts): p
             for p in OUT.rglob("*.lean")}
    digest = hashlib.sha256()
    for name, path in sorted(files.items()):
        if path != OUT.joinpath(*name.split(".")).with_suffix(".lean"):
            raise ValueError(f"Unexpected module path {path}")
        digest.update(name.encode() + b"\0" + hashlib.sha256(path.read_bytes()).digest())
    if len(files) != 266 or digest.hexdigest() != EXPECTED:
        raise ValueError("Unexpected 875 sources. Run python port875.py and check for extra files.")
    return files


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT / ".lake" / "ky875-source",
                        help="Git repository containing the pinned commit (cloned if missing)")
    parser.add_argument("--check", action="store_true",
                        help="compare with the pinned Git blobs without rewriting Lean files")
    args = parser.parse_args()
    sources = upstream(args.repo)
    for name, source in sorted(sources.items()):
        path = OUT / (renamed(name).replace(".", "/") + ".lean")
        data = port(name, source).encode()
        if not path.is_file() or path.read_bytes() != data:
            if args.check:
                raise ValueError(f"Missing or changed {path}")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    print(f"{len(checked_modules())} modules  {REV}  {EXPECTED}")


if __name__ == "__main__":
    main()
