"""After 'python port875.py' and 'lake build', run 'lake env python verify.py'."""
from __future__ import annotations

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

import port875


ROOT = Path(__file__).resolve().parent
AUDITS = ("Statement.lean", "Audit.lean")
IMPORT = re.compile(r"^(?:(?:public|meta)\s+)*import\s+((?:Orchard|KyOrchard|Research)(?:\.\w+)*)\b", re.M)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8-sig")


def run(*args: str, env: dict[str, str]) -> str:
    proc = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8")
    if proc.returncode:
        raise RuntimeError(f"{args} exited with {proc.returncode}\n{proc.stdout}")
    return proc.stdout.strip()


def verify() -> None:
    sources = [Path("Orchard.lean"), *sorted(Path("Orchard").glob("*.lean")),
               Path("Research/Cover1776.lean")]
    files = {".".join(f.with_suffix("").parts): f for f in sources}
    imported = port875.checked_modules()
    files.update({m: p.relative_to(ROOT) for m, p in sorted(imported.items())})
    deps = {m: set(IMPORT.findall(read(f))) for m, f in files.items()}
    if any(i not in files for imports in deps.values() for i in imports):
        raise ValueError("A local import is missing")
    paths = [*files.values(), *map(Path, AUDITS)]
    for f in paths:
        # Supplement the kernel's dependency report with a source token scan.
        code = re.sub(r"/-.*?-/|--[^\n]*", "", read(f), flags=re.S)
        token = FORBIDDEN.search(code)
        if token:
            raise ValueError(f"Disallowed source token {token.group()} in {f}")
    base = (ROOT / ".lake/build/lib/lean").resolve()
    search = [Path(d).resolve() for d in os.environ["LEAN_PATH"].split(os.pathsep) if d]
    if base not in search:
        raise ValueError("Run this check with lake env python verify.py")
    scratch = ROOT / "tmp"
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="fresh-", dir=scratch) as out:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([out, *(str(d) for d in search if d != base)])
        print(run("lean", "--version", env=env))
        print(f"PASS {len(imported)} ported modules at {port875.REV}  {port875.EXPECTED}")
        print("Isolated build with -DwarningAsError=true and no project olean cache.")
        print(f"PASS source token scan over {len(paths)} Lean files")

        def compile_module(mod: str) -> None:
            source = files[mod]
            obj = Path(out).joinpath(*mod.split(".")).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            root = port875.OUT if mod in imported else ROOT
            result = run("lean", "-DwarningAsError=true", f"--root={root}",
                         "-o", str(obj), str(source), env=env)
            if result:
                print(result)

        order = TopologicalSorter(deps)
        order.prepare()
        with ThreadPoolExecutor(max_workers=int(os.environ.get('ORCHARD_WORKERS', '2'))) as pool:
            pending = {}
            while order.is_active():
                for mod in sorted(order.get_ready()):
                    pending[pool.submit(compile_module, mod)] = mod
                finished, _ = wait(pending, return_when=FIRST_COMPLETED)
                for job in finished:
                    mod = pending.pop(job)
                    job.result()
                    print(f"PASS {mod}", flush=True)
                    order.done(mod)
        print(f"PASS all {len(files)} modules")
        count = 0
        for audit in AUDITS:
            report = run("lean", "-DwarningAsError=true", audit, env=env)
            print(f"\n{audit}\n{report}")
            expected = re.findall(r"^#print axioms (\S+)", read(Path(audit)), re.M)
            checks = re.findall(
                r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                report)
            if len(checks) != len(expected):
                raise ValueError(f"Incomplete dependency report for {audit}")
            for decl, (name, raw) in zip(expected, checks):
                if name != decl and name != "Orchard." + decl:
                    raise ValueError(f"Expected {decl}, got {name}")
                if not {s.strip() for s in raw.split(",") if s.strip()} <= ALLOWED:
                    raise ValueError(f"Unexpected axiom for {name}: {raw}")
            count += len(checks)
        print(f"\nPASS all {count} axiom checks")
        print("\nSHA-256 of checked source and build inputs")
        for f in [*paths, Path("port875.py"), Path("verify.py"), Path("lakefile.toml"),
                  Path("lean-toolchain"), Path("lake-manifest.json")]:
            print(sha256(f.read_bytes()).hexdigest(), f.as_posix())


if __name__ == "__main__":
    os.chdir(ROOT)
    verify()
