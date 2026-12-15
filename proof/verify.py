#!/usr/bin/env python3
"""Check the standalone #117 sources with Python and Lean 4.33.1."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"


def read_manifest(folder, root, modules, closure):
    for line in (folder / "sources.sha256").read_text().splitlines():
        digest, filename = line.split()
        if not re.fullmatch(r"[A-Z][A-Za-z0-9]*\.lean", filename):
            raise ValueError(filename)
        data = (folder / filename).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError("SHA-256 mismatch for " + filename)
        name = filename[:-5]
        src = data.decode()
        dependencies = re.findall(r"^import (\S+)$", src, re.M)
        if name in modules or not set(dependencies) <= modules.keys():
            raise ValueError("Unexpected import order for " + name)
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_cmd)\b", src):
            raise ValueError("Inspect declaration in " + name)
        modules[name] = data
        closure[name] = {name}.union(*(closure[d] for d in dependencies))
    if not modules or list(modules)[-1] != root or closure[root] != modules.keys():
        raise ValueError(root + " must be last and import every preceding module")


def inputs(guide=False):
    if (HERE / "lean-toolchain").read_text().strip() != "v" + VERSION:
        raise ValueError("Expected the pinned toolchain")
    modules, closure = {}, {}
    read_manifest(HERE, "Audit", modules, closure)
    if guide:
        read_manifest(HERE / "guide", "GuideAudit", modules, closure)
    return modules


def audit(report, specifications, name="Audit"):
    rows = [s for s in report.splitlines() if s.startswith("'") and "axioms" in s]
    if not rows or rows != specifications.splitlines():
        raise ValueError(f"Exact axiom audit failed. See {name}.log")
    for line in rows:
        if line.endswith("does not depend on any axioms"):
            continue
        match = re.fullmatch(r"'.+' depends on axioms: \[(.+)\]", line)
        if not match or not set(match[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(line)
    print(len(rows), "exact axiom lists matched", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hashes", action="store_true", help="check source files and stop")
    parser.add_argument("--guide", action="store_true", help="also check the four earlier type families")
    args = parser.parse_args()
    modules = inputs(args.guide)
    print(len(modules), "module hashes matched", flush=True)
    if args.hashes:
        return
    work = Path(tempfile.mkdtemp(prefix="TLCA-17-kernel-"))
    print("Build and logs", work, flush=True)
    os.environ.update(LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
    if hasattr(os, "nice"):
        os.nice(10)
    (work / "lean-toolchain").write_text("v" + VERSION + "\n")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=work, text=True, timeout=45)
    bin_dir = Path(prefix.strip()) / "bin"
    lean = bin_dir / "lean"
    version = subprocess.check_output([lean, "--version"], cwd=work, text=True, timeout=30)
    if "version " + VERSION + "," not in version:
        raise ValueError("Expected Lean " + VERSION)
    print(version.strip(), flush=True)
    for name, src in modules.items():
        (work / f"{name}.lean").write_bytes(src)
        log = work / f"{name}.log"
        with log.open("w") as out:
            cmd = [lean, "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
            subprocess.run(cmd, cwd=work, stdout=out, stderr=subprocess.STDOUT, check=True, timeout=180)
    checks = {"Audit": HERE}
    if args.guide:
        checks["GuideAudit"] = HERE / "guide"
    for name, folder in checks.items():
        report = (work / f"{name}.log").read_text()
        print(report, end="")
        audit(report, (folder / "axioms.txt").read_text(), name)
    root = next(reversed(checks))
    cmd = [bin_dir / "leanchecker", "--fresh", "-v", root]
    with (work / "kernel.log").open("w") as out:
        subprocess.run(cmd, cwd=work, stdout=out, stderr=subprocess.STDOUT, check=True, timeout=900)
    if f"replaying {root} with --fresh" not in (work / "kernel.log").read_text().splitlines():
        raise ValueError("No fresh kernel replay")
    print(f"PASS. {root} and its imports replayed in a fresh kernel.")


if __name__ == "__main__":
    main()
