#!/usr/bin/env python3
"""Reassemble the scoped #117 Lean test outside the checkout. No Lake build."""
from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
F = ROOT / "formal"
MAIN = "8d16281293f59523da3f0012b9b4bb73c59ddb6a"
NUMBERED = "4c3ac757e4304b1c7bbaac51e7d38a501d714c2b"
CHOOSE = "1ec51261c6d98ffa46577dc1bcd9deb24e4c0aa1"
FOREST = "c0d5ca9db0ef96788f09dfc5ae250a8a9170693b"
ROUTES = "d6e3fb383c47ae374f6f88163633b0169b9b962b"
PROJECT = "mhenglein/TLCA-17-recursive-types-in-system-f"
LEAN = F / "lean-toolchain"
PINS = {
    "BaseA": "454f6887008c0ce7d8f069a818f961652f50c12becfbaad61550c004bccdcc34",
    "BaseB": "9705c6e8e01eb1fb3ca013c9bcf0e6c2555ceea22fbc3a77714d56a278a07d14",
    "BaseC": "792946b6f2394620c77d7ba6086f9bcbdee60b5811b2593297d34ee7e7b91e6c",
    "BaseD": "07cd6772bf6d216113e1b848ffddb66c5132f4b0437e19cc818cce86aa068e69",
}
STAGES = """
Use Mark Steps Aperture Trip Locate Track Winner Child Control Tint Expand Slots Stock CutDates Checking Reduction Receive Preserve Plan Path Both EveryPass BridgeBits
""".split()
AXIOMS = """
Trip.history
Trip.restore
Aperture.restore
winner
fixed
pick
Picked.only
Picked.keeps
Control.sameTag
Control.later
Control.wrongCopy
taggedRead
cutLinks
Dated.child
initial
localStep
turnStep
openStep
Trip.preserve
closedComponent
sameView
both
fromEquation
samePart
Control.hidden
Control.impossibleAge
Control.keepCompound
""".split()


def output(*argv: str, cwd: Path = ROOT) -> str:
    return subprocess.check_output(argv, cwd=cwd, text=True, timeout=30)


def source(rev: str, path: str) -> str:
    # A shallow checkout may lack the two draft objects. Use only pinned reads.
    key = f"{rev}:{path}"
    if subprocess.run(["git", "cat-file", "-e", key], cwd=ROOT,
                      stderr=subprocess.DEVNULL).returncode == 0:
        return output("git", "show", key)
    return output("gh", "api", "-H", "Accept: application/vnd.github.raw+json",
                  f"repos/{PROJECT}/contents/{path}?ref={rev}")


def extract(s: str) -> str:
    return s.split("````lean\n", 1)[1].split("````", 1)[0]


def part(s: str, start: int = 1, stop: int | None = None) -> str:
    return "\n".join(s.split("\n")[start-1:stop]) + "\n"


def mainline(name: str, *lines: int) -> str:
    return part(source(MAIN, f"formal/FrontierResearch/{name}.lean"), *lines)


def av(name: str, *lines: int) -> str:
    rev = CHOOSE if name == "Choose" else NUMBERED
    if name in {"Origin", "Sides", "Forest"}:
        rev = FOREST
    if name in {"Routes", "Components"}:
        rev = ROUTES
    return part(extract(source(rev, f"experiments/trace-replay-117/cert/{name}.md")), *lines)


def combine(*pieces: str) -> str:
    joined = re.sub(r"^(import|#check|#print) [^\n]*\n", "", "".join(pieces), flags=re.M)
    return joined.rstrip() + "\n"


def bases() -> dict[str, str]:
    # Use the numbered tree, both raw conversion rules and the actual selector.
    # Omit the lead's downstream application and independent example suite.
    a = combine(mainline("SystemF"), mainline("Pure"), av("Traversal", 2, 783),
                av("Traversal", 825, 832), "end FirstPass\n", av("Observation"),
                mainline("Erase"), "namespace F17\n", mainline("Split", 24, 28),
                "end F17\n", mainline("Algebra/Typing", 4, 47), "end F17.Algebra\n")
    b = "import BaseA\n" + combine(
        av("SupportSplit"), av("Closure"), av("Tied", 1, 79), av("Numbered"),
        av("NumberedTree", 1, 82), av("NumberedTree", 112, 143), av("Choose", 1, 333))
    # Use the historical graph and colour extension, excluding stack parity.
    c = "import BaseB\n" + combine(
        "open F17\n", av("Origin", 4, 29), "end Cut17\n", av("Sides", 3, 13),
        "end Cut17.Numbered\n", av("Forest", 2, 324), av("Forest", 330, 387),
        "end Cut17.Numbered\n")
    # Literal list order and the universal component definition.
    d = "import BaseC\n" + combine(
        av("Routes", 2, 9), av("Components", 4, 18), "end Cut17.Numbered.Shadow\n")
    return {"BaseA": a, "BaseB": b, "BaseC": c, "BaseD": d}


def main() -> None:
    os.environ.update(GIT_NO_LAZY_FETCH="1", LEAN_NUM_THREADS="1")
    print("HEAD", output("git", "rev-parse", "HEAD").strip(), flush=True)
    lean = Path(output("lean", "--print-prefix", cwd=F).strip()) / "bin" / "lean"
    version = output(str(lean), "--version", cwd=F).strip()
    print(version, flush=True)
    if LEAN.read_text().strip() != "v4.33.1" or "version 4.33.1," not in version:
        raise SystemExit("Expected Lean 4.33.1")
    modules = bases()
    for name, code in modules.items():
        digest = hashlib.sha256(code.encode()).hexdigest()
        if digest != PINS[name]:
            raise SystemExit(f"Check pinned inputs for {name}: {digest}")
    for name in STAGES:
        modules[name] = extract((HERE / f"{name}.md").read_text())
    with tempfile.TemporaryDirectory(prefix="colour117-") as temp:
        here = Path(temp)
        os.environ["LEAN_PATH"] = temp
        argv = [str(lean), "-j", "1", "-DwarningAsError=true"]
        for name, code in modules.items():
            print(name, hashlib.sha256(code.encode()).hexdigest(), flush=True)
            (here / f"{name}.lean").write_text(code)
            subprocess.run([*argv, "-o", f"{name}.olean", f"{name}.lean"],
                           cwd=here, check=True, timeout=70)
        audit = "".join(f"import {s}\n" for s in STAGES)
        audit += "".join(f"#print axioms Colour117.{s}\n" for s in AXIOMS)
        out = subprocess.check_output([*argv, "--stdin"], cwd=here, input=audit,
                                      timeout=40, text=True)
        print(out, end="")
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for name in AXIOMS:
            pattern = (re.escape(f"'Colour117.{name}' ") +
                       r"(?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
            match = re.search(pattern, out)
            if not match:
                raise SystemExit(f"Missing axiom report: {name}")
            if match[1] and not set(match[1].split(", ")) <= allowed:
                raise SystemExit(f"Unexpected axiom: {name}")


if __name__ == "__main__":
    main()
