"""Check the alternative proof from source, without importing the integrated comparison."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parents[1] / "proof"
PIN = "2a7385532f1d64ba1e441c38c04db5805515c90af40b04dd976b4071016d232b"
END = "end Cut17.Numbered.Shadow\n"
OLD = "Components Projection Region Node Length Paint Descent".split()
NEW = "Common Projection Base Sweep Visit Raise Pivot Parity Nest Suffix Descent".split()


def read_sources():
    manifest = (PROOF / "sources.sha256").read_bytes()
    if hashlib.sha256(manifest).hexdigest() != PIN:
        raise ValueError("Expected proof manifest from bdb2517")
    sources = {}
    for line in manifest.decode().splitlines():
        digest, filename = line.split()
        data = (PROOF / filename).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(filename)
        sources[filename[:-5]] = data.decode()
    return sources


def assemble(src):
    """Include the unchanged parts of the seven affected modules, using one-based lines."""
    def clip(name, *pairs):
        rows = src[name].splitlines(True)
        return "".join("".join(rows[i-1:j]) + "\n" for i, j in pairs)

    def own(name):
        return (HERE / (name + ".lean")).read_text()

    names = list(src)
    modules = {k: src[k] for k in names[:names.index("Components")]}
    # Parity arithmetic, bounds, single edges, directed paths and pass boundaries.
    modules["Common"] = (
        clip("Components", (1, 3))
        + "variable {t : Ty} {hist : List Event} {keep i j : Nat} {b : Nat → Bool}\n"
        + clip("Components", (36, 46), (91, 100), (129, 137), (152, 161),
               (170, 175), (182, 187), (231, 234), (308, 330)) + END
    )
    modules["Written"] = src["Written"].replace("import Components", "import Common")
    modules["Endpoint"] = src["Endpoint"]
    modules["Projection"] = clip("Projection", (1, 229)) + END
    modules["Base"] = clip("Region", (1, 64), (76, 134)) + END
    modules["Sweep"] = own("Sweep")
    # Generalize the incident-slot test to any legal bits.
    visit = clip("Node", (1, 87)).replace("import Region", "import Sweep")
    visit = visit.replace("low keep r}", "low keep bits} (valid : ClosedBits t p.hist keep bits)")
    visit = visit.replace("(part t p.hist keep r)", "bits").replace("(closedPart _ _ _ _)", "valid")
    modules["Visit"] = visit + clip("Length", (6, 41), (63, 76)) + END
    modules["Raise"] = own("Raise")
    modules["Pivot"] = own("Pivot")
    modules["Parity"] = clip("Paint", (1, 58)).replace("import Length", "import Pivot") + END
    modules["Nest"] = own("Nest")
    modules["Suffix"] = own("Suffix")
    modules["Descent"] = clip("Descent", (1, 5), (102, 103), (113, 135)).replace(
        "import Paint", "import Suffix")
    for name in names[names.index("Boundary"):-1]:
        modules[name] = src[name].replace("import Components", "import Common")
    modules["Controls"] = own("Controls")
    audit = clip("Audit", (1, 79), (81, 82), (89, 89), (92, 94), (96, 96),
                 (98, 98), (102, 103), (105, 129)).replace("import TwoDemands", "import Controls")
    for name in ("sweep", "pivot", "raiseTest", "highOfHit", "enterOwned", "advanceZone",
                 "chooseSite", "Room.push", "Check.cancellation", "Check.shortcutFails"):
        audit += "#print axioms Cut17.Numbered.Shadow." + name + "\n"
    modules["Audit"] = audit
    return modules


def closure(modules, root):
    reached = set()

    def visit(k):
        if k in reached:
            return
        reached.add(k)
        for dep in re.findall(r"^import (\S+)$", modules[k], re.M):
            visit(dep)
    visit(root)
    return reached


def measure(label, src, names):
    text = "\n".join(src[k] for k in names)
    code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    count = sum(bool(line.strip()) for line in code.splitlines())
    decls = re.findall(r"^(?:private |noncomputable )?(?:def|theorem|structure|inductive|abbrev) ",
                       code, re.M)
    print(label, count, "code lines,", len(code.split()), "whitespace tokens,",
          len(decls), "declarations")


def check_audit(work):
    rows = [s for s in (work / "Audit.log").read_text().splitlines()
            if s.startswith("'") and "axioms" in s]
    old = (PROOF / "axioms.txt").read_text().splitlines()
    expected = old[:51] + old[57:59] + old[60:61] + old[62:63] + old[66:68] + old[69:]
    if len(rows) != len(expected) + 10 or rows[:-10] != expected:
        raise ValueError("Mismatch with original axiom inventory, see Audit.log")
    for row in rows[-10:]:
        if not row.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]") and not (
            row.endswith("Check.shortcutFails' depends on axioms: [propext]")):
            raise ValueError(row)
    print(len(expected), "unchanged axiom lists and 10 replacement checks passed")


def main():
    src = read_sources()
    modules = assemble(src)
    if closure(modules, "Audit") != set(modules):
        raise ValueError("Detached module")
    for label, data, group in [("Base", src, OLD), ("Draft", modules, NEW)]:
        measure(label + " comparison", data, group)
        measure(label + " transfer import closure", data, sorted(closure(data, "Descent")))
    work = Path(tempfile.mkdtemp(prefix="word-test-"))
    print("Build and logs", work, flush=True)
    (work / "lean-toolchain").write_text("v4.33.1\n")
    os.environ.update(LEAN_NUM_THREADS="1", LEAN_PATH=str(work))
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=work, text=True).strip()
    lean = Path(prefix) / "bin" / "lean"
    version = subprocess.check_output([lean, "--version"], text=True)
    if "version 4.33.1," not in version:
        raise ValueError(version)
    print(version.strip(), flush=True)
    for name, data in modules.items():
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_cmd)\b", data):
            raise ValueError(name)
        (work / (name + ".lean")).write_text(data)
        with (work / (name + ".log")).open("w") as log:
            subprocess.run([lean, "-j1", "-DwarningAsError=true", "-o", name + ".olean",
                            name + ".lean"], cwd=work, stdout=log, stderr=subprocess.STDOUT,
                           check=True, timeout=180)
    check_audit(work)
    with (work / "kernel.log").open("w") as log:
        subprocess.run([lean.with_name("leanchecker"), "--fresh", "-v", "Audit"], cwd=work,
                       stdout=log, stderr=subprocess.STDOUT, check=True, timeout=900)
    if "replaying Audit with --fresh" not in (work / "kernel.log").read_text().splitlines():
        raise ValueError("Missing replay")
    print("PASS", len(modules), "modules and fresh kernel replay")


if __name__ == "__main__":
    main()
