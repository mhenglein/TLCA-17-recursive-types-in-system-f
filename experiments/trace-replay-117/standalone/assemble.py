#!/usr/bin/env python3
"""Pack the direct #117 test outside the checkout. Reads local sources only."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CERT = HERE.parent / "cert"
ROOT = HERE.parents[2]
F = ROOT / "formal" / "FrontierResearch"


def code(path):
    text = path.read_text(encoding="utf-8")
    _, marker, body = text.partition("````lean\n")
    if not marker or not body.endswith("\n````\n"):
        raise ValueError(f"Expected one final Lean block in {path}")
    return body[:-6]


def lines(path, *ranges):
    """Select whole declarations. The assembled module hashes pin the result."""
    source = code(path) if path.suffix == ".md" else path.read_text(encoding="utf-8")
    rows = source.splitlines()
    return "\n\n".join("\n".join(rows[a-1:b]) for a, b in ranges)


def foundation():
    # The actual law and recursor type, in their original namespaces.
    sections = [
        ("F17", "Split", True, [(19, 19), (24, 28), (54, 61)]),
        ("F17.Stream", "Stream/Case", True, [(26, 69)]),
        ("F17.Interaction", "Interaction/Live", False, [(9, 13)]),
        ("F17.Algebra", "Algebra/Law", True, [(10, 20)]),
        ("F17.FiniteSpecialisation.Relative", "FiniteSpecialisation/Relative", False, [(6, 7)]),
    ]
    pieces = ["import Check"]
    for ns, file, terms, ranges in sections:
        pieces.append(f"namespace {ns}" + ("\nopen Tm" if terms else ""))
        pieces.append(lines(F / f"{file}.lean", *ranges))
        pieces.append(f"end {ns}")
    return "\n\n".join(pieces) + "\n"


def incidence():
    return "\n\n".join([
        "import Numbered\nimport Observation\nimport Source",
        "open F17\nnamespace Cut17",
        lines(CERT / "Origin.md", (5, 29)),
        lines(CERT / "Chains.md", (8, 8), (76, 92), (96, 99)),
        "end Cut17\n",
    ])


def substitution():
    # Only structural weakening, substitution and cancellation. No
    # observation theorem, reified tree, or separate traversal is imported.
    return "\n\n".join([
        "import Target", "/- Structural rules used for the optional ambient-context test. -/",
        "namespace F17\nopen Tm",
        lines(F / "Split.lean", (6, 15)), "end F17",
        lines(F / "Algebra/Typing.lean", (4, 46)), "end F17.Algebra",
        "namespace TLCA17.Open\nopen F17 Algebra",
        lines(CERT / "SupportSplit.md", (240, 308), (326, 382), (400, 410), (420, 435),
              (446, 448), (459, 468)),
        "end TLCA17.Open\n",
    ])


def sources():
    for name in ("SystemF", "Pure"):
        yield name, (F / f"{name}.lean").read_text(encoding="utf-8")
    check = (F / "FiniteSpecialisation/Check.lean").read_text(encoding="utf-8")
    yield "Check", check.replace("import FrontierResearch.SystemF", "import SystemF")
    yield "Foundation", foundation()
    for name, before, after in [
        ("Source", "FrontierResearch.CarrierAmplification.Change", "Foundation"),
        ("Traversal", "FrontierResearch.FiniteSpecialisation.Check", "Check"),
        ("Observation", "FrontierResearch.Pure", "Pure"),
    ]:
        yield name, code(CERT / f"{name}.md").replace("import " + before, "import " + after)
    yield "Numbered", code(CERT / "Numbered.md")
    yield "Incidence", incidence()
    yield "Sides", code(CERT / "Sides.md").replace("import NumberedTree\nimport Origin", "import Incidence")
    yield "Forest", code(CERT / "Forest.md")
    yield "AllPasses", code(HERE / "AllPasses.md")
    for name in """
        Shadow Ages Odd SuffixTests Routes Components TwoDemands Written Endpoint Projection
        Region Node Length Paint Descent Boundary Parameter Shared
    """.split():
        # Pick strictly decreases the written type. Observation proves the same lemma.
        yield name, code(CERT / f"{name}.md").replace("Tied.smaller", "R2Head.smaller")
    yield "Target", code(HERE / "Target.md")
    yield "Substitution", substitution()
    for name in ("Renaming", "Ambient", "Flexible", "OpenTarget", "RuleTyping", "Compounds", "Printed", "Audit"):
        yield name, code(HERE / f"{name}.md")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extract", action="store_true", help="check hashes and export only")
    args = parser.parse_args()
    if Path(tempfile.gettempdir()).resolve().is_relative_to(ROOT):
        raise SystemExit("Choose a TMPDIR outside the repository.")
    out = Path(tempfile.mkdtemp(prefix="TLCA-17-standalone-"))
    print("Standalone directory", out, flush=True)
    for name, text in sources():
        (out / f"{name}.lean").write_bytes(text.encode())
    for name in ("verify.py", "axioms.txt", "sources.sha256", "CHECK.md"):
        shutil.copyfile(HERE / name, out / name)
    shutil.copyfile(ROOT / "formal/lean-toolchain", out / "lean-toolchain")
    shutil.copyfile(ROOT / "LICENSE", out / "LICENSE")
    flags = ["--hashes"] if args.extract else []
    subprocess.run([sys.executable, "-B", "verify.py", *flags], cwd=out, check=True)


if __name__ == "__main__":
    main()
