"""Print digest-checked stdin for the #117 open identity test. Never run Lean.

Use Python 3.12 and the GitHub CLI from a checkout with the support sources
at 1e56538278a38a7f0febfc3c415af91aa089a82e. The comment text is mutable.
No bytes go to stdout unless the whole requested stage matches its SHA-256.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2] / "formal" / "FrontierResearch"
COMMENTS = "repos/mhenglein/TLCA-17-recursive-types-in-system-f/issues/comments/"
DIGESTS = {
    "head": "ceee753d06de3eaac6bf6047c54c85dd14fa3ba6d0b6f5cafcef37231fdd75fc",
    "split": "efd00f972443171ac0cbcef81cc649d02113b9a31d489284423fb38a6d1fa66c",
    "all": "113261e134eec96f402bb17ecf9171414bba3b049784e6d966d884bc746fe786",
}


def source(name):
    return (ROOT / (name + ".lean")).read_text(encoding="utf-8")


def lines(text, start, end):
    return "".join(text.splitlines(keepends=True)[start - 1:end])


def without_imports(text):
    return "".join(s for s in text.splitlines(keepends=True) if not s.startswith("import "))


def comment(number):
    return subprocess.check_output(
        ["gh", "api", COMMENTS + str(number), "--jq", ".body"],
        encoding="utf-8", timeout=30,
    )


def block(number):
    fence = "```"
    return comment(number).split(fence + "lean\n", 1)[1].split(fence, 1)[0]


def observations(text):
    """Add just two token constructors and their domain and codomain clauses."""
    return (text.replace("  | ground\n",
                         "  | ground\n  | key (h n : Nat)\n  | see (i : Nat) (a : Tok)\n", 1)
            .replace("  | .ground => []", "  | .ground | .key .. | .see .. => []", 1)
            .replace("  | .ground => .ground",
                     "  | .ground => .ground\n  | .key h n => .key h (n+1)\n"
                     "  | .see i a => .see (i+1) a", 1))


def head_input():
    names = ["SystemF", "Pure", "Model", "Tags/Meaning", "Tags/Conversion"]
    support = "".join(without_imports(observations(source(n)) if n == "Model" else source(n))
                      for n in names)
    visit = lines(comment(7743072074), 13, 791)
    first = "".join(s for s in visit.splitlines(keepends=True) if not s.startswith("#"))
    return support + first + "end FirstPass\n" + block(7744191455)


def split_input():
    sub = source("SubstitutedReply/Substitution")
    return ("namespace F17\n" + lines(source("Split"), 24, 28) + "end F17\n"
            + lines(source("Algebra/Typing"), 4, 47) + "end F17.Algebra\n"
            + lines(sub, 5, 6) + lines(sub, 8, 33) + lines(sub, 35, 37) + lines(sub, 64, 95)
            + block(7742525252) + without_imports(source("Erase")) + block(7744703124))


def checked(stage, text):
    digest = sha256(text.encode()).hexdigest()
    if digest != DIGESTS[stage]:
        raise SystemExit(f"Unexpected SHA-256 for {stage} input: {digest}")
    print(f"{stage} SHA-256 {digest}", file=sys.stderr)
    return text


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=DIGESTS)
    stage = parser.parse_args().stage
    text = checked("head", head_input())
    if stage != "head":
        text = checked("split", text + split_input())
    if stage == "all":
        text = checked("all", text + block(7744883418))
    sys.stdout.buffer.write(text.encode())


if __name__ == "__main__":
    main()
