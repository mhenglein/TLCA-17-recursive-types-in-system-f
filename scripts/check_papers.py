"""Rebuild each standalone paper and check the main article's Lean links."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EPOCH = {
    "word-transfer": 1797292800,
    "current-results": 1797292800,
    "joint-carrier": 1797206400,
    "open-retractions": 1797120000,
    "one-test": 1797120000,
}


def check_links(source):
    links = re.findall(r"\\decl\{(\w+)\}\{(\d+)\}\{(\w+)\}", source)
    if not links or len(links) != source.count(r"\decl{"):
        raise ValueError("Missing or unrecognized Lean declaration links")
    for module, line, name in links:
        lines = (ROOT / "proof" / (module + ".lean")).read_text().splitlines()
        index = int(line) - 1
        expected = rf"^(?:inductive|theorem|def|lemma)\s+{name}\b"
        if not 0 <= index < len(lines) or not re.match(expected, lines[index]):
            raise ValueError(f"Check {module}.lean line {line} for {name}")
    print(f"Matched {len(links)} declaration links to the checked-out Lean sources.")


def main():
    check_links((ROOT / "paper/word-transfer.tex").read_text())
    with tempfile.TemporaryDirectory() as out:
        for stem, epoch in EPOCH.items():
            env = dict(os.environ, SOURCE_DATE_EPOCH=str(epoch), RAYON_NUM_THREADS="1")
            subprocess.run(["tectonic", "-Z", "deterministic-mode", "--outdir", out,
                            f"paper/{stem}.tex"], check=True, cwd=ROOT, env=env)
            pdf = stem + ".pdf"
            if (Path(out) / pdf).read_bytes() != (ROOT / "output/pdf" / pdf).read_bytes():
                raise ValueError(f"{pdf} differs from source. Rebuild with README instructions.")
            print(f"{pdf} matches byte for byte.")


if __name__ == "__main__":
    main()
