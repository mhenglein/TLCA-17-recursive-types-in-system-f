"""Rebuild the source check for LICS 1987 page 31 at the pinned proof revision."""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MANIFEST = "2a7385532f1d64ba1e441c38c04db5805515c90af40b04dd976b4071016d232b"
SUPPLEMENTS = {
    "LICS1987": "a1e2bfd1dc8f619067d12a824b0afe05af50c6352c6b88ed79ccd432003be98c",
    "OnlyData": "c63167321cc692da549306140f1ece98d2f95d0f0f8f174c4b9c7c7eab380a23",
}
STANDARD = "[propext, Classical.choice, Quot.sound]"
EXPECTED = {
    "LICS1987": {
        "licensed": "[propext]",
        **dict.fromkeys(["typed", "direct", "bound", "closed", "control"], STANDARD),
    },
    "OnlyData": {
        **dict.fromkeys(["Data.lift", "Data.shift"], "[propext, Quot.sound]"),
        **dict.fromkeys(["Data.subst", "Data.sound", "Data.noData", "Data.controlHasNoInput"], STANDARD),
    },
}


def read(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError("Bad SHA-256 for " + path.name)
    return data


def main():
    path = HERE.parents[1] / "proof"
    manifest = read(path / "sources.sha256", MANIFEST)
    data = {}
    for line in manifest.decode().splitlines():
        checksum, name = line.split()
        data[name[:-5]] = read(path / name, checksum)
    for module, checksum in SUPPLEMENTS.items():
        data[module] = read(HERE / (module + ".lean"), checksum)
    used = {"OnlyData"}
    for module in reversed(data):
        if module in used:
            used.update(re.findall(r"^import (\w+)$", data[module].decode(), re.M))
    if not SUPPLEMENTS.keys() <= used <= data.keys():
        raise ValueError("Missing supplement or untracked import")
    if hasattr(os, "nice"):
        os.nice(10)
    with TemporaryDirectory(prefix="TLCA-17-page31-") as wd:
        root = Path(wd)
        (root / "lean-toolchain").write_text("v4.33.1\n")
        env = dict(os.environ, LEAN_PATH=wd, LEAN_NUM_THREADS="1")

        def run(*args, timeout=180):
            result = subprocess.run(args, cwd=root, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, timeout=timeout, text=True)
            if result.returncode:
                raise RuntimeError(result.stdout)
            return result.stdout

        tools = Path(run("lean", "--print-prefix").strip()) / "bin"
        version = run(tools / "lean", "--version").strip()
        if "version 4.33.1," not in version:
            raise ValueError(version)
        print(version, flush=True)
        print(f"PASS. {len(data)-len(SUPPLEMENTS)} pinned sources and both supplements matched.", flush=True)
        for module, src in data.items():
            if module not in used:
                continue
            (root / (module + ".lean")).write_bytes(src)
            report = run(tools / "lean", "-j1", "-DwarningAsError=true",
                         "-o", module + ".olean", module + ".lean")
            if module in SUPPLEMENTS:
                expected = [f"'Page31.{key}' depends on axioms: {value}"
                            for key, value in EXPECTED[module].items()]
                if report.splitlines() != expected:
                    raise ValueError("Unexpected axiom audit\n" + report)
                print(report, end="", flush=True)
        print(f"PASS. Compiled {len(used)-len(SUPPLEMENTS)} imports and both supplements.", flush=True)
        kernel = run(tools / "leanchecker", "--fresh", "-v", "OnlyData", timeout=900)
        if "replaying OnlyData with --fresh" not in kernel.splitlines():
            raise RuntimeError(kernel)
        print(kernel.strip())
        print("PASS. Fresh kernel replay of OnlyData, LICS1987 and their imports.")


if __name__ == "__main__":
    main()
