"""Check the syntax ladder's failures without compiling or expanding corpus data.

zig build ladder -- "$root" --rung=syntax --failures > failures.txt
python3 src/ladder/syntax_oracle.py "$root" failures.txt > src/rust/syntax/corpus.txt
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

RUSTC = str(Path(__file__).resolve().parents[3] / "tools/pinned-rustc")


def oracle(root, path):
    relative = path.relative_to(root)
    manifest = root / relative.parts[0] / "Cargo.toml"
    edition = tomllib.loads(manifest.read_text())["package"].get("edition", "2015")
    result = subprocess.run(
        [RUSTC, "-Zparse-crate-root-only", f"--edition={edition}",
         "--crate-name=probe", "--error-format=short", str(path)],
        env=dict(os.environ, RUSTC_BOOTSTRAP="1"), capture_output=True,
        text=True, errors="replace", timeout=30,
    )
    if result.returncode == 0:
        print(f"{relative} ({edition}) accepted by rustc", file=sys.stderr)
        return False
    # A bad toolchain or other infrastructure failure is not a rejection.
    match = re.search(r"^" + re.escape(str(path)) + r":(\d+:\d+): error(?:\[\w+\])?: (.*)$",
                      result.stderr, re.MULTILINE)
    if result.returncode != 1 or match is None:
        raise RuntimeError(result.stderr)
    print(f"{relative} ({edition}) {match[1]} {match[2]}")
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("log", type=Path)
    args = parser.parse_args()
    log = args.log.read_text(errors="replace")
    score = re.search(r"^syntax: \d+/\d+ crates, (\d+)/(\d+) files,", log, re.MULTILINE)
    paths = re.findall(r"^([^ \n].*?\.rs):\d+:\d+: ", log, re.MULTILINE)
    if not score or len(set(paths)) != int(score[2]) - int(score[1]):
        parser.error("expected a complete syntax ladder log with --failures")
    print(subprocess.check_output([RUSTC, "--version"], text=True).strip())
    print("RUSTC_BOOTSTRAP=1 rustc -Zparse-crate-root-only --edition=<edition> --crate-name=probe --error-format=short <path>")
    print("First error per rejected standalone root. No files excluded from scoring.\n")
    failures = [path for path in sorted(set(paths)) if not oracle(args.root, Path(path))]
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
