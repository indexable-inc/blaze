"""Test the items rung against a committed names revision before it lands.

Run from compiler/. Copy source into a private build tree. Keep the local
contract and reject drift. Remove this helper when names ships on main.
"""
import io
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

if len(sys.argv) < 3:
    sys.exit("usage: python3 src/ladder/items_snapshot.py NAMES_REF DIR [ladder options]")
if Path("src/rust/names/crate.zig").exists():
    sys.exit("names is present. Run zig build ladder -- DIR --rung=items")
revision = subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options",
                                    sys.argv[1] + "^{commit}"], text=True).strip()
archive = subprocess.check_output(["git", "archive", revision, "src/rust/names"])
with tempfile.TemporaryDirectory(prefix="items-snapshot-") as tmp:
    root = Path(tmp)
    shutil.copytree("src", root / "src")
    with tarfile.open(fileobj=io.BytesIO(archive)) as files:
        for entry in files:
            if not entry.isfile() or not entry.name.endswith(".zig"):
                continue
            target = root / "src/rust/names" / Path(entry.name).name
            data = files.extractfile(entry).read()
            if target.exists() and target.read_bytes() != data:
                sys.exit("incompatible names file: " + target.name)
            target.write_bytes(data)
    with (root / "src/rust/mod.zig").open("a") as mod:
        mod.write('\npub const names = @import("names/crate.zig");\n')
    binary = root / "ladder"
    subprocess.run(["zig", "build-exe", root / "src/ladder_main.zig", "-lc",
                    "-O", "fast", "-femit-bin=" + str(binary)], check=True)
    subprocess.run([binary, *sys.argv[2:], "--rung=items"], check=True)
