"""Verify the source table in mod.zig with rustc, without running any Rust."""
import json
from pathlib import Path
import re
import subprocess
import tempfile

RUSTC = str(Path(__file__).resolve().parents[4] / "tools/pinned-rustc")

here = Path(__file__).resolve().parent
codes = dict(re.findall(r"^    (\w+) = (\d+),", (here / "typed.zig").read_text(), re.M))
table = (here / "mod.zig").read_text().split("const cases = ", 1)[1].split("    };", 1)[0]
rows = re.findall(r'^        \.\{ (".*"), (null|\.\w+) \},$', table, re.M)
if not rows or len(rows) != table.count("        .{ "):
    raise SystemExit("unrecognized source table")
accepted = 0
with tempfile.TemporaryDirectory() as tmp:
    for literal, name in rows:
        source = json.loads(literal)
        expected = [] if name == "null" else [f"E{int(codes[name[1:]]):04}"]
        result = subprocess.run(
            [RUSTC, "--edition=2024", "--crate-type=lib", "--emit=metadata",
             "--error-format=json", "--out-dir", tmp, "-"],
            input=source, capture_output=True, text=True,
        )
        diagnostics = map(json.loads, result.stderr.splitlines())
        actual = [d["code"]["code"] for d in diagnostics if d.get("level") == "error" and d.get("code")]
        if result.returncode != int(bool(expected)) or actual != expected:
            raise SystemExit(f"{source}\nexpected {expected}, got {actual}\n{result.stderr}")
        accepted += not expected
print(f"rustc accepted {accepted} and matched {len(rows)-accepted} rejections")
