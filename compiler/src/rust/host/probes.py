"""Compare blaze-rustc with rustc on probe sources: probes.py [HOST_STORE] [WORD]

Needs `zig build host-scripts` and a host store with a published library.
Each block of probes.rs after a `//# name` line is one library crate.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
store = Path(sys.argv[1] if len(sys.argv) > 1 else Path.home() / ".blaze/corpus/host")
word = sys.argv[2] if len(sys.argv) > 2 else ""
ready = max(store.glob("ready-*"), key=lambda p: p.stat().st_mtime).read_text().split("\n")
library, digest = ready[3:5]
triple = "aarch64-apple-darwin"
ours = here.parents[2] / "zig-out/bin/blaze-rustc"
base = ["--edition=2021", "--crate-type=lib", "--emit=metadata", "--cap-lints=allow"]


def ask(case):
    name, text = case
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "probe.rs"
        source.write_text(text)
        args = [*base, "--out-dir", tmp, str(source)]
        theirs = subprocess.run(["rustc", "+nightly-2026-11-15", *args], capture_output=True, text=True, timeout=60)
        env = {"OUT_DIR": tmp, "HOST": triple, "TARGET": triple, "BLAZE_LIBRARY": library, "BLAZE_LIBRARY_OUTPUTS": str(store / f"library-{digest}")}
        mine = subprocess.run([ours, *args], capture_output=True, text=True, timeout=120, env=env)
        gap = Path(tmp) / ".blaze-probe-gap"
        reason = gap.read_text() if gap.exists() else mine.stderr.strip()
        errors = [line for line in theirs.stderr.splitlines() if line.startswith("error")]
        verdict = "gap" if gap.exists() else "same" if (mine.returncode == 0) == (theirs.returncode == 0) else "WRONG"
        return name, verdict, reason[:200], (errors or ["accepted"])[0][:120]


cases = [block.split("\n", 1) for block in (here / "probes.rs").read_text().split("//# ")[1:]]
with ThreadPoolExecutor(2) as pool:
    results = list(pool.map(ask, [c for c in cases if word in c[0]]))
for name, verdict, reason, theirs in results:
    if verdict != "same":
        print(f"{verdict} {name}\n  blaze: {reason or 'accepted'}\n  rustc: {theirs}")
count = {v: sum(r[1] == v for r in results) for v in ("same", "gap", "WRONG")}
print(", ".join(f"{n} {v}" for v, n in count.items()))
sys.exit(count["WRONG"] != 0)
