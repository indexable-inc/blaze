"""Compare our answers to compiler probes with those of rustc: probes.py [WORD]

Needs `zig build ladder-score`. Each block of probes.rs after a `//# name` line is one library crate.
"""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile

RUSTC = str(Path(__file__).resolve().parents[4] / "tools/pinned-rustc")

here = Path(__file__).resolve().parent
word = sys.argv[1] if len(sys.argv) > 1 else ""
triple = "aarch64-apple-darwin"
base = ["--edition=2021", "--crate-type=lib", "--emit=metadata", "--cap-lints=allow", "-"]
cases = [block.split("\n", 1) for block in (here / "probes.rs").read_text().split("//# ")[1:]]
cases = [case for case in cases if word in case[0]]


def rustc(case):
    with tempfile.TemporaryDirectory() as tmp:
        return subprocess.run([RUSTC, "--out-dir", tmp, *base], input=case[1], capture_output=True, text=True, timeout=60)


asked = "".join(json.dumps({"host": triple, "target": triple, "args": base, "files": [{"name": "-", "text": text}]}) + "\n" for _, text in cases)
ours = subprocess.run([here.parents[2] / "zig-out/bin/blaze-ladder", "--probe"], input=asked, stdout=subprocess.PIPE, text=True, timeout=600, check=True)
with ThreadPoolExecutor(2) as pool:
    theirs = list(pool.map(rustc, cases))
count = dict.fromkeys(("same", "gap", "WRONG"), 0)
answers = ours.stdout.splitlines()
assert len(answers) == len(cases)
for (name, _), line, real in zip(cases, answers, theirs):
    [(kind, text)] = json.loads(line).items()
    verdict = "gap" if kind == "gap" else "same" if (kind == "stdout") == (real.returncode == 0) else "WRONG"
    count[verdict] += 1
    if verdict != "same":
        errors = [e for e in real.stderr.splitlines() if e.startswith("error")]
        print(f"{verdict} {name}\n  blaze: {text[:200] or 'accepted'}\n  rustc: {(errors or ['accepted'])[0][:120]}")
print(", ".join(f"{n} {v}" for v, n in count.items()))
sys.exit(count["WRONG"] != 0)
