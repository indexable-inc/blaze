"""Ask rustc every compiler probe that build scripts asked, and compare with the answers we stored for them.

probes_stored.py [DIR]    DIR is ~/.blaze/corpus/host/probes, which `blaze-ladder --scripts` fills
"""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile

RUSTC = str(Path(__file__).resolve().parents[4] / "tools/pinned-rustc")

store = Path(sys.argv[1]) if len(sys.argv) > 1 else Path.home() / ".blaze/corpus/host/probes"
answers = {}
for path in store.iterdir():
    question, _, by = path.name.partition("-")
    if by and (question not in answers or path.stat().st_mtime > answers[question].stat().st_mtime):
        answers[question] = path


def place(tmp, name):
    path = (tmp / name.removeprefix("/")).resolve() if name.startswith(("/out", "/source")) else (tmp / "source" / name).resolve()
    assert path.is_relative_to(tmp), name
    path.parent.mkdir(parents=True, exist_ok=True)
    return path


def ask(question):
    asked = json.loads((store / f"{question}.json").read_text())
    [(kind, text)] = json.loads(answers[question].read_text()).items()
    with tempfile.TemporaryDirectory() as made:
        tmp = Path(made).resolve()
        (tmp / "out/probe").mkdir(parents=True)
        (tmp / "source").mkdir()
        stdin = None
        for file in asked["files"]:
            if file["name"] != "-":
                place(tmp, file["name"]).write_text(file["text"])
            elif stdin is None:
                stdin = file["text"]
        args = []
        for arg in asked["args"]:
            head, eq, path = arg.rpartition("=")
            args.append(f"{head}{eq}{place(tmp, path)}" if path.startswith(("/out", "/source")) else arg)
        real = subprocess.run([RUSTC, *args], input=stdin or "", capture_output=True, text=True, errors="replace", cwd=tmp / "source", timeout=60)
    same = (kind == "stdout") == (real.returncode == 0) and (kind != "stdout" or not text or text == real.stdout)
    errors = [e for e in real.stderr.splitlines() if e.startswith("error")]
    return "gap" if kind == "gap" else "same" if same else "WRONG", asked["args"], text or "accepted", (errors or ["accepted"])[0]


count = dict.fromkeys(("same", "gap", "WRONG"), 0)
with ThreadPoolExecutor(4) as pool:
    for question, (verdict, args, ours, theirs) in zip(answers, pool.map(ask, answers)):
        count[verdict] += 1
        if verdict != "same":
            print(f"{verdict} {question[:12]} {' '.join(args)}\n  blaze: {ours[:200]}\n  rustc: {theirs[:200]}")
print(", ".join(f"{n} {v}" for v, n in count.items()))
sys.exit(count["WRONG"] != 0)
