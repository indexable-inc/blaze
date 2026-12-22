"""python3 src/ladder/items_oracle.py LIBRARY OUT_DIR

Compare isolated primitive signatures. Keep only declarations also present verbatim
in the pinned source. The host rustdoc may predate the pinned compiler.
"""
import json
import pathlib
import re
import subprocess
import sys

RUSTC = str(pathlib.Path(__file__).resolve().parents[3] / "tools/pinned-rustc")

Path = pathlib.Path
library, out = map(Path, sys.argv[1:])
out = out.resolve()
out.mkdir(parents=True, exist_ok=True)
host = Path(subprocess.check_output([RUSTC, "--print", "sysroot"], text=True).strip())
root = host / "lib/rustlib/src/rust/library/core"
subprocess.run([host / "bin/rustdoc", "--edition", "2024", "-Zunstable-options", "--output-format",
                "json", "--document-private-items", "--crate-name", "core", "src/lib.rs",
                "-o", out], cwd=root, check=True)
index = json.loads((out / "core.json").read_bytes())["index"]


def spelling(t):
    if t is None or t == {"tuple": []}:
        return "()"
    if t == {"generic": "Self"}:
        return "Self"
    if "primitive" in t:
        return t["primitive"]
    for key, prefix in (("borrowed_ref", "&"), ("raw_pointer", "*")):
        if key in t:
            v = t[key]
            mut = "mut " if v["is_mutable"] else "const " if prefix == "*" else ""
            return prefix + mut + spelling(v["type"])
    raise ValueError


seen = set()
files = {}
samples = []
for item in index.values():
    if not isinstance(item["inner"], dict):
        continue
    fn = item["inner"].get("function")
    span = item["span"]
    if not fn or not span or fn["generics"]["params"] or fn["header"]["abi"] != "Rust":
        continue
    sig = fn["sig"]
    try:
        terms = [spelling(t) for _, t in sig["inputs"]] + [spelling(sig["output"])]
    except ValueError:
        continue
    name = span["filename"]
    if name not in files:
        target = library / "core" / name
        if not target.is_file() or not (root / name).is_file():
            continue
        files[name] = ((root / name).read_text().splitlines(), target.read_text())
    lines, pinned = files[name]
    i, col = span["begin"]
    decl = "\n".join([lines[i-1][col-1:], *lines[i:i+10]]).split("{")[0].strip()
    if decl not in pinned or not re.match(r"^(?:pub(?:\([^)]*\))? )?(?:const )?(?:unsafe )?fn " + re.escape(item["name"]) + r"\(", decl):
        continue
    if any(x in decl for x in ("$", "#", "!", ";", "//", "where", "/*")):
        continue
    # Exclude aliases and outer binders absent from the isolated declaration.
    names = re.findall(r"(?:->|:)\s*(?:&|\*)?\s*(?:(?:mut|const)\s+)?(\w+)", decl)
    if "'" in decl or any(not re.fullmatch(r"Self|[iu](?:8|16|32|64|128|size)|f(?:16|32|64|128)|str|bool|char", n) for n in names):
        continue
    key = (name, i, col)
    if key in seen:
        continue
    seen.add(key)
    decl = re.sub(r"^pub(?:\([^)]*\))? ", "", " ".join(decl.split()))
    decl = decl.replace("fn " + item["name"] + "(", f"fn sample{len(samples)}(")
    for before in reversed(lines[:i-1]):
        if before.strip() == "#[rustc_comptime]":
            decl = "#[rustc_comptime] " + decl
            break
        if not before.strip().startswith(("#", "//")):
            break
    flags = fn["header"]
    samples.append((decl, str(int(flags["is_const"])), str(int(flags["is_unsafe"])), *terms))
(out / "sample.rs").write_text("trait Sample {\n" + "".join(s[0] + ";\n" for s in samples) + "}\n")
(out / "expected.tsv").write_text("".join("\t".join(s[1:]) + "\n" for s in samples))
print(len(samples), "matching declarations")
subprocess.run(["zig", "build", "ladder", "--", "--rung=items", "--oracle", out], check=True)
