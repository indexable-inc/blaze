#!/usr/bin/env python3
"""Writes compiler/src/codegen/x86_64/vendor_cases.txt: each `llvm.x86.*` function that the library declares.
usage: tools/vendor-cases.py LIBRARY   (~/.blaze/library/<digest>/library)
A line is a name, its arguments, `->` and its results: `4x8` eight elements of four bytes, `f4` `i4` scalars, `p` a pointer."""
import glob, os, re, sys
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "compiler", "src", "codegen", "x86_64", "vendor_cases.txt")
NAMED = {"__m128i": "8x2", "__m256i": "8x4", "__m512i": "8x8", "__m128": "4x4", "__m256": "4x8", "__m512": "4x16", "__m128d": "8x2", "__m256d": "8x4", "__m512d": "8x8",
         "__m128h": "2x8", "__m256h": "2x16", "__m512h": "2x32", "__m128bh": "2x8", "__m256bh": "2x16", "__m512bh": "2x32"}
def shape(t):
    t = t.strip()
    if t.startswith("*"): return "p"
    if t in NAMED: return NAMED[t]
    if m := re.fullmatch(r"__mmask(\d+)", t): return f"i{int(m[1]) // 8}"
    m = re.fullmatch(r"([iuf])(\d+)(?:x(\d+))?", t) or re.fullmatch(r"(bf)(16)(?:x(\d+))?", t)
    if not m: return "?" + re.sub(r"\W", "", t)
    size = int(m[2]) // 8
    return f"{size}x{m[3]}" if m[3] else f"{m[1][-1].replace('u', 'i')}{size}"
def split(s): return [x for x in re.split(r",(?![^(]*\))", s) if x.strip()]
found = {}
for path in sorted(glob.glob(sys.argv[1] + "/stdarch/crates/core_arch/src/x86*/**/*.rs", recursive=True)):
    text = re.sub(r"//[^\n]*", "", open(path).read())
    names = len(re.findall(r'link_name = "llvm\.x86\.', text))
    got = re.findall(r'link_name = "llvm\.x86\.([^"]+)"\)?\]\s*(?:#\[[^\]]*\]\s*)*(?:pub )?(?:unsafe |safe )?fn \w+\s*\(([^;]*?)\)\s*(?:->\s*([^;]+))?;', text)
    if len(got) != names: sys.exit(f"{path}: {names} names, {len(got)} functions")
    for name, args, out in got:
        out = out.strip()
        results = split(out[1:-1]) if out.startswith("(") else [out] if out else []
        found[name] = " ".join([name, *(shape(a.split(":", 1)[-1]) for a in split(args)), "->", *(shape(r) for r in results)])
with open(OUT, "w") as f: f.write("".join(found[n] + "\n" for n in sorted(found)))
print(len(found))
