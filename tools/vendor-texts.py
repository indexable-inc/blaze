#!/usr/bin/env python3
"""Writes compiler/src/codegen/x86_64/vendor_texts.txt: what LLVM makes of a call of each AVX-512 function that the library declares.
usage: tools/vendor-texts.py LIBRARY   (~/.blaze/library/<digest>/library; needs clang). Then tools/asm-cases.py, which has these texts too.
A line is a name, its arguments, `->`, its result, `|` and the text, with `;` between instructions. An argument is `4x8` eight
elements of four bytes, `f4` `i4` scalars, `p` a pointer, `#` a constant that the text holds, `@` one that chooses the rounding, `!` one that can only be 4.
A text after `{feature}` has a form with VEX too, for processors with that feature.
Arguments are in the registers of the System V convention, and so is the result. A name that LLVM makes no such code for is printed."""
import concurrent.futures, glob, os, re, subprocess, sys, tempfile
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "compiler", "src", "codegen", "x86_64", "vendor_texts.txt")
VECTOR = {"i": ("i64", 8), "": ("float", 4), "d": ("double", 8), "h": ("half", 2), "bh": ("bfloat", 2)}
# The fewest features that do: a processor can lack the others.
FEATURES = ["avx512f", "avx512f,avx512vl", "avx512f,avx512dq", "avx512f,avx512bw", "avx512f,avx512vl,avx512dq", "avx512f,avx512vl,avx512bw", "avx512f,avx512cd,avx512vl,avx512dq,avx512bw,avx512vbmi,avx512vbmi2,avx512vnni,avx512ifma,avx512bitalg,avx512bf16,gfni,vaes,vpclmulqdq,sha512,sm3,sm4"]
FEATURES += ["avx512fp16,avx512vl", FEATURES[-1] + ",avx512fp16"]
OLDER = "avxvnni", "avxifma", "avxneconvert"
def split(s): return [x for x in re.split(r",(?![^(]*\))", s) if x.strip()]
def kind(t):
    """LLVM's types to try, and the shape."""
    t = t.strip()
    if t.startswith("*"): return ["ptr"], "p"
    if m := re.fullmatch(r"__m(\d+)(\w*)", t):
        e, size = VECTOR[m[2]]
        n = int(m[1]) // 8 // size
        return [f"<{n} x {e}>"] + ([f"<{int(m[1]) // 32} x i32>"] if m[2] == "bh" else []), f"{size}x{n}"
    if m := re.fullmatch(r"__mmask(\d+)", t): return [f"i{m[1]}", f"<{m[1]} x i1>", "<4 x i1>", "<2 x i1>"], f"i{int(m[1]) // 8}"
    m = re.fullmatch(r"([iuf])(\d+)(?:x(\d+))?", t)
    if not m: return None
    e = {"f16": "half", "f32": "float", "f64": "double"}[t.split("x")[0]] if m[1] == "f" else "i" + m[2]
    size = int(m[2]) // 8
    if m[3]: return [f"<{m[3]} x {e}>"] + [f"<{int(m[3]) * size // n} x i{n * 8}>" for n in (1, 2, 4) if m[1] != "f" and n != size], f"{size}x{m[3]}"
    masks = [f"<{n} x i1>" for n in (int(m[2]), 4, 2) if n <= int(m[2])] if m[1] == "u" else []
    return [e] + masks, m[1].replace("u", "i") + str(size)
def clang(d, ir, features, flags):
    with open(d + "/a.ll", "w") as f: f.write('target triple = "x86_64-unknown-linux-gnu"\n' + ir + 'attributes #0 = { nounwind "target-features"="' + ",".join("+" + x for x in features.split(",")) + '" }\n')
    r = subprocess.run(["clang", "--target=x86_64-unknown-linux-gnu", "-mllvm", "-x86-asm-syntax=intel", "-O1", "-S", *flags, "-x", "ir", d + "/a.ll", "-o", "-"], capture_output=True, text=True)
    return (r.stdout, "") if r.returncode == 0 else (None, r.stderr)
def module(name, types, shapes, out, out_shape, constants):
    """A function with our arguments that calls LLVM's with its own."""
    head, body, args = [], [], []
    for i, (t, s) in enumerate(zip(types, shapes)):
        if i in constants: args.append(f"{t} {constants[i]}"); continue
        if s[0] == "i" and t[0] == "<":
            n = int(t[1:].split()[0]); whole = int(s[1:]) * 8
            head.append(f"i{whole} %a{i}")
            if n < whole: body += [f"%t{i} = trunc i{whole} %a{i} to i{n}"]
            body.append(f"%b{i} = bitcast i{n} %{'t' if n < whole else 'a'}{i} to {t}"); args.append(f"{t} %b{i}")
        else: head.append(f"{t} %a{i}"); args.append(f"{t} %a{i}")
    call = f"call {out} @llvm.x86.{name}({', '.join(args)})"
    if out == "void": body += [call, "ret void"]; r = out
    elif out_shape[0] == "i" and out[0] == "<":
        n = int(out[1:].split()[0]); r = f"i{int(out_shape[1:]) * 8}"
        body += ["%r = " + call, f"%s = bitcast {out} %r to i{n}"] + ([f"ret {r} %s"] if r == f"i{n}" else [f"%z = zext i{n} %s to {r}", f"ret {r} %z"])
    else: body += ["%r = " + call, f"ret {out} %r"]; r = out
    return f"declare {out} @llvm.x86.{name}({', '.join(types)})\ndefine {r} @f({', '.join(head)}) #0 {{\n" + "\n".join(body) + "\n}\n"
def lines(text):
    got = [re.sub(r"\s+", " ", re.sub(r"\s*#.*", "", x)).strip() for x in text.splitlines() if x[:1] == "\t"]
    got = [x for x in got if x and x[0] != "."]
    if got[-1] != "ret": return None
    # Whoever runs the text clears the upper halves.
    got = [x for x in got[:-1] if x != "vzeroupper"]
    # LLVM names the comparisons by their constant, and 5 is `nlt`.
    return ";".join(re.sub(r"^vcmpnlt([ps][sdh]) (.*)$", r"vcmp\1 \2, 5", re.sub(r"^vcmple([ps][sdh]) (.*)$", r"vcmp\1 \2, 2", re.sub(r"^vcmpeq_uq([ps][sdh]) (.*)$", r"vcmp\1 \2, 8", re.sub(r"^vcmpneq([ps][sdh]) (.*)$", r"vcmp\1 \2, 4", x)))) for x in got)
def text(d, name, args, out):
    shapes, out_shape = [a[1] for a in args], out[1]
    # LLVM can have a mask as a number or as a vector of bits, and bf16 as pairs of them.
    # LLVM's releases differ in the size of the elements that some take.
    masks = [([a[0][min(pairs if a[0][0].endswith("bfloat>") else n if a[1][0] == "i" else 0, len(a[0]) - 1)] for a in args], out[0][min(n, len(out[0]) - 1) if out[1][:1] == "i" else 0]) for n in range(4) for pairs in (0, 1)]
    ways = masks + [([args[0][0][0]] + [a[0][min(n, len(a[0]) - 1)] for a in args[1:]], out[0][0]) for n in (1, 2, 3)]
    first = None
    for types, o in ways:
        fixed = set()
        while True:
            ok, err = clang(d, module(name, types, shapes, o, out_shape, {i: 4 for i in fixed}), FEATURES[-1], ["-emit-llvm", "-Xclang", "-disable-llvm-passes"])
            # It says which argument must be a constant.
            m = re.search(r"immarg operand has non-immediate parameter\n\w+ %a(\d+)", err)
            if ok or not m: break
            fixed.add(int(m[1]))
        if ok: break
        first = first or " / ".join(x for x in err.splitlines()[:2])
    else: return None, first
    last = max(fixed, default=None)
    # With too few features LLVM takes vectors apart.
    best = None
    for features in FEATURES:
        def run(n, features=features):
            got, err = clang(d, module(name, types, shapes, o, out_shape, {i: n if i == last else 5 for i in fixed}), features, [])
            return got and lines(got)
        got = run(4)
        if got and "call" not in got and "\n" not in got:
            # And it widens them, which is right but slow.
            cost = got.count(";"), "zmm" in got and not any(re.fullmatch(r"(1x64|2x32|4x16|8x8)", s) for s in shapes + [out_shape])
            if best is None or cost < best[0]: best = cost, got, run
    if best is None or best[0][0] > 3: return None, "no code"
    _, four, run = best
    if len(fixed) > 2: return None, "constants"
    if last is None:
        for feature in OLDER:
            if any(re.fullmatch(r"(1x64|2x32|4x16|8x8)", s) for s in shapes): break
            got = run(4, feature)
            if got and re.sub(r"\{vex\} ?", "", got) == four and got != four: return (shapes, f"{{{feature}}}" + four), None
        return (shapes, four), None
    eight = run(8)
    # What does without a feature may not round.
    if eight is None and run(8, FEATURES[-1]): four, eight = run(4, FEATURES[-1]), run(8, FEATURES[-1])
    if eight is None and ".round." in name and len(fixed) == 1: return (["!" if i in fixed else s for i, s in enumerate(shapes)], four), None
    shapes = ["#" if i in fixed else s for i, s in enumerate(shapes)]
    if eight and eight.count("sae}") == 1 and "sae}" not in four and re.sub(r"[ {;].*", "", eight) == re.sub(r"[ {;].*", "", four):
        shapes[last] = "@"
        # `$` stands for what only rounds, `@` for what only keeps faults quiet.
        four = eight.replace(", {rn-sae}", "$").replace(", {sae}", "@")
        if len(fixed) == 1: return (shapes, four), None
        return hold(shapes, four, 5)
    if len(fixed) != 1: return None, "two constants"
    # Some constants have bits that LLVM drops, and with some it swaps the operands.
    for was, other in (4, 8), (17, 16), (1, 2), (5, 9):
        four, eight = run(was), run(other)
        if four and eight and re.sub(rf"\b{other}\b", str(was), eight) == four:
            got = hold(shapes, four, was)
            if got[0]: return got
    return None, f"constant {four} / {eight}"
def hold(shapes, text, was):
    """The constant is the scale of an index or the last operand."""
    held = re.sub(rf"\+ {was}\*|(?<=, ){was}(?=$|;)", lambda m: "+ #*" if m[0][0] == "+" else "#", text)
    return ((shapes, held), None) if held.count("#") == 1 else (None, "constant " + text)
def one(item):
    name, args, out = item
    with tempfile.TemporaryDirectory() as d: return name, args, out, *text(d, name, args, out)

found, refused = {}, []
for path in sorted(glob.glob(sys.argv[1] + "/stdarch/crates/core_arch/src/x86*/**/*.rs", recursive=True)):
    source = re.sub(r"//[^\n]*", "", open(path).read())
    for name, args, out in re.findall(r'link_name = "llvm\.x86\.([^"]+)"\)?\]\s*(?:#\[[^\]]*\]\s*)*(?:pub )?(?:unsafe |safe )?fn \w+\s*\(([^;]*?)\)\s*(?:->\s*([^;]+))?;', source):
        if not (re.match(r"avx512(bf16|fp16)?\.", name) or name.endswith(".512")): continue
        args = [kind(a.split(":", 1)[-1]) for a in split(args)]
        out = kind(out) if out.strip() else (["void"], "")
        if out is None or None in args: refused.append((name, "types"))
        else: found[name] = (name, args, out)
if len(sys.argv) > 2: found = {n: x for n, x in found.items() if re.search(sys.argv[2], n)}
with concurrent.futures.ThreadPoolExecutor(2) as pool: done = list(pool.map(one, found.values()))
rows = []
for name, args, out, got, why in done:
    if got is None: refused.append((name, why))
    else: rows.append(" ".join([name, *got[0], "->", *([out[1]] if out[1] else [])]) + "|" + got[1] + "\n")
if len(sys.argv) > 2: print("".join(rows), end="")
else:
    with open(OUT, "w") as f: f.write("".join(sorted(rows)))
for name, why in refused: print("no text:", name, why, file=sys.stderr)
print(len(rows), file=sys.stderr)
