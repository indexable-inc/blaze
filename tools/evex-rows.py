#!/usr/bin/env python3
"""Writes compiler/src/codegen/x86_64/evex_rows.txt: the encoding of every instruction with EVEX or VEX, read out of what LLVM's assembler
makes of each of its mnemonics with each shape of operands.
usage: tools/evex-rows.py     Needs clang. Then tools/asm-cases.py, which checks the assembler against the same rows.
A line is NAME ENCODING MAP PREFIX W LENGTH OPCODE DIGIT SCALE ROLES OPERANDS FLAGS. ENCODING is `e` for EVEX, `v` for VEX, `x` for VEX that only `{vex}` before the name asks for. SCALE is what one byte of displacement counts in. ROLES has one letter for each operand: `r` and `m` are the fields of ModRM, `v` the one of the prefix, `i` is the last byte.
OPERANDS: x y z vectors, k a mask, d q general registers, a number the bytes in memory, `4y` elements of 4 bytes at the indices in a ymm.
Forms that differ only in that a register stands for memory are one line, as in `x/16`. FLAGS: k mask, z zeroing, bN broadcasts elements
of N bytes, e a rounding, s0 and s2 quiet faults with that length, or `-`."""
import itertools, os, re, struct, subprocess, sys, tempfile
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "compiler", "src", "codegen", "x86_64", "evex_rows.txt")
MARK = bytes.fromhex("0102fefdaabbccdd")
FEATURES = "avx512f avx512cd avx512vl avx512dq avx512bw avx512vbmi avx512vbmi2 avx512vnni avx512ifma avx512bitalg avx512bf16 avx512fp16 avx512vpopcntdq avx512vp2intersect gfni vaes vpclmulqdq avxvnni avxifma avxneconvert".split()
SIZES = {1: "byte", 2: "word", 4: "dword", 8: "qword", 16: "xmmword", 32: "ymmword", 64: "zmmword"}
WIDTH = {"x": 16, "y": 32, "z": 64, "d": 4, "q": 8}

def names():
    """The table of the assembler in clang: each name after its length."""
    path = subprocess.run(["xcrun", "-f", "clang"] if sys.platform == "darwin" else ["which", "clang"], capture_output=True, text=True).stdout.strip()
    data = open(os.path.realpath(path), "rb").read()
    found = set()
    for m in re.finditer(rb"[\x04-\x14](?=[vk][a-z0-9]{3})", data):
        n = data[m.start()]
        s = data[m.start() + 1:m.start() + 1 + n]
        # A neighbour that is in the table too tells it from other text.
        end = m.start() + 1 + n
        if re.fullmatch(rb"[a-z0-9]+", s) and len(s) == n and data[end] < 0x20 and re.fullmatch(rb"[a-z0-9.]+", data[end + 1:end + 1 + data[end]] or b" "): found.add(s.decode())
    # It writes two masks, and its text names one of them.
    return sorted(n for n in found if not n.startswith("vp2intersect"))

def number(kind, i, old): return 2 + i if kind == "k" else 12 + i if kind in "dq" else (8 if old else 17) + i
def operand(kind, i, old=False):
    if kind in "xyz": return f"{kind}mm{number(kind, i, old)}"
    if kind == "k": return f"k{number(kind, i, old)}"
    if kind in "dq": return f"r{number(kind, i, old)}" + "d" * (kind == "d")
    if kind == "i": return "7"
    if m := re.fullmatch(r"(\d+)([xyz])", kind): return f"{SIZES[int(m[1])]} ptr [rax + {m[2]}mm20*1 + 64]"
    return f"{SIZES[int(kind)]} ptr [rax + 64]"
def text(name, kinds, mask="", last="", cast="", old=False):
    parts = [operand(k, i, old) for i, k in enumerate(kinds)]
    if cast: parts = [p + cast if "ptr" in p else p for p in parts]
    parts[0] += mask
    # Before a number and before a general register.
    if last: parts.insert(len(parts) - (kinds[-1] in "idq" and len(kinds) > 2), last)
    return name + " " + ", ".join(parts)
def assemble(lines):
    """The bytes of each line, or None."""
    lines = list(lines)
    with tempfile.TemporaryDirectory() as d:
        base = ["clang", "--target=x86_64-unknown-linux-gnu", "-c", *["-m" + f for f in FEATURES]]
        path = d + "/a.s"
        with open(path, "w") as f: f.write(".intel_syntax noprefix\n" + "\n".join(lines) + "\n")
        r = subprocess.run([*base, "-ferror-limit=0", path, "-o", d + "/a.o"], capture_output=True, text=True)
        bad = {int(n) - 2 for n in re.findall(r"a\.s:(\d+):\d+: error", r.stderr)}
        good = [i for i in range(len(lines)) if i not in bad]
        mark = "\n.byte " + ",".join(map(str, MARK)) + "\n"
        with open(path, "w") as f: f.write(".intel_syntax noprefix\n" + "".join(lines[i] + mark for i in good))
        r = subprocess.run([*base, path, "-o", d + "/a.o"], capture_output=True, text=True)
        if r.returncode: sys.exit(r.stderr[:3000])
        b = open(d + "/a.o", "rb").read()
        off, = struct.unpack_from("<Q", b, 0x28)
        size, n, _ = struct.unpack_from("<HHH", b, 0x3a)
        heads = [struct.unpack_from("<IIQQQQIIQQ", b, off + i * size) for i in range(n)]
        code = max((b[h[4]:h[4] + h[5]] for h in heads if h[1] == 1 and h[2] & 4), key=len).split(MARK)
        out = [None] * len(lines)
        for i, x in zip(good, code): out[i] = x
        return out

def decode(kinds, b, old):
    """The fields of the encoding, and which operand is in which. None for one of the older encodings."""
    if b[0] == 0x67 or b[0] not in (0x62, 0xc4, 0xc5): return None
    if b[0] == 0x62:
        p0, p1, p2, op, modrm = b[1:6]
        fields = "e", p0 & 7, p1 & 3, p1 >> 7, p2 >> 5 & 3, op
        reg = (~p0 >> 7 & 1) << 3 | (~p0 >> 4 & 1) << 4 | modrm >> 3 & 7
        rm = (~p0 >> 5 & 1) << 3 | (~p0 >> 6 & 1) << 4 | modrm & 7
        v = (~p2 >> 3 & 1) << 4 | ~p1 >> 3 & 15
    else:
        if b[0] == 0xc5: r, x, base, m, w, p = b[1] >> 7, 1, 1, 1, 0, b[1]; rest = b[2:]
        else: r, x, base, m, w, p = b[1] >> 7, b[1] >> 6 & 1, b[1] >> 5 & 1, b[1] & 31, b[2] >> 7, b[2]; rest = b[3:]
        op, modrm = rest[:2]
        fields = "v", m, p & 3, w, p >> 2 & 1, op
        reg, rm, v = (1 - r) << 3 | modrm >> 3 & 7, (1 - base) << 3 | modrm & 7, ~p >> 3 & 15
    roles = ""
    for i, k in enumerate(kinds):
        if k == "i": roles += "i"; continue
        if k[0].isdigit():
            if modrm >> 6 == 3: sys.exit(f"memory {kinds} {b.hex()}")
            roles += "m"; continue
        n = number(k, i, old)
        where = [c for c, x in (("r", reg), ("m", rm if modrm >> 6 == 3 else None), ("v", v)) if x == n]
        if len(where) != 1: return None
        roles += where[0]
    # LLVM takes a number for a rounding here, which no other assembler does.
    if fields[4] == 3: return None
    digit = "-" if "r" in roles else str(reg & 7)
    head = {0x62: 6, 0xc5: 4, 0xc4: 5}[b[0]]
    # A name can hold the last byte, and then it is another name for something that has a row.
    if len(b) != head + (kinds[-1] == "i") + (0 if modrm >> 6 == 3 else 1 + (modrm & 7 == 4)): return None
    if modrm >> 6 == 3: return (*fields, digit, roles), None
    if modrm >> 6 != 1: sys.exit("a displacement of four bytes")
    return (*fields, digit, roles), 64 // b[head + (modrm & 7 == 4)]

def main():
    all_names = names()
    kinds = "xyzkdq"
    shapes = [s for n in (1, 2, 3) for s in itertools.product(kinds, repeat=n)]
    shapes += [s for n in (1, 2, 3) for s in itertools.product(kinds, repeat=n) if n > 1 for s in [s + ("i",)]]
    sizes = [str(n) for n in SIZES]
    # Only from memory, only to it, and at a vector of addresses.
    vectors = "xyz"
    shapes += [(r, m) for r in kinds for m in sizes] + [(m, r) for r in kinds for m in sizes] + [(r, r, m) for r in vectors for m in sizes]
    shapes += [(r, m, "i") for r in kinds for m in sizes] + [(m, r, "i") for r in kinds for m in sizes] + [(r, r, m, "i") for r in vectors for m in sizes] + [("k", r, m, "i") for r in vectors for m in sizes] + [("k", r, m) for r in vectors for m in sizes]
    probes = [(n, s, "") for n in all_names for s in shapes]
    probes += [(n, s, " {k1}") for n in all_names if "gather" in n or "scatter" in n for r in vectors for i in vectors for e in "48" for s in ((r, e + i), (e + i, r))]
    print(len(all_names), "names", len(probes), "probes", file=sys.stderr)
    forms, scales = {}, {}
    # With registers that only EVEX has, and then without, which finds the forms with VEX.
    for old in (False, True):
        for at in range(0, len(probes), 200_000):
            some = [p for p in probes[at:at + 200_000] if not old or ("z" not in p[1] and not p[2])]
            for (n, s, mask), b in zip(some, assemble(text(n, s, mask, old=old) for n, s, mask in some)):
                d = b and decode(s, b, old)
                if d and (d[0][0] == "v" or not old): forms[n, s, d[0][0]], scales[n, s, d[0][0]] = d
    # Where the name alone has only EVEX.
    some = [(n, s) for n, s, form in forms if form == "e" and (n, s, "v") not in forms and "z" not in s]
    for (n, s), b in zip(some, assemble("{vex} " + text(n, s, old=True) for n, s in some)):
        d = b and decode(s, b, True)
        if d and d[0][0] == "v": forms[n, s, "x"], scales[n, s, "x"] = ("x", *d[0][1:]), d[1]
    # What else each form takes.
    more = []
    for n, s, form in forms:
        if form != "e": continue
        # A gather always has a mask.
        if any(k[0].isdigit() and not k.isdigit() for k in s): continue
        more += [(n, s, "k", text(n, s, " {k1}")), (n, s, "z", text(n, s, " {k1} {z}"))]
        if not any(k.isdigit() for k in s): more += [(n, s, "e", text(n, s, last="{rn-sae}")), (n, s, "s", text(n, s, last="{sae}"))]
    # A broadcast names the size of an element, which is no size of the operand.
    wide = [(n, s, i) for n, s, form in forms if form == "e" for i, k in enumerate(s) if k in ("8", "16", "32", "64")]
    for n, s, i in wide:
        for e in (2, 4, 8):
            c = int(s[i]) // e
            if c > 1: more.append((n, s, f"b{e}", text(n, s[:i] + (str(e),) + s[i + 1:], cast=f"{{1to{c}}}")))
    flags = {}
    for (n, s, what, _), b in zip(more, assemble(x[3] for x in more)):
        if b is None or b[0] != 0x62: continue
        if what == "s": what += str(b[3] >> 5 & 3)
        if what[0] == "e" and b[3] >> 5 & 3: sys.exit("rounding " + n)
        flags.setdefault((n, s), set()).add(what)
    # A register and memory in one place.
    merged, gone = {}, set()
    for (n, s, _), d in sorted(forms.items()):
        at = d[7].find("m")
        merged.setdefault((n, d, s[:at], s[at + 1:]) if at >= 0 else (n, d, s, ()), []).append((s, s[at] if at >= 0 else None))
    lines = []
    for (n, d, before, after), some in merged.items():
        places = sorted({p for _, p in some if p}, key=lambda p: (p[0].isdigit(), WIDTH.get(p, 0), p))
        f = set().union(*(flags.get((n, s), set()) for s, _ in some if d[0] == "e"))
        # One byte of displacement counts in these.
        scale = {scales[n, s, d[0]] for s, _ in some} - {None} or {0}
        if len(scale) != 1: sys.exit(f"scale {n} {scale}")
        head = f"{n} {d[0]} {d[1]} {d[2]} {d[3]} {d[4]} {d[5]:02x} {d[6]} {scale.pop()} {d[7]} "
        operands = ",".join([*before, "/".join(places), *after]) if places else ",".join(before)
        lines.append(head + operands + " " + ("".join(sorted(f, key=lambda x: "kzbes".index(x[0]))) or "-"))
    lines.sort()
    with open(OUT, "w") as f: f.write("\n".join(lines) + "\n")
    print(len(lines), "rows of", len({x.split()[0] for x in lines}), "names", file=sys.stderr)
if __name__ == "__main__": main()
