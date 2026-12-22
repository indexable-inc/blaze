"""On Apple silicon run python3 src/rust/code/c_oracle.py from compiler/.
Pass one or more of apple_arm64 aapcs64 sysv win64 to restrict the run.
The x86 tests run under Rosetta. All generated code runs in the test process.
"""
from pathlib import Path
from random import Random
import re
from subprocess import run
import sys
from tempfile import TemporaryDirectory


def aapcs(work, source, names):
    # Keep the Linux compiler's leaf instructions. Only labels and section
    # directives change for Mach-O. Reserve Darwin's platform register.
    (work / "leaf.c").write_text("\n".join(source))
    run(["zig", "cc", "-target", "aarch64-linux-gnu", "-O2", "-S", "-g0",
         "-ffixed-x18", "-fno-vectorize", "-fno-slp-vectorize", "-fno-stack-protector",
         "leaf.c", "-o", "leaf.s"], cwd=work, check=True)
    asm = (work / "leaf.s").read_text()
    text = [".text", ".p2align 2"]
    for name in names:
        body = asm.split(f"\n{name}:", 1)[1].split(".Lfunc_end", 1)[0]
        instructions = [line for line in body.splitlines() if re.match(r"^\s+[a-z]", line)]
        if not instructions or instructions[-1].strip() != "ret" or any(
            re.search(r"\b(?:bl|blr|svc|x18|w18)\b|\.L", line) for line in instructions
        ):
            raise ValueError(body)
        text.extend([f".globl _{name}", f"_{name}:", *instructions])
    (work / "leaf.s").write_text("\n".join(text) + "\n")
    return ["leaf.s"]


def oracle(work, abi):
    x86 = abi in ("sysv", "win64")
    target = ["-target", "x86_64-macos" if x86 else "aarch64-macos"]
    attr = "__attribute__((ms_abi)) " if abi == "win64" else ""
    random = Random(0x1221)
    header = ["typedef unsigned long long U;"]
    widths = [f"{s}{w}" for s in "iu" for w in (8, 16, 32, 64)]
    header.extend(f"typedef {'signed' if t[0]=='i' else 'unsigned'} {base} {t};"
                  for t, base in zip(widths, ["char", "short", "int", "long long"] * 2))
    c = header.copy()
    declarations = header.copy()
    zig = ['const std = @import("std");', 'const ty = @import("rust/types/ty.zig");',
           'const check = @import("rust/code/native_test.zig").checkC;',
           'extern fn callee(i: usize) callconv(.c) usize;',
           'test "rust.code generated C signatures" {',
           'const global = try std.testing.allocator.create(ty.Global);',
           'defer std.testing.allocator.destroy(global);',
           'try global.init(std.testing.allocator); defer global.deinit();']
    names = []
    for i in range(66):
        n = i % 33
        types = random.choices(widths, k=n)
        args = ", ".join(f"{t} x{j}" for j, t in enumerate(types)) or "void"
        names.append(f"f{i}")
        signature = f"{attr}U f{i}({args})"
        declarations.append(signature + ";")
        c.append(signature + " { U v=1;")
        c.extend(f"v=v*31+(U)x{j};" for j in range(n))
        c.append("return v; }")
        flags = ",".join("." + t for t in types)
        zig.append(f"try check(.{abi},.{{.global=global}},callee({i}),&.{{{flags}}},{i});")
    extra = []
    if abi == "aapcs64":
        extra = aapcs(work, c, names)
        c = declarations
    c.append("U callee(U i) { static const U table[] = {" +
             ",".join("(U)&" + name for name in names) + "}; return table[i]; }")
    zig.append("}")
    (work / "oracle.c").write_text("\n".join(c))
    (work / "oracle.zig").write_text("\n".join(zig))
    run(["zig", "cc", *target, "-O2", "-c", "oracle.c", "-o", "oracle.o"], cwd=work, check=True)
    run(["zig", "test", *target, "--test-no-exec", "-femit-bin=oracle-test",
         "oracle.zig", "oracle.o", *extra, "-lc", "--test-filter",
         "rust.code generated C signatures"], cwd=work, check=True)
    run([str(work / "oracle-test")], cwd=work, check=True)
    print(f"{abi} {len(names)} signatures x 2048 passed", flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        root = Path(directory)
        for path in Path(__file__).resolve().parents[2].iterdir():
            (root / path.name).symlink_to(path)
        for convention in sys.argv[1:] or ["apple_arm64", "aapcs64", "sysv", "win64"]:
            oracle(root, convention)
