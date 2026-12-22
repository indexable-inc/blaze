"""From compiler/ run python3 src/rust/code/c_oracle.py with Zig on PATH."""
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory


def oracle(work):
    src = Path(__file__).resolve().parents[2]
    for path in src.iterdir():
        (work / path.name).symlink_to(path)
    random = Random(0x1221)
    c = ["typedef unsigned long long U;", "typedef long long I;"]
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
        types = random.choices("IU", k=n)
        args = ", ".join(f"{t} x{j}" for j, t in enumerate(types)) or "void"
        names.append(f"f{i}")
        c.append(f"static U f{i}({args}) {{ U v=1;")
        c.extend(f"v=v*31+(U)x{j};" for j in range(n))
        c.append("return v; }")
        flags = ",".join("true" if t == "I" else "false" for t in types)
        zig.append(f"try check(.{{.global=global}},callee({i}),&.{{{flags}}},{i});")
    c.append("U callee(U i) { static const U table[] = {" +
             ",".join("(U)&" + name for name in names) + "}; return table[i]; }")
    zig.append("}")
    (work / "oracle.c").write_text("\n".join(c))
    (work / "oracle.zig").write_text("\n".join(zig))
    run(["zig", "cc", "-O2", "-c", "oracle.c", "-o", "oracle.o"], cwd=work, check=True)
    run(["zig", "test", "oracle.zig", "oracle.o", "-lc", "--test-filter",
         "rust.code generated C signatures"], cwd=work, check=True)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        oracle(Path(directory))
