"""On Apple silicon run python3 src/rust/code/c_oracle.py from compiler/.
Pass one or more of apple_arm64 aapcs64 sysv win64 to restrict the run.
Pass x86_tests to run the rust.code native suite under Rosetta. All generated code runs in the test process.
"""
from pathlib import Path
from random import Random
import re
from subprocess import run
import sys
from tempfile import TemporaryDirectory


def aapcs(work, source, names):
    # Keep the Linux compiler's instructions. Only labels and section
    # directives change for Mach-O. Reserve Darwin's platform register.
    (work / "leaf.c").write_text("\n".join(source))
    run(["zig", "cc", "-target", "aarch64-linux-gnu", "-O2", "-S", "-g0",
         "-ffixed-x18", "-fno-vectorize", "-fno-slp-vectorize", "-fno-stack-protector",
         "leaf.c", "-o", "leaf.s"], cwd=work, check=True)
    asm = (work / "leaf.s").read_text()
    text = [".text", ".p2align 2"]
    for name in names:
        body = asm.split(f"\n{name}:", 1)[1].split(".Lfunc_end", 1)[0]
        instructions = [line.replace(".LBB","LBB") for line in body.splitlines()
                        if re.match(r"^(?:\s+[a-z]|\.LBB[0-9_]+:)", line)]
        calls = sum(bool(re.search(r"\bblr\b", line)) for line in instructions)
        if calls != int(name == "invoke") or not instructions or instructions[-1].strip() != "ret" or any(
            re.search(r"\b(?:bl|svc|x18|w18)\b|\.L", line) for line in instructions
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
    header = ["typedef unsigned __int128 u128;", "typedef unsigned long long U;", "typedef float f32;", "typedef double f64;"]
    widths = [f"{s}{w}" for s in "iu" for w in (8, 16, 32, 64)]
    header.extend(f"typedef {'signed' if t[0]=='i' else 'unsigned'} {base} {t};"
                  for t, base in zip(widths, ["char", "short", "int", "long long"] * 2))
    pairs = [("u64","u64"),("f64","f64"),("u64","f64"),("f64","u64"),("u8","u8"),("u16","u16"),("u32","u32"),("u8","u32"),("u32","u16"),("f32","f32")]
    for k,(left,right) in enumerate(pairs):
        header.append(f"typedef struct {{ {left} a; {right} b; }} Pair{k};")
    for width in (3, 4, 7):
        header.append(f"typedef struct {{ U a[{width}]; }} Record{width};")
    c = header.copy()
    declarations = header.copy()
    zig = ['const std = @import("std");', 'const ty = @import("rust/types/ty.zig");',
           'const check = @import("rust/code/native_test.zig").checkC;',
           'const mixed = @import("rust/code/float_oracle.zig").check;',
           'extern fn invoke(ptr: usize, seed: u64, i: [*]const i32, d: [*]const f64) callconv(.c) u64;',
           'extern fn callee(i: usize) callconv(.c) usize;',
           'test "rust.code generated C signatures" {',
           'const global = try std.testing.allocator.create(ty.Global);',
           'defer std.testing.allocator.destroy(global);',
           'try global.init(std.testing.allocator); defer global.deinit();']
    names = []
    for i in range(69):
        n = i % 33 if i < 66 else (33, 64, 129)[i - 66]
        types = random.choices(widths, k=n)
        args = ", ".join(f"{t} x{j}" for j, t in enumerate(types)) or "void"
        names.append(f"probe{i}")
        signature = f"{attr}U probe{i}({args})"
        declarations.append(signature + ";")
        c.append(signature + " { U v=1;")
        c.extend(f"v=v*31+(U)x{j};" for j in range(n))
        c.append("return v; }")
        flags = ",".join("." + t for t in types)
        zig.append(f"try check(.{abi},.{{.global=global}},callee({i}),&.{{{flags}}},{i});")
    signatures = [
        ["f64"] * 97, ["f32"] * 32, ["f64"] * 32,
        ["f32", "u8", "f64", "u16"] * 8,
        ["u32"] * 10 + ["f64"] * 8,
        ["f32"] * 10 + ["u64"] * 8,
    ]
    for n in range(1, 33):
        signatures.append(random.choices(["u8", "u16", "u32", "u64", "f32", "f64"],
                                         weights=[1, 1, 1, 1, 3, 3], k=n))
    for n in range(13):
        signatures.append(["u64"] * n + ["u128", "u64", "u128", "u64"])
    for types in signatures:
        i = len(names)
        result = "u128" if "u128" in types else "f32" if i % 2 == 0 else "f64"
        names.append(f"probe{i}")
        args = ", ".join(f"{t} x{j}" for j, t in enumerate(types))
        signature = f"{attr}{result} probe{i}({args})"
        declarations.append(signature + ";")
        c.append(signature + (" { u128 v=1;" if result=="u128" else " { U v=1;"))
        for j, kind in enumerate(types):
            bits = f"__builtin_bit_cast(u{kind[1:]}, x{j})" if kind.startswith("f") else f"x{j}"
            c.append(f"v=v*31+{bits};")
        bits = "(u32)(v ^ (v >> 32))" if result == "f32" else "v"
        c.append("return v; }" if result=="u128" else f"return __builtin_bit_cast({result}, {bits}); }}")
        flags = ",".join("." + t for t in types)
        zig.append(f"try mixed(.{abi},.{{.global=global}},callee({i}),&.{{{flags}}},.{result},{i},false);")
    for k, (left, right) in enumerate(pairs):
        for n in range(14):
            i = len(names)
            names.append(f"probe{i}")
            prefix, last = ("f32", "u32") if left == "f32" else ("U", "U")
            args = ", ".join([f"{prefix} x{j}" for j in range(n)] + [f"Pair{k} p", f"{last} y"])
            signature = f"{attr}Pair{k} probe{i}({args})"
            declarations.append(signature + ";")
            c.append(signature + " { U v=1;")
            if left == "f32":
                c.extend(f"v=v*31+__builtin_bit_cast(u32,x{j});" for j in range(n))
                c.append("u32 a=__builtin_bit_cast(u32,p.a)+v, b=__builtin_bit_cast(u32,p.b)*3+y;")
                c.append(f"return (Pair{k}){{__builtin_bit_cast(f32,a),__builtin_bit_cast(f32,b)}}; }}")
                zig.append(f'try @import("rust/code/records_check.zig").check(.{abi},.{{.global=global}},callee({i}),{n},.{{.f32,.f32}});')
                continue
            c.extend(f"v=v*31+x{j};" for j in range(n))
            if left in ("u8", "u16", "u32"):
                c.append(f"return (Pair{k}){{p.a+v,p.b*3ULL+y}}; }}")
            else:
                c.append("U a=__builtin_bit_cast(U,p.a)+v, b=__builtin_bit_cast(U,p.b)*3+y;")
                c.append(f"return (Pair{k}){{__builtin_bit_cast({left},a),__builtin_bit_cast({right},b)}}; }}")
            zig.append(f'try @import("rust/code/records_check.zig").check(.{abi},.{{.global=global}},callee({i}),{n},.{{.{left},.{right}}});')
    for width in (3, 4, 7):
        for n in range(12):
            i = len(names)
            names.append(f"probe{i}")
            args = ", ".join([f"U x{j}" for j in range(n)] + [f"Record{width} p", "U y"])
            signature = f"{attr}Record{width} probe{i}({args})"
            declarations.append(signature + ";")
            c.append(signature + " { U v=1;")
            c.extend(f"v=v*31+x{j};" for j in range(n))
            c.append("volatile U *data=p.a;")
            c.extend(f"data[{j}]=data[{j}]*{j+1}+v+y;" for j in range(width))
            c.append("return p; }")
            zig.append(f'try @import("rust/code/large_oracle.zig").check(.{abi},.{{.global=global}},callee({i}),{n},{width});')
    for n in (0, 1, 2, 3, 5, 8, 13, 17, 31):
        types = ["u64"] + random.choices(["u64", "f64"], k=n)
        i = len(names)
        names.append(f"probe{i}")
        noopt = "__attribute__((optnone)) " if abi == "aapcs64" else ""
        signature = f"{noopt}{attr}double probe{i}(U x, ...)"
        declarations.append(signature + ";")
        va = "__builtin_ms_va" if abi == "win64" else "__builtin_va"
        c.append(signature + f" {{ {va}_list ap; {va}_start(ap,x); U v=31+x;")
        for j,t in enumerate(types[1:]):
            c.append(f"{t} a{j}=__builtin_va_arg(ap,{t}); v=v*31+__builtin_bit_cast(U,a{j});")
        c.append(f"{va}_end(ap); return __builtin_bit_cast(double,v); }}")
        flags = ",".join("." + t for t in types)
        zig.append(f"try mixed(.{abi},.{{.global=global}},callee({i}),&.{{{flags}}},.f64,{i},true);")
    c.append(f"typedef {attr}U (*Variadic)(U,...);")
    c.append("U invoke(U p,U seed,const i32 *i,const double *d){"
             "return ((Variadic)p)(seed,i[0],d[0],i[1],d[1],i[2],d[2],i[3],d[3],"
             "i[4],d[4],i[5],d[5],d[6],d[7],d[8],i[6],d[9]);}")
    zig.append(f'try @import("rust/code/intrinsics_test.zig").check(.{abi},&invoke);')
    extra = []
    if abi == "aapcs64":
        extra = aapcs(work, c, names + ["invoke"])
        c = declarations
    c.append("U callee(U i) { static const U table[] = {" +
             ",".join("(U)&" + name for name in names) + "}; return table[i]; }")
    zig.append("}")
    (work / "oracle.c").write_text("\n".join(c))
    (work / "oracle.zig").write_text("\n".join(zig))
    run(["zig", "cc", *target, "-O2", "-c", "oracle.c", "-o", "oracle.o"], cwd=work, check=True)
    run(["zig", "test", "-j2", *target, "--test-no-exec", "-femit-bin=oracle-test",
         "oracle.zig", "oracle.o", *extra, "-lc", "--test-filter",
         "rust.code generated C signatures"], cwd=work, check=True)
    run([str(work / "oracle-test")], cwd=work, check=True)
    print(f"{abi} {len(names)} callees and one variadic caller x 2048 passed", flush=True)


def x86_tests(work):
    (work / "x86.zig").write_text('test { _ = @import("rust/code/native_test.zig"); }')
    run(["zig", "test", "-j2", "-target", "x86_64-macos", "--test-no-exec",
         "-femit-bin=x86-test", "x86.zig", "-lc", "--test-filter", "rust.code"],
        cwd=work, check=True)
    run([str(work / "x86-test")], cwd=work, check=True)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        root = Path(directory)
        for path in Path(__file__).resolve().parents[2].iterdir():
            (root / path.name).symlink_to(path)
        for convention in sys.argv[1:] or ["apple_arm64", "aapcs64", "sysv", "win64"]:
            if convention == "x86_tests":
                x86_tests(root)
            else:
                oracle(root, convention)
