//! Calls between our code and clang's: a C file of functions with many signatures, and a Zig test that has our compiler
//! call each of them and compares what comes back.
const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;
const Writer = std.Io.Writer;
const mem = std.mem;

const zig_name = "zig";
const target_flag = "-target";
const leaf_file = "leaf.s";

pub const usage =
    \\dev c-oracle [CONVENTION..]   our calls into C code that clang made, on Apple silicon; or x86_tests
    \\  apple_arm64, aapcs64, sysv and win64, or only those that are named. The x86_64 ones run under Rosetta. aapcs64 is
    \\  the Linux compiler's code with Darwin's directives. `x86_tests` runs the tests of rust.code as an x86_64 program.
    \\
;

const Convention = enum { apple_arm64, aapcs64, sysv, win64 };

const Kind = enum {
    i8,
    i16,
    i32,
    i64,
    u8,
    u16,
    u32,
    u64,
    u128,
    f32,
    f64,

    fn float(k: Kind) bool {
        return k == .f32 or k == .f64;
    }
};
const integers = [_]Kind{ .i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64 };
const pairs = [_][2]Kind{
    .{ .u64, .u64 }, .{ .f64, .f64 }, .{ .u64, .f64 }, .{ .f64, .u64 }, .{ .u8, .u8 }, .{ .u16, .u16 },
    .{ .u32, .u32 }, .{ .u8, .u32 },  .{ .u32, .u16 }, .{ .f32, .f32 },
};
const widths = [_]u8{ 3, 4, 7 };

pub fn run(d: *Dev, args: []const S) !r.Exit {
    const dir = try d.scratch();
    defer d.discard(dir);
    // The root of a test is above all that it imports.
    const src = try d.path(&.{ d.compiler, "src" });
    var folder = try std.Io.Dir.cwd().openDir(d.io, src, .{ .iterate = true });
    defer folder.close(d.io);
    var it = folder.iterate();
    while (try it.next(d.io)) |entry| {
        try std.Io.Dir.cwd().symLink(d.io, try d.path(&.{ src, entry.name }), try d.path(&.{ dir, entry.name }), .{});
    }

    if (args.len == 0) for (std.enums.values(Convention)) |c| try oracle(d, dir, c);
    for (args) |arg| {
        if (r.eql(arg, "x86_tests")) {
            try x86Tests(d, dir);
        } else {
            try oracle(d, dir, std.meta.stringToEnum(Convention, arg) orelse return error.Usage);
        }
    }
    return .ok;
}

fn x86Tests(d: *Dev, dir: S) !void {
    try d.write(try d.path(&.{ dir, "x86.zig" }), "test { _ = @import(\"rust/code/native_test.zig\"); }");
    try d.run(.{
        .cwd = dir,
        .argv = &.{
            zig_name,       "test",           "-j2",                 target_flag,
            "x86_64-macos", "--test-no-exec", "-femit-bin=x86-test", "x86.zig",
            "-lc",          "--test-filter",  "rust.code",
        },
    });
    try d.run(.{ .cwd = dir, .argv = &.{try d.path(&.{ dir, "x86-test" })} });
}

const Files = struct {
    a: mem.Allocator,
    convention: Convention,
    /// The C functions.
    c: *Writer,
    /// Their declarations only.
    h: *Writer,
    /// The body of the test.
    zig: *Writer,
    count: usize = 0,

    /// Begins `probeN`, up to its first statement, and declares it.
    fn begin(f: *Files, result: S, parameters: S) !usize {
        const signature = try std.fmt.allocPrint(f.a, "{s}{s}{s} probe{d}({s})", .{
            if (f.convention == .aapcs64 and r.has(parameters, "...")) "__attribute__((optnone)) " else "",
            if (f.convention == .win64) "__attribute__((ms_abi)) " else "",
            result,
            f.count,
            if (parameters.len == 0) "void" else parameters,
        });
        try f.h.print("{s};\n", .{signature});
        try f.c.print("{s} {{ {s} v=1;\n", .{ signature, if (r.eql(result, "u128")) "u128" else "U" });
        f.count += 1;
        return f.count - 1;
    }

    fn list(f: *Files, kinds: []const Kind) !S {
        var out: Writer.Allocating = .init(f.a);
        for (kinds, 0..) |k, i| try out.writer.print("{s}{t} x{d}", .{ if (i == 0) "" else ", ", k, i });
        return out.written();
    }

    /// The same as values of Zig.
    fn flags(f: *Files, kinds: []const Kind) !S {
        var out: Writer.Allocating = .init(f.a);
        for (kinds, 0..) |k, i| try out.writer.print("{s}.{t}", .{ if (i == 0) "" else ",", k });
        return out.written();
    }

    /// Integers only, up to more than any register file holds.
    fn whole(f: *Files, kinds: []const Kind) !void {
        const i = try f.begin("U", try f.list(kinds));
        for (0..kinds.len) |j| try f.c.print("v=v*31+(U)x{d};\n", .{j});
        try f.c.writeAll("return v; }\n");
        try f.zig.print(
            "try @import(\"rust/code/native_test.zig\").checkC(.{t},.{{.global=global}},callee({d}),&.{{{s}}},{d});\n",
            .{ f.convention, i, try f.flags(kinds), i },
        );
    }

    fn mixed(f: *Files, kinds: []const Kind) !void {
        const result: Kind = if (mem.findScalar(Kind, kinds, .u128) != null)
            .u128
        else if (f.count % 2 == 0)
            .f32
        else
            .f64;
        const i = try f.begin(@tagName(result), try f.list(kinds));
        for (kinds, 0..) |k, j| {
            if (k.float()) {
                try f.c.print("v=v*31+__builtin_bit_cast(u{s}, x{d});\n", .{ @tagName(k)[1..], j });
            } else {
                try f.c.print("v=v*31+x{d};\n", .{j});
            }
        }
        try f.c.writeAll(switch (result) {
            .u128 => "return v; }\n",
            .f32 => "return __builtin_bit_cast(f32, (u32)(v ^ (v >> 32))); }\n",
            else => "return __builtin_bit_cast(f64, v); }\n",
        });
        try f.zig.print(
            "try @import(\"rust/code/float_oracle.zig\").check(.{t},.{{.global=global}},callee({d}),&.{{{s}}},.{t},{d},false);\n",
            .{ f.convention, i, try f.flags(kinds), result, i },
        );
    }

    /// `n` words before the record `what`, and one after.
    fn around(f: *Files, n: usize, word: S, what: S, last: S) !S {
        var out: Writer.Allocating = .init(f.a);
        for (0..n) |j| try out.writer.print("{s} x{d}, ", .{ word, j });
        try out.writer.print("{s} p, {s} y", .{ what, last });
        return out.written();
    }

    fn pair(f: *Files, k: usize, n: usize) !void {
        const left, const right = pairs[k];
        const name = try std.fmt.allocPrint(f.a, "Pair{d}", .{k});
        const single = left == .f32;
        const i = try f.begin(name, try f.around(n, if (single) "f32" else "U", name, if (single) "u32" else "U"));
        for (0..n) |j| {
            if (single) {
                try f.c.print("v=v*31+__builtin_bit_cast(u32,x{d});\n", .{j});
            } else {
                try f.c.print("v=v*31+x{d};\n", .{j});
            }
        }
        if (single or left == .u64 or left == .f64) {
            const bits = if (single) "u32" else "U";
            try f.c.print("{s} a=__builtin_bit_cast({s},p.a)+v, b=__builtin_bit_cast({s},p.b)*3+y;\n", .{
                bits,
                bits,
                bits,
            });
            try f.c.print("return ({s}){{__builtin_bit_cast({t},a),__builtin_bit_cast({t},b)}}; }}\n", .{
                name,
                left,
                right,
            });
        } else try f.c.print("return ({s}){{p.a+v,p.b*3ULL+y}}; }}\n", .{name});
        try f.zig.print(
            "try @import(\"rust/code/records_check.zig\").check(.{t},.{{.global=global}},callee({d}),{d},.{{.{t},.{t}}});\n",
            .{ f.convention, i, n, left, right },
        );
    }

    fn record(f: *Files, width: u8, n: usize) !void {
        const name = try std.fmt.allocPrint(f.a, "Record{d}", .{width});
        const i = try f.begin(name, try f.around(n, "U", name, "U"));
        for (0..n) |j| try f.c.print("v=v*31+x{d};\n", .{j});
        try f.c.writeAll("volatile U *data=p.a;\n");
        for (0..width) |j| try f.c.print("data[{d}]=data[{d}]*{d}+v+y;\n", .{ j, j, j + 1 });
        try f.c.writeAll("return p; }\n");
        try f.zig.print(
            "try @import(\"rust/code/large_oracle.zig\").check(.{t},.{{.global=global}},callee({d}),{d},{d});\n",
            .{ f.convention, i, n, width },
        );
    }

    /// `kinds` begins with the one named parameter.
    fn variadic(f: *Files, kinds: []const Kind) !void {
        const va = if (f.convention == .win64) "__builtin_ms_va" else "__builtin_va";
        const i = try f.begin("double", "U x, ...");
        try f.c.print("{s}_list ap; {s}_start(ap,x); v=31+x;\n", .{ va, va });
        for (kinds[1..], 0..) |k, j| {
            try f.c.print("{t} a{d}=__builtin_va_arg(ap,{t}); v=v*31+__builtin_bit_cast(U,a{d});\n", .{ k, j, k, j });
        }
        try f.c.print("{s}_end(ap); return __builtin_bit_cast(double,v); }}\n", .{va});
        try f.zig.print(
            "try @import(\"rust/code/float_oracle.zig\").check(.{t},.{{.global=global}},callee({d}),&.{{{s}}},.f64,{d},true);\n",
            .{ f.convention, i, try f.flags(kinds), i },
        );
    }
};

fn oracle(d: *Dev, dir: S, convention: Convention) !void {
    const target: S = switch (convention) {
        .sysv, .win64 => "x86_64-macos",
        .apple_arm64, .aapcs64 => "aarch64-macos",
    };
    var c: Writer.Allocating = .init(d.a);
    var h: Writer.Allocating = .init(d.a);
    var zig: Writer.Allocating = .init(d.a);
    for ([_]*Writer{ &c.writer, &h.writer }) |w| {
        try w.writeAll(
            "typedef unsigned __int128 u128; typedef unsigned long long U; typedef float f32; typedef double f64;\n",
        );
        for (integers) |k| {
            try w.print("typedef {s} {s} {t};\n", .{ if (@tagName(k)[0] == 'i') "signed" else "unsigned", switch (k) {
                .i8, .u8 => "char",
                .i16, .u16 => "short",
                .i32, .u32 => "int",
                else => "long long",
            }, k });
        }
        for (pairs, 0..) |p, k| try w.print("typedef struct {{ {t} a; {t} b; }} Pair{d};\n", .{ p[0], p[1], k });
        for (widths) |n| try w.print("typedef struct {{ U a[{d}]; }} Record{d};\n", .{ n, n });
    }
    try zig.writer.writeAll(
        \\const std = @import("std");
        \\const ty = @import("rust/types/ty.zig");
        \\extern fn invoke(ptr: usize, seed: u64, i: [*]const i32, d: [*]const f64) callconv(.c) u64;
        \\extern fn callee(i: usize) callconv(.c) usize;
        \\test "rust.code generated C signatures" {
        \\const global = try std.testing.allocator.create(ty.Global);
        \\defer std.testing.allocator.destroy(global);
        \\try global.init(std.testing.allocator); defer global.deinit();
        \\
    );
    var files: Files = .{ .a = d.a, .convention = convention, .c = &c.writer, .h = &h.writer, .zig = &zig.writer };
    try signatures(&files);

    if (convention == .win64) {
        try c.writer.writeAll("typedef __attribute__((ms_abi)) U (*Variadic)(U,...);\n");
    } else {
        try c.writer.writeAll("typedef U (*Variadic)(U,...);\n");
    }
    try c.writer.writeAll(
        "U invoke(U p,U seed,const i32 *i,const double *d){return ((Variadic)p)(seed,i[0],d[0],i[1],d[1],i[2],d[2],i[3],d[3],i[4],d[4],i[5],d[5],d[6],d[7],d[8],i[6],d[9]);}\n",
    );
    try zig.writer.print("try @import(\"rust/code/intrinsics_test.zig\").check(.{t},&invoke);\n}}\n", .{convention});

    var sources: std.ArrayList(S) = .empty;
    try sources.appendSlice(
        d.a,
        &.{
            zig_name,   "test",           "-j2",                    target_flag,
            target,     "--test-no-exec", "-femit-bin=oracle-test", "oracle.zig",
            "oracle.o",
        },
    );
    // The functions are assembly then, and the C file only knows their names.
    const body = if (convention == .aapcs64) &h else &c;
    if (convention == .aapcs64) {
        try aapcs(d, dir, c.written(), files.count);
        try sources.append(d.a, leaf_file);
    }
    try body.writer.writeAll("U callee(U i) { static const U table[] = {");
    for (0..files.count) |i| try body.writer.print("(U)&probe{d},", .{i});
    try body.writer.writeAll("}; return table[i]; }\n");
    try d.write(try d.path(&.{ dir, "oracle.c" }), body.written());
    try d.write(try d.path(&.{ dir, "oracle.zig" }), zig.written());
    try d.run(.{
        .cwd = dir,
        .argv = &.{ zig_name, "cc", target_flag, target, "-O2", "-c", "oracle.c", "-o", "oracle.o" },
    });
    try sources.appendSlice(d.a, &.{ "-lc", "--test-filter", "rust.code generated C signatures" });
    try d.run(.{ .cwd = dir, .argv = sources.items });
    try d.run(.{ .cwd = dir, .argv = &.{try d.path(&.{ dir, "oracle-test" })} });
    try d.say("{t}: {d} callees and one variadic caller x 2048 passed\n", .{ convention, files.count });
}

fn signatures(f: *Files) !void {
    var prng: std.Random.DefaultPrng = .init(0x1221);
    const random = prng.random();
    for (0..69) |i| {
        try f.whole(try some(f.a, random, &integers, if (i < 66) i % 33 else ([_]usize{ 33, 64, 129 })[i - 66]));
    }
    for ([_]struct { []const Kind, usize }{
        .{ &.{.f64}, 97 },
        .{ &.{.f32}, 32 },
        .{ &.{.f64}, 32 },
        .{ &.{ .f32, .u8, .f64, .u16 }, 8 },
    }) |row| try f.mixed(try times(f.a, row[0], row[1]));
    try f.mixed(try mem.concat(f.a, Kind, &.{ try times(f.a, &.{.u32}, 10), try times(f.a, &.{.f64}, 8) }));
    try f.mixed(try mem.concat(f.a, Kind, &.{ try times(f.a, &.{.f32}, 10), try times(f.a, &.{.u64}, 8) }));
    // Three times as many of each float.
    for (1..33) |n| {
        try f.mixed(try some(f.a, random, &.{ .u8, .u16, .u32, .u64, .f32, .f32, .f32, .f64, .f64, .f64 }, n));
    }
    for (0..13) |n| {
        try f.mixed(try mem.concat(f.a, Kind, &.{ try times(f.a, &.{.u64}, n), &.{ .u128, .u64, .u128, .u64 } }));
    }
    for (0..pairs.len) |k| for (0..14) |n| try f.pair(k, n);
    for (widths) |width| for (0..12) |n| try f.record(width, n);
    for ([_]usize{ 0, 1, 2, 3, 5, 8, 13, 17, 31 }) |n| {
        try f.variadic(try mem.concat(f.a, Kind, &.{ &.{.u64}, try some(f.a, random, &.{ .u64, .f64 }, n) }));
    }
}

fn some(a: mem.Allocator, random: std.Random, from: []const Kind, n: usize) ![]const Kind {
    const kinds = try a.alloc(Kind, n);
    for (kinds) |*k| k.* = from[random.uintLessThan(usize, from.len)];
    return kinds;
}

fn times(a: mem.Allocator, of: []const Kind, n: usize) ![]const Kind {
    const kinds = try a.alloc(Kind, of.len * n);
    for (kinds, 0..) |*k, i| k.* = of[i % of.len];
    return kinds;
}

/// Keeps the instructions of the Linux compiler and gives them the labels of Mach-O.
fn aapcs(d: *Dev, dir: S, source: S, count: usize) !void {
    try d.write(try d.path(&.{ dir, "leaf.c" }), source);
    // Darwin keeps x18 for itself.
    try d.run(.{
        .cwd = dir,
        .argv = &.{
            zig_name,         "cc",                 target_flag,            "aarch64-linux-gnu",
            "-O2",            "-S",                 "-g0",                  "-ffixed-x18",
            "-fno-vectorize", "-fno-slp-vectorize", "-fno-stack-protector", "leaf.c",
            "-o",             leaf_file,
        },
    });
    const assembly = try d.read(try d.path(&.{ dir, leaf_file }));
    var out: Writer.Allocating = .init(d.a);
    try out.writer.writeAll(".text\n.p2align 2\n");
    for (0..count + 1) |i| {
        const name = if (i == count) "invoke" else try d.fmt("probe{d}", .{i});
        _, const rest = mem.cut(u8, assembly, try d.fmt("\n{s}:", .{name})) orelse return error.MissingFunction;
        const body, _ = mem.cut(u8, rest, ".Lfunc_end") orelse return error.MissingFunction;
        try out.writer.print(".globl _{s}\n_{s}:\n", .{ name, name });
        try leaf(d, &out.writer, body, i == count);
    }
    try d.write(try d.path(&.{ dir, leaf_file }), out.written());
}

/// The instructions and the local labels of one function, which calls nothing, or one pointer if `calls`.
fn leaf(d: *Dev, w: *Writer, body: S, calls: bool) !void {
    var found: usize = 0;
    var last: S = "";
    var it = r.lines(body);
    while (it.next()) |line| {
        const word = mem.trimStart(u8, line, " \t");
        if (word.len == 0) continue;
        const instruction = word.len != line.len and std.ascii.isLower(word[0]);
        if (!instruction and !(r.starts(line, ".LBB") and r.has(line, ":"))) continue;
        const text = try mem.replaceOwned(u8, d.a, line, ".LBB", "LBB");
        var parts = mem.tokenizeAny(u8, text, " \t,[]!");
        while (parts.next()) |part| {
            found += @intFromBool(r.eql(part, "blr"));
            for ([_]S{ "bl", "svc", "x18", "w18" }) |no| if (r.eql(part, no)) return notLeaf(d, body);
            if (r.starts(part, ".L")) return notLeaf(d, body);
        }
        if (instruction) last = mem.trim(u8, line, " \t");
        try w.print("{s}\n", .{text});
    }
    if (found != @intFromBool(calls) or !r.eql(last, "ret")) return notLeaf(d, body);
}

fn notLeaf(d: *Dev, body: S) error{ NotALeaf, WriteFailed } {
    d.note("{s}\n", .{body}) catch return error.WriteFailed;
    return error.NotALeaf;
}
