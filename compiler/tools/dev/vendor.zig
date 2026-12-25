//! What the `llvm.x86.*` functions take, that the library declares, and what LLVM makes of a call of one with AVX-512.
const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Io = std.Io;
const fmt = std.fmt;
const mem = std.mem;
const testing = std.testing;

pub const usage =
    \\dev vendor cases              writes codegen/x86_64/vendor_cases.txt: each `llvm.x86.*` function of the pinned library
    \\  A line is a name, its arguments, `->` and its results: `4x8` eight elements of four bytes, `f4` `i4` scalars,
    \\  `p` a pointer.
    \\dev vendor texts [WORD]       writes codegen/x86_64/vendor_texts.txt: LLVM's code for each such function with AVX-512
    \\  Needs clang. With WORD it prints the lines of the names with it and writes nothing. Then: `dev asm-cases`.
    \\  A line is a name, its arguments, `->`, its result, `|` and the text, with `;` between instructions. `#` is a
    \\  constant that the text holds, `@` one that chooses the rounding, `!` one that can only be 4. In the text `$`
    \\  stands for what only rounds, `@` for what only keeps faults quiet. A text after `{feature}` has a form with VEX
    \\  too, for processors with that feature. Arguments and result are in the registers of the System V convention.
    \\  A name that LLVM makes no such code for is printed.
    \\
;

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len == 0 or args.len > 2) return error.Usage;
    const found = try declarations(d);
    if (r.eql(args[0], "cases") and args.len == 1) return cases(d, found);
    if (r.eql(args[0], "texts")) return writeTexts(d, found, if (args.len == 2) args[1] else null);
    return error.Usage;
}

const Declaration = struct { name: S, args: []const S, out: S };

/// By name. Where two files declare one, the last counts.
fn declarations(d: *Dev) ![]const Declaration {
    const a = d.a;
    const src = try d.path(&.{
        d.home,    ".blaze",  "library", try d.libraryDigest(),
        "library", "stdarch", "crates",  "core_arch",
        "src",
    });
    var paths: ArrayList(S) = .empty;
    for ([_]S{ "x86", "x86_64" }) |arch| {
        const top = try d.path(&.{ src, arch });
        var dir = try Io.Dir.cwd().openDir(d.io, top, .{ .iterate = true });
        defer dir.close(d.io);
        var walk = try dir.walk(a);
        while (try walk.next(d.io)) |entry| {
            if (mem.endsWith(u8, entry.path, ".rs")) try paths.append(a, try d.path(&.{ top, entry.path }));
        }
    }
    var found: std.array_hash_map.String(Declaration) = .empty;
    for (r.sorted(paths.items)) |path| {
        var text: ArrayList(u8) = .empty;
        var it = r.lines(try d.read(path));
        while (it.next()) |line| {
            try text.appendSlice(a, line[0 .. mem.find(u8, line, "//") orelse line.len]);
            try text.append(a, '\n');
        }
        var rest: S = text.items;
        const start = "link_name = \"llvm.x86.";
        while (mem.find(u8, rest, start)) |at| {
            rest = rest[at + start.len ..];
            const one = declaration(a, &rest) catch |err| {
                try d.note("vendor: {s}: {t} at llvm.x86.{s}\n", .{ path, err, rest[0..@min(rest.len, 60)] });
                return error.Refused;
            };
            try found.put(a, one.name, one);
        }
    }
    mem.sort(Declaration, found.values(), {}, struct {
        fn less(_: void, x: Declaration, y: Declaration) bool {
            return mem.lessThan(u8, x.name, y.name);
        }
    }.less);
    return found.values();
}

/// `rest` begins at the name.
fn declaration(a: A, rest: *S) !Declaration {
    const name, var text = mem.cutScalar(u8, rest.*, '"') orelse return error.OpenName;
    text = mem.cutPrefix(u8, text, ")") orelse text;
    text = mem.trimStart(u8, mem.cutPrefix(u8, text, "]") orelse return error.NotAnAttribute, " \n");
    while (r.starts(text, "#[")) _, text = mem.cutScalar(u8, text, ']') orelse return error.OpenAttribute;
    const signature, const after = mem.cutScalar(u8, text, ';') orelse return error.OpenDeclaration;
    var words = mem.trim(u8, signature, " \n");
    for ([_]S{ "pub ", "unsafe ", "safe " }) |word| words = mem.cutPrefix(u8, words, word) orelse words;
    words = mem.cutPrefix(u8, words, "fn ") orelse return error.NotAFunction;
    _, words = mem.cutScalar(u8, words, '(') orelse return error.NotAFunction;
    const args, const out = mem.cut(u8, words, "->") orelse .{ words, "" };
    const inner = mem.cutSuffix(u8, mem.trimEnd(u8, args, " \n"), ")") orelse return error.OpenArguments;
    const types = try split(a, inner);
    for (types) |*t| {
        if (mem.cutScalar(u8, t.*, ':')) |pair| {
            t.* = pair[1];
        }
    }
    for (types) |*t| t.* = mem.trim(u8, t.*, " \n");
    rest.* = after;
    return .{ .name = name, .args = types, .out = mem.trim(u8, out, " \n") };
}

/// At the commas outside parentheses, without the empty parts.
fn split(a: A, text: S) ![]S {
    var parts: ArrayList(S) = .empty;
    var from: usize = 0;
    var depth: usize = 0;
    for (0..text.len + 1) |i| {
        const end = i == text.len;
        if (!end and text[i] == '(') depth += 1;
        if (!end and text[i] == ')') depth = try std.math.sub(usize, depth, 1);
        if (!end and (text[i] != ',' or depth != 0)) continue;
        const part = mem.trim(u8, text[from..i], " \n");
        if (part.len != 0) try parts.append(a, part);
        from = i + 1;
    }
    return parts.items;
}

fn cases(d: *Dev, found: []const Declaration) !r.Exit {
    var out: Io.Writer.Allocating = .init(d.a);
    const w = &out.writer;
    for (found) |f| {
        try w.writeAll(f.name);
        for (f.args) |t| try w.print(" {s}", .{try shape(d.a, t)});
        try w.writeAll(" ->");
        const tuple = f.out.len != 0 and f.out[0] == '(';
        for (try split(d.a, if (tuple) f.out[1 .. f.out.len - 1] else f.out)) |t| {
            try w.print(" {s}", .{try shape(d.a, t)});
        }
        try w.writeByte('\n');
    }
    try d.write(try file(d, "vendor_cases.txt"), out.written());
    try d.say("{d}\n", .{found.len});
    return .ok;
}

fn file(d: *Dev, name: S) !S {
    return d.path(&.{ d.compiler, "src", "codegen", "x86_64", name });
}

const Kind = enum { int, uint, float, bfloat };
/// `<count x bits>`, or a scalar where `count` is null.
const Numbers = struct {
    kind: Kind,
    bits: u16,
    count: ?u16 = null,

    fn shape(n: Numbers, a: A) !S {
        if (n.count) |count| return fmt.allocPrint(a, "{d}x{d}", .{ n.bits / 8, count });
        return fmt.allocPrint(a, "{s}{d}", .{ if (n.kind == .int or n.kind == .uint) "i" else "f", n.bits / 8 });
    }
};

/// `i32`, `f16x32`, `__m256bh`. Null for another type. A mask is `.mask`.
fn numbers(t: S) ?union(enum) { value: Numbers, mask: u16 } {
    if (mem.cutPrefix(u8, t, "__mmask")) |bits| return .{ .mask = fmt.parseInt(u16, bits, 10) catch return null };
    if (mem.cutPrefix(u8, t, "__m")) |rest| {
        const digits = mem.findNone(u8, rest, "0123456789") orelse rest.len;
        const whole = fmt.parseInt(u16, rest[0..digits], 10) catch return null;
        const kinds = std.StaticStringMap(Numbers).initComptime(.{
            .{ "i", Numbers{ .kind = .int, .bits = 64 } },     .{ "", Numbers{ .kind = .float, .bits = 32 } },
            .{ "d", Numbers{ .kind = .float, .bits = 64 } },   .{ "h", Numbers{ .kind = .float, .bits = 16 } },
            .{ "bh", Numbers{ .kind = .bfloat, .bits = 16 } },
        });
        var got = kinds.get(rest[digits..]) orelse return null;
        got.count = whole / got.bits;
        return .{ .value = got };
    }
    const kind: Kind, const rest = if (mem.cutPrefix(u8, t, "bf")) |x|
        .{ .bfloat, x }
    else if (t.len < 2)
        return null
    else
        .{ switch (t[0]) {
            'i' => .int,
            'u' => .uint,
            'f' => .float,
            else => return null,
        }, t[1..] };
    const bits, const count = mem.cutScalar(u8, rest, 'x') orelse .{ rest, null };
    return .{ .value = .{
        .kind = kind,
        .bits = fmt.parseInt(u16, bits, 10) catch return null,
        .count = if (count) |n| fmt.parseInt(u16, n, 10) catch return null else null,
    } };
}

fn shape(a: A, t: S) !S {
    if (t[0] == '*') return "p";
    if (numbers(t)) |n| return switch (n) {
        .value => |v| v.shape(a),
        .mask => |bits| fmt.allocPrint(a, "i{d}", .{bits / 8}),
    };
    var name: ArrayList(u8) = .empty;
    try name.append(a, '?');
    for (t) |c| if (std.ascii.isAlphanumeric(c) or c == '_') try name.append(a, c);
    return name.items;
}

/// LLVM's types to try, and the shape.
const Operand = struct { types: []const S, shape: S };

fn operand(a: A, t: S) !?Operand {
    if (t[0] == '*') return .{ .types = &.{"ptr"}, .shape = "p" };
    var types: ArrayList(S) = .empty;
    const n = switch (numbers(t) orelse return null) {
        .mask => |bits| {
            try types.appendSlice(
                a,
                &.{
                    try fmt.allocPrint(a, "i{d}", .{bits}),
                    try fmt.allocPrint(a, "<{d} x i1>", .{bits}),
                    "<4 x i1>",
                    "<2 x i1>",
                },
            );
            return .{ .types = types.items, .shape = try fmt.allocPrint(a, "i{d}", .{bits / 8}) };
        },
        .value => |v| v,
    };
    const named = r.starts(t, "__m");
    if (n.kind == .bfloat and !named) return null;
    const element = switch (n.kind) {
        .int, .uint => try fmt.allocPrint(a, "i{d}", .{n.bits}),
        .bfloat => "bfloat",
        .float => switch (n.bits) {
            16 => "half",
            32 => "float",
            64 => "double",
            else => return null,
        },
    };
    if (n.count) |count| {
        try types.append(a, try fmt.allocPrint(a, "<{d} x {s}>", .{ count, element }));
        if (n.kind == .bfloat) try types.append(a, try fmt.allocPrint(a, "<{d} x i32>", .{count * n.bits / 32}));
        // LLVM's releases differ in the size of the elements that some take.
        if (!named and n.kind != .float) {
            for ([_]u16{ 8, 16, 32 }) |bits| {
                if (bits != n.bits) {
                    try types.append(a, try fmt.allocPrint(a, "<{d} x i{d}>", .{ count * n.bits / bits, bits }));
                }
            }
        }
    } else {
        try types.append(a, element);
        // LLVM can have a mask as a number or as a vector of bits.
        if (n.kind == .uint) {
            for ([_]u16{ n.bits, 4, 2 }) |count| {
                if (count <= n.bits) try types.append(a, try fmt.allocPrint(a, "<{d} x i1>", .{count}));
            }
        }
    }
    return .{ .types = types.items, .shape = try n.shape(a) };
}

// The fewest features that do: a processor can lack the others.
const every =
    "avx512f,avx512cd,avx512vl,avx512dq,avx512bw,avx512vbmi,avx512vbmi2,avx512vnni,avx512ifma,avx512bitalg,avx512bf16,gfni,vaes,vpclmulqdq,sha512,sm3,sm4";
const features = [_]S{
    "avx512f",                   "avx512f,avx512vl",          "avx512f,avx512dq", "avx512f,avx512bw",
    "avx512f,avx512vl,avx512dq", "avx512f,avx512vl,avx512bw", every,              "avx512fp16,avx512vl",
    every ++ ",avx512fp16",
};
const widest = features[features.len - 1];

const Function = struct {
    name: S,
    args: []const Operand,
    out: Operand,
    row: union(enum) { text: S, none: S } = .{ .none = "" },
};

fn writeTexts(d: *Dev, found: []const Declaration, word: ?S) !r.Exit {
    var functions: ArrayList(Function) = .empty;
    next: for (found) |f| {
        const evex = for ([_]S{ "avx512.", "avx512bf16.", "avx512fp16." }) |start| {
            if (r.starts(f.name, start)) break true;
        } else mem.endsWith(u8, f.name, ".512");
        if (!evex or word != null and !r.has(f.name, word.?)) continue;
        const args = try d.a.alloc(Operand, f.args.len);
        for (args, f.args) |*to, t| to.* = try operand(d.a, t) orelse {
            try d.note("no text: {s} types\n", .{f.name});
            continue :next;
        };
        const out: Operand = if (f.out.len == 0)
            .{ .types = &.{"void"}, .shape = "" }
        else
            try operand(d.a, f.out) orelse {
                try d.note("no text: {s} types\n", .{f.name});
                continue;
            };
        try functions.append(d.a, .{ .name = f.name, .args = args, .out = out });
    }
    var team: Team = .{ .d = d, .functions = functions.items };
    var threads: [2]std.Thread = undefined;
    for (&threads) |*t| t.* = try std.Thread.spawn(.{}, Team.work, .{&team});
    for (threads) |t| t.join();
    if (team.failure) |err| return err;

    var rows: ArrayList(S) = .empty;
    for (functions.items) |f| switch (f.row) {
        .text => |text| try rows.append(d.a, text),
        .none => |why| try d.note("no text: {s} {s}\n", .{ f.name, why }),
    };
    const all = try mem.concat(d.a, u8, r.sorted(rows.items));
    if (word == null) try d.write(try file(d, "vendor_texts.txt"), all) else try d.say("{s}", .{all});
    try d.note("{d}\n", .{rows.items.len});
    return .ok;
}

const Team = struct {
    d: *Dev,
    functions: []Function,
    next: std.atomic.Value(usize) = .init(0),
    failure: ?anyerror = null,

    fn work(team: *Team) void {
        while (true) {
            const i = team.next.fetchAdd(1, .monotonic);
            if (i >= team.functions.len) return;
            textOf(team.d, &team.functions[i]) catch |err| {
                team.failure = err;
                team.next.store(team.functions.len, .monotonic);
                return;
            };
        }
    }
};

/// One way to declare the function to LLVM, and which of its arguments are constants.
const Call = struct {
    d: *Dev,
    path: S,
    f: *const Function,
    types: []const S,
    out: S,
    fixed: u64 = 0,
    last: ?usize = null,

    /// LLVM's code with `constant` for the last constant and 5 for the others. Null: it makes none, or not only code.
    fn text(c: *const Call, constant: u8, with: S) !?S {
        const got = try c.clang(constant, with, &.{});
        if (got == .refused) return null;
        const a = c.d.a;
        var all: ArrayList(S) = .empty;
        var it = r.lines(got.ok);
        while (it.next()) |line| {
            if (line.len == 0 or line[0] != '\t') continue;
            var words = mem.tokenizeAny(u8, line[0 .. mem.findScalar(u8, line, '#') orelse line.len], " \t");
            var clean: ArrayList(u8) = .empty;
            while (words.next()) |word| {
                if (clean.items.len != 0) try clean.append(a, ' ');
                try clean.appendSlice(a, word);
            }
            if (clean.items.len != 0 and clean.items[0] != '.') try all.append(a, clean.items);
        }
        if (all.items.len == 0 or !r.eql(all.pop().?, "ret")) return null;
        var code: ArrayList(u8) = .empty;
        for (all.items) |line| {
            // Whoever runs the text clears the upper halves.
            if (r.eql(line, "vzeroupper")) continue;
            if (code.items.len != 0) try code.append(a, ';');
            try code.appendSlice(a, try comparison(a, line));
        }
        return code.items;
    }

    fn clang(c: *const Call, constant: u8, with: S, flags: []const S) !r.Said {
        const a = c.d.a;
        var out: Io.Writer.Allocating = .init(a);
        const w = &out.writer;
        try w.writeAll("target triple = \"x86_64-unknown-linux-gnu\"\n");
        try c.module(w, constant);
        try w.writeAll("attributes #0 = { nounwind \"target-features\"=\"");
        try w.writeAll(try mem.concat(a, u8, &.{ "+", try mem.replaceOwned(u8, a, with, ",", ",+"), "\" }\n" }));
        try c.d.write(c.path, out.written());
        return c.d.ask(.{ .argv = try mem.concat(
            a,
            S,
            &.{
                &.{ "clang", "--target=x86_64-unknown-linux-gnu", "-mllvm", "-x86-asm-syntax=intel", "-O1", "-S" },
                flags,
                &.{ "-x", "ir", c.path, "-o", "-" },
            },
        ) });
    }

    /// A function with our arguments that calls LLVM's with its own.
    fn module(c: *const Call, w: *Io.Writer, constant: u8) !void {
        const a = c.d.a;
        var head: ArrayList(S) = .empty;
        var body: ArrayList(S) = .empty;
        var args: ArrayList(S) = .empty;
        for (c.types, c.f.args, 0..) |t, arg, i| {
            if (c.isFixed(i)) {
                try args.append(a, try fmt.allocPrint(a, "{s} {d}", .{ t, if (i == c.last.?) constant else 5 }));
            } else if (arg.shape[0] == 'i' and t[0] == '<') {
                const n = try elements(t);
                const whole = try fmt.parseInt(u16, arg.shape[1..], 10) * 8;
                try head.append(a, try fmt.allocPrint(a, "i{d} %a{d}", .{ whole, i }));
                if (n < whole) {
                    try body.append(a, try fmt.allocPrint(a, "%t{d} = trunc i{d} %a{d} to i{d}", .{ i, whole, i, n }));
                }
                try body.append(
                    a,
                    try fmt.allocPrint(a, "%b{d} = bitcast i{d} %{s}{d} to {s}", .{
                        i, n, if (n < whole) "t" else "a",
                        i, t,
                    }),
                );
                try args.append(a, try fmt.allocPrint(a, "{s} %b{d}", .{ t, i }));
            } else {
                const text_ = try fmt.allocPrint(a, "{s} %a{d}", .{ t, i });
                try head.append(a, text_);
                try args.append(a, text_);
            }
        }
        const call = try fmt.allocPrint(a, "call {s} @llvm.x86.{s}({s})", .{
            c.out,
            c.f.name,
            try mem.join(a, ", ", args.items),
        });
        var result = c.out;
        if (r.eql(c.out, "void")) {
            try body.appendSlice(a, &.{ call, "ret void" });
        } else {
            try body.append(a, try fmt.allocPrint(a, "%r = {s}", .{call}));
            if (c.f.out.shape[0] == 'i' and c.out[0] == '<') {
                const n = try elements(c.out);
                const whole = try fmt.parseInt(u16, c.f.out.shape[1..], 10) * 8;
                result = try fmt.allocPrint(a, "i{d}", .{whole});
                try body.append(a, try fmt.allocPrint(a, "%s = bitcast {s} %r to i{d}", .{ c.out, n }));
                if (n != whole) try body.append(a, try fmt.allocPrint(a, "%z = zext i{d} %s to {s}", .{ n, result }));
                try body.append(a, try fmt.allocPrint(a, "ret {s} %{s}", .{ result, if (n == whole) "s" else "z" }));
            } else try body.append(a, try fmt.allocPrint(a, "ret {s} %r", .{c.out}));
        }
        try w.print("declare {s} @llvm.x86.{s}({s})\ndefine {s} @f({s}) #0 {{\n{s}\n}}\n", .{
            c.out,  c.f.name,                          try mem.join(a, ", ", c.types),
            result, try mem.join(a, ", ", head.items), try mem.join(a, "\n", body.items),
        });
    }

    fn isFixed(c: *const Call, i: usize) bool {
        return c.fixed >> @intCast(i) & 1 != 0;
    }
};

fn elements(t: S) !u16 {
    return fmt.parseInt(u16, t[1 .. mem.findScalar(u8, t, ' ') orelse return error.NotAVector], 10);
}

/// LLVM names some comparisons by their constant.
fn comparison(a: A, line: S) !S {
    for ([_]struct { S, u8 }{ .{ "vcmpneq", 4 }, .{ "vcmpeq_uq", 8 }, .{ "vcmple", 2 }, .{ "vcmpnlt", 5 } }) |pair| {
        const rest = mem.cutPrefix(u8, line, pair[0]) orelse continue;
        if (rest.len < 3 or
            rest[2] != ' ' or
            mem.findScalar(u8, "ps", rest[0]) == null or
            mem.findScalar(u8, "sdh", rest[1]) == null)
        {
            continue;
        }
        return fmt.allocPrint(a, "vcmp{s}, {d}", .{ rest, pair[1] });
    }
    return line;
}

fn is512(shapes: []const S) bool {
    for (shapes) |s| for ([_]S{ "1x64", "2x32", "4x16", "8x8" }) |wide| if (r.eql(s, wide)) return true;
    return false;
}

fn textOf(d: *Dev, f: *Function) !void {
    const dir = try d.scratch();
    defer d.discard(dir);
    var shapes = try d.a.alloc(S, f.args.len);
    for (shapes, f.args) |*s, arg| s.* = arg.shape;
    const c = switch (try way(d, f, try d.path(&.{ dir, "a.ll" }))) {
        .call => |c| c,
        .none => |why| return none(f, why),
    };
    const fixed = @popCount(c.fixed);
    // With too few features LLVM takes vectors apart.
    var best: ?struct { count: usize, widened: bool, text: S, with: S } = null;
    for (features) |with| {
        const got = try c.text(4, with) orelse continue;
        if (got.len == 0 or r.has(got, "call")) continue;
        // And it widens them, which is right but slow.
        const count = mem.countScalar(u8, got, ';');
        const widened = r.has(got, "zmm") and !is512(shapes) and !is512(&.{f.out.shape});
        if (best) |b| {
            if (count > b.count or count == b.count and @intFromBool(widened) >= @intFromBool(b.widened)) continue;
        }
        best = .{ .count = count, .widened = widened, .text = got, .with = with };
    }
    const found = best orelse return none(f, "no code");
    if (found.count > 3) return none(f, "no code");
    if (fixed > 2) return none(f, "constants");
    var four = found.text;
    const last = c.last orelse {
        if (!is512(shapes)) {
            for ([_]S{ "avxvnni", "avxifma", "avxneconvert" }) |feature| {
                const got = try c.text(4, feature) orelse continue;
                const bare = try mem.replaceOwned(
                    u8,
                    d.a,
                    try mem.replaceOwned(u8, d.a, got, "{vex} ", ""),
                    "{vex}",
                    "",
                );
                if (r.eql(bare, four) and !r.eql(got, four)) {
                    return row(d, f, shapes, try d.fmt("{{{s}}}{s}", .{ feature, four }));
                }
            }
        }
        return row(d, f, shapes, four);
    };
    var eight = try c.text(8, found.with);
    // What does without a feature may not round.
    if (eight == null) {
        if (try c.text(8, widest)) |all| {
            eight = all;
            four = try c.text(4, widest) orelse return none(f, "no code");
        }
    }
    if (eight == null and r.has(f.name, ".round.") and fixed == 1) {
        shapes[last] = "!";
        return row(d, f, shapes, four);
    }
    for (shapes, 0..) |*s, i| {
        if (c.isFixed(i)) {
            s.* = "#";
        }
    }
    if (eight) |text| {
        if (mem.count(u8, text, "sae}") == 1 and !r.has(four, "sae}") and r.eql(mnemonic(text), mnemonic(four))) {
            shapes[last] = "@";
            const round = try mem.replaceOwned(
                u8,
                d.a,
                try mem.replaceOwned(u8, d.a, text, ", {rn-sae}", "$"),
                ", {sae}",
                "@",
            );
            if (fixed == 1) return row(d, f, shapes, round);
            return row(
                d,
                f,
                shapes,
                try hold(d.a, round, 5) orelse return none(f, try d.fmt("constant {s}", .{round})),
            );
        }
    }
    if (fixed != 1) return none(f, "two constants");
    // Some constants have bits that LLVM drops, and with some it swaps the operands.
    for ([_][2]u8{ .{ 4, 8 }, .{ 17, 16 }, .{ 1, 2 }, .{ 5, 9 } }) |pair| {
        const x = try c.text(pair[0], found.with) orelse continue;
        const y = try c.text(pair[1], found.with) orelse continue;
        if (!r.eql(try renumber(d.a, y, pair[1], pair[0]), x)) continue;
        return row(d, f, shapes, try hold(d.a, x, pair[0]) orelse continue);
    }
    return none(f, try d.fmt("constant {s}", .{four}));
}

fn row(d: *Dev, f: *Function, shapes: []const S, text: S) !void {
    f.row = .{ .text = try d.fmt("{s} {s} ->{s}{s}|{s}\n", .{
        f.name,                                try mem.join(d.a, " ", shapes),
        if (f.out.shape.len == 0) "" else " ", f.out.shape,
        text,
    }) };
}

fn none(f: *Function, why: S) void {
    f.row = .{ .none = why };
}

/// The types that LLVM takes for it. LLVM says which arguments must be constants.
fn way(d: *Dev, f: *const Function, path: S) !union(enum) { call: Call, none: S } {
    if (f.args.len == 0 or f.args.len > 64) return error.ArgumentCount;
    var first: ?S = null;
    for (0..11) |k| {
        const types = try d.a.alloc(S, f.args.len);
        // A mask as a number or as bits, and bf16 as pairs of them. Then all but the first in another size.
        const n = if (k < 8) k / 2 else k - 7;
        for (types, f.args, 0..) |*t, arg, i| {
            const at = if (k >= 8)
                (if (i == 0) 0 else n)
            else if (mem.endsWith(u8, arg.types[0], "bfloat>"))
                k % 2
            else if (arg.shape[0] == 'i')
                n
            else
                0;
            t.* = arg.types[@min(at, arg.types.len - 1)];
        }
        const out = f.out.types[
            if (k < 8 and f.out.shape.len != 0 and f.out.shape[0] == 'i')
                @min(n, f.out.types.len - 1)
            else
                0
        ];
        var c: Call = .{ .d = d, .path = path, .f = f, .types = types, .out = out };
        while (true) {
            const why = switch (try c.clang(4, widest, &.{ "-emit-llvm", "-Xclang", "-disable-llvm-passes" })) {
                .ok => return .{ .call = c },
                .refused => |why| why,
            };
            const i = immediate(why) orelse {
                if (first == null) first = why[0 .. mem.findScalar(u8, why, '\n') orelse why.len];
                break;
            };
            if (i >= types.len or c.isFixed(i)) return error.BadConstantArgument;
            c.fixed |= @as(u64, 1) << @intCast(i);
            c.last = @max(c.last orelse 0, i);
        }
    }
    return .{ .none = first.? };
}

/// The number of the argument in `immarg operand has non-immediate parameter`, which the next line names.
fn immediate(text: S) ?usize {
    _, const after = mem.cut(u8, text, "immarg operand has non-immediate parameter\n") orelse return null;
    const line = after[0 .. mem.findScalar(u8, after, '\n') orelse after.len];
    _, const digits = mem.cut(u8, line, " %a") orelse return null;
    return fmt.parseInt(usize, digits, 10) catch null;
}

/// The name of the first instruction.
fn mnemonic(text: S) S {
    return text[0 .. mem.findAny(u8, text, " {;") orelse text.len];
}

/// With `#` for the constant, which is the scale of an index or the last operand. Null where that is not one place.
fn hold(a: A, text: S, was: u8) !?S {
    var out: ArrayList(u8) = .empty;
    var digits: [3]u8 = undefined;
    const number = fmt.bufPrint(&digits, "{d}", .{was}) catch unreachable;
    var i: usize = 0;
    var held: usize = 0;
    while (i < text.len) {
        const after = i + number.len;
        const here = r.starts(text[i..], number);
        const scale = here and r.starts(text[after..], "*") and mem.endsWith(u8, text[0..i], "+ ");
        const operand_ = here and (after == text.len or text[after] == ';') and mem.endsWith(u8, text[0..i], ", ");
        if (scale or operand_) {
            try out.append(a, '#');
            held += 1;
            i = after;
        } else {
            try out.append(a, text[i]);
            i += 1;
        }
    }
    return if (held == 1) out.items else null;
}

/// Each number `from` that stands alone becomes `to`.
fn renumber(a: A, text: S, from: u8, to: u8) !S {
    var out: Io.Writer.Allocating = .init(a);
    var i: usize = 0;
    while (i < text.len) {
        const start = i;
        while (i < text.len and (std.ascii.isAlphanumeric(text[i]) or text[i] == '_')) i += 1;
        const word = text[start..i];
        if (fmt.parseInt(u8, word, 10) catch null) |n| {
            if (n == from) try out.writer.print("{d}", .{to}) else try out.writer.writeAll(word);
        } else try out.writer.writeAll(word);
        if (i < text.len) {
            try out.writer.writeByte(text[i]);
            i += 1;
        }
    }
    return out.written();
}

test "a constant has one place in a text" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try testing.expectEqualStrings("vpslld zmm0, zmm4, #", (try hold(a, "vpslld zmm0, zmm4, 4", 4)).?);
    try testing.expectEqualStrings("v zmm0, [rdi + #*zmm1]", (try hold(a, "v zmm0, [rdi + 4*zmm1]", 4)).?);
    try testing.expectEqual(null, try hold(a, "v zmm0, 4;v zmm1, 4", 4));
    try testing.expectEqualStrings("v zmm8, 4, x8", try renumber(a, "v zmm8, 8, x8", 8, 4));
}

test "a declaration of the library" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var rest: S = "avx512.x\"]\n    #[x(y)]\n fn f(a: __m512bh, b: *const u8,\n) -> (u8, __mmask16);\n}";
    const got = try declaration(arena.allocator(), &rest);
    try testing.expectEqualStrings("avx512.x", got.name);
    try testing.expectEqual(2, got.args.len);
    try testing.expectEqualStrings("2x32", try shape(arena.allocator(), got.args[0]));
    try testing.expectEqualStrings("p", try shape(arena.allocator(), got.args[1]));
    try testing.expectEqualStrings("(u8, __mmask16)", got.out);
}
