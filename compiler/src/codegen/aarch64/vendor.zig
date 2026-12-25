//! The instruction behind each of LLVM's intrinsics for this processor, as text for the assembler.
//! An intrinsic's name holds that of its instruction and the types; the operands follow from the types.
//! What no row covers is unknown here, which the caller reports by name.
const std = @import("std");
const eql = std.mem.eql;

const vendor = @import("../vendor.zig");
const Shape = vendor.Shape;
const mem = std.mem;
const testing = std.testing;

const fcmla = "fcmla";
/// Vectors take the vector registers from 0 up in the order of the arguments, and so do scalars where
/// `scalars` says so. What is left but constants takes the general ones. Results start again from 0.
const Text = struct { text: []const u8, scalars: bool = true, general_result: bool = false };

const Form = union(enum) {
    /// The result, then every argument.
    plain,
    /// The first argument's register takes the result.
    tied,
    /// From a float to an integer of any size, and back.
    to_int,
    from_int,
    /// A scalar out of a whole vector.
    across,
    /// The arguments but the last stand between braces. With `true` the first one keeps lanes.
    table: bool,
    /// As it stands, with `#` for the constant, for calls with this many arguments.
    text: struct { []const u8, u8 },
    /// `ld2r`, one lane of each register, and whole registers.
    repeat: u8,
    lane: struct { name: []const u8, count: u8 },
    whole: struct { name: []const u8, count: u8 },
    prefetch,
};
pub const Row = struct {
    id: []const u8,
    form: Form,
    /// The instruction, where the intrinsic has another name.
    name: ?[]const u8 = null,
    /// After the operands.
    tail: []const u8 = "",
    /// The instruction holds the last argument.
    constant: bool = false,

    pub fn registerOnly(row: Row) bool {
        return switch (row.form) {
            .plain, .tied, .to_int, .from_int, .across, .table, .text => true,
            .repeat, .lane, .whole, .prefetch => false,
        };
    }

    /// Whether the instruction holds this one of `count` arguments.
    pub fn immediate(row: Row, index: usize, count: usize) bool {
        return switch (row.form) {
            .lane => index + 2 == count,
            .prefetch => index != 0,
            else => row.constant and index + 1 == count,
        };
    }

    pub fn call(row: Row, a: mem.Allocator, args: []const Shape, out: []const Shape) !vendor.Call {
        const x = try row.text(a, args, out);
        var in: std.ArrayList([]const u8) = .empty;
        var next: [2]u32 = .{ 0, 0 };
        for (args) |s| {
            if (s == .constant) continue;
            const file = @intFromBool(s == .pointer or (s != .vector and !x.scalars));
            try in.append(a, try std.fmt.allocPrint(a, "{c}{d}", .{ "vx"[file], next[file] }));
            next[file] += 1;
        }
        const results = try a.alloc([]const u8, out.len);
        for (results, 0..) |*r, n| {
            r.* = try std.fmt.allocPrint(a, "{c}{d}", .{ "vx"[@intFromBool(x.general_result)], n });
        }
        return .{ .text = x.text, .in = in.items, .out = results };
    }

    /// `out`: the results, of which a load of several registers has as many.
    fn text(row: Row, a: mem.Allocator, args: []const Shape, out: []const Shape) !Text {
        const name = row.name orelse row.id;
        const bad = error.InvalidVendorIntrinsic;
        var w: Writer = .{ .a = a };
        var result: Text = .{ .text = undefined };
        var constant: ?i128 = null;
        for (args, 0..) |s, i| {
            if ((s == .constant) != row.immediate(i, args.len)) return bad;
            if (s == .constant) constant = s.constant;
        }
        switch (row.form) {
            .plain, .tied => {
                if (out.len != 1 or args.len == 0) return bad;
                const compared = eql(u8, name, "facge") or eql(u8, name, "facgt");
                // One doubleword is a scalar, unless the other side has two elements.
                var whole = false;
                for (args) |s| whole = whole or (s == .vector and s.vector.count != 1);
                const to = if (compared and out[0] == .int) args[0] else out[0];
                try w.print("{s} ", .{name});
                try w.value(to, 0, whole);
                for (args[@intFromBool(row.form == .tied)..], @intFromBool(row.form == .tied)..) |s, n| {
                    try w.print(", ", .{});
                    try w.value(s, n, whole);
                }
            },
            .to_int, .from_int => {
                if (out.len != 1 or args.len != 1 + @as(usize, @intFromBool(row.constant))) return bad;
                const int = if (row.form == .to_int) out[0] else args[0];
                try w.print("{s} ", .{name});
                // Sixteen bits have only the vector registers' form. LLVM uses that for a half and a wider integer
                // too, which drops the integer's upper bits. Arm's headers ask for this one.
                if (int == .int and int.int >= 4) {
                    const letter: u8 = if (int.int == 8) 'x' else 'w';
                    if (row.form == .to_int) {
                        result.general_result = true;
                        try w.print("{c}0, ", .{letter});
                        try w.value(args[0], 0, false);
                    } else {
                        result.scalars = false;
                        try w.value(out[0], 0, false);
                        try w.print(", {c}0", .{letter});
                    }
                } else {
                    try w.value(out[0], 0, false);
                    try w.print(", ", .{});
                    try w.value(args[0], 0, false);
                }
                if (constant) |n| try w.print(", #{d}", .{n});
            },
            .across => {
                if (out.len != 1 or args.len != 1 or args[0] != .vector) return bad;
                const v = args[0].vector;
                const from = try Writer.letter(v.size);
                if (out[0] == .int) {
                    // Of two elements there is only the pairwise sum.
                    if (v.count == 2) {
                        try w.print("{c}addlp v0.1d, v0.2s", .{name[0]});
                    } else {
                        try w.print("{s} {c}0, v0.{d}{c}", .{ name, try Writer.letter(2 * v.size), v.count, from });
                    }
                } else {
                    const base = name[0 .. name.len - 1];
                    const add = eql(u8, base, "fadd");
                    if (add and v.count == 4) try w.print("faddp v0.4{c}, v0.4{c}, v0.4{c}\n", .{ from, from, from });
                    if (v.count == 2 or add) {
                        try w.print("{s}p {c}0, v0.2{c}", .{ base, from, from });
                    } else {
                        try w.print("{s} {c}0, v0.{d}{c}", .{ name, from, v.count, from });
                    }
                }
            },
            .table => |keep| {
                if (out.len != 1 or args.len < 2) return bad;
                const first = @intFromBool(keep);
                try w.print("{s} ", .{name[0..3]});
                try w.value(out[0], 0, true);
                try w.print(", ", .{});
                try w.list(args[first .. args.len - 1], first);
                try w.print(", ", .{});
                try w.value(args[args.len - 1], args.len - 1, true);
            },
            .text => |x| {
                const s, const count = x;
                if (out.len != 1 or args.len != count) return bad;
                result.scalars = !mem.startsWith(u8, s, "crc32");
                result.general_result = !result.scalars;
                for (s) |c| if (c == '#') try w.print("{d}", .{constant orelse return bad}) else try w.out.append(a, c);
            },
            .repeat => |n| {
                if (out.len != n or args.len != 1) return bad;
                try w.print("{s} ", .{name});
                try w.list(out, 0);
                try w.print(", [x0]", .{});
            },
            .lane => |x| {
                if (args.len != x.count + 2) return bad;
                try w.print("{s}{d} {{", .{ x.name, x.count });
                for (args[0..x.count], 0..) |s, n| {
                    if (s != .vector) return bad;
                    try w.print("{s}v{d}.{c}", .{ if (n == 0) "" else ", ", n, try Writer.letter(s.vector.size) });
                }
                try w.print("}}[{d}], [x0]", .{constant orelse return bad});
            },
            .whole => |x| {
                const vectors = if (x.name[0] == 'l') out else args[0 .. args.len - 1];
                if (vectors.len != x.count or
                    args.len == 0 or
                    args[args.len - 1] != .pointer or
                    vectors[0] != .vector)
                {
                    return bad;
                }
                // Single doublewords do not alternate, so only the plain form has them.
                const each: u8 = if (x.name.len == 3 or vectors[0].vector.count == 1) 1 else x.count;
                try w.print("{s}{d} ", .{ x.name[0..2], each });
                try w.list(vectors, 0);
                try w.print(", [x0]", .{});
            },
            .prefetch => {
                if (args.len != 4 or args[0] != .pointer) return bad;
                var n: [3]i128 = undefined;
                for (args[1..], &n) |s, *to| to.* = if (s == .constant) s.constant else return bad;
                const write, const locality, const data = n;
                if (write & ~@as(i128, 1) != 0 or locality < 0 or locality > 3 or data & ~@as(i128, 1) != 0) return bad;
                // The nearest cache comes first, and nothing to keep means the first one, once.
                const level = if (locality == 0) 0 else 3 - locality;
                const kind: i128 = if (write == 1) 2 else 1 - data;
                try w.print("prfm #{d}, [x0]", .{kind << 3 | level << 1 | @intFromBool(locality == 0)});
            },
        }
        try w.print("{s}", .{row.tail});
        result.text = w.out.items;
        return result;
    }
};

const rows = blk: {
    @setEvalBranchQuota(100_000);
    var out: []const Row = &.{};
    const plain =
        "shadd uhadd srhadd urhadd shsub uhsub sqadd uqadd sqsub uqsub sshl ushl sqshl uqshl srshl urshl sqrshl uqrshl " ++
        "sabd uabd smaxp sminp umaxp uminp addp sqdmulh sqrdmulh pmul pmull sqdmull fmulx frecps frsqrts fabd fmax fmin fmaxnm fminnm " ++
        "fmaxnmp fminnmp fmaxp fminp faddp famax famin cls clz sqabs sqneg abs urecpe ursqrte frecpe frsqrte frecpx frint32z frint32x frint64z frint64x " ++
        "saddlp uaddlp sqxtn uqxtn sqxtun fcvtxn addhn raddhn subhn rsubhn " ++
        "aesmc aesimc sha1h rax1 sm4ekey sm3ss1";
    var it = mem.tokenizeScalar(u8, plain, ' ');
    while (it.next()) |s| out = out ++ [_]Row{.{ .id = s, .form = .plain }};
    it = mem.tokenizeScalar(u8, "rshrn sqshrn uqshrn sqrshrn uqrshrn sqshrun sqrshrun sqshlu xar", ' ');
    while (it.next()) |s| out = out ++ [_]Row{.{ .id = s, .form = .plain, .constant = true }};
    it = mem.tokenizeScalar(
        u8,
        "suqadd usqadd sqrdmlah sqrdmlsh sdot udot usdot smmla ummla usmmla aese aesd sha1su0 sha1su1 sha256su0 sha256su1 sha512su0 sha512su1 sm3partw1 sm3partw2 sm4e",
        ' ',
    );
    while (it.next()) |s| out = out ++ [_]Row{.{ .id = s, .form = .tied }};
    it = mem.tokenizeScalar(u8, "fcvtns fcvtnu fcvtps fcvtpu fcvtms fcvtmu fcvtas fcvtau fjcvtzs", ' ');
    while (it.next()) |s| out = out ++ [_]Row{.{ .id = s, .form = .to_int }};
    it = mem.tokenizeScalar(u8, "saddlv uaddlv faddv fmaxv fminv fmaxnmv fminnmv", ' ');
    while (it.next()) |s| out = out ++ [_]Row{.{ .id = s, .form = .across }};
    it = mem.tokenizeScalar(u8, "sha1c sha1p sha1m", ' ');
    while (it.next()) |s| out = out ++ [_]Row{.{ .id = s, .form = .{ .text = .{ s ++ " q0, s1, v2.4s", 3 } } }};
    it = mem.tokenizeScalar(u8, "sha256h sha256h2", ' ');
    while (it.next()) |s| out = out ++ [_]Row{.{ .id = s, .form = .{ .text = .{ s ++ " q0, q1, v2.4s", 3 } } }};
    it = mem.tokenizeScalar(u8, "sha512h sha512h2", ' ');
    while (it.next()) |s| out = out ++ [_]Row{.{ .id = s, .form = .{ .text = .{ s ++ " q0, q1, v2.2d", 3 } } }};
    it = mem.tokenizeScalar(u8, "sm3tt1a sm3tt1b sm3tt2a sm3tt2b", ' ');
    while (it.next()) |s| {
        out = out ++ [_]Row{.{ .id = s, .form = .{ .text = .{ s ++ " v0.4s, v1.4s, v2.s[#]", 4 } }, .constant = true }};
    }
    it = mem.tokenizeScalar(u8, "crc32b crc32h crc32w crc32cb crc32ch crc32cw", ' ');
    while (it.next()) |s| out = out ++ [_]Row{.{ .id = s, .form = .{ .text = .{ s ++ " w0, w0, w1", 2 } } }};
    for ("1234") |n| {
        const c = n - '0';
        out = out ++ [_]Row{
            .{ .id = "tbl" ++ .{n}, .form = .{ .table = false } },
            .{ .id = "tbx" ++ .{n}, .form = .{ .table = true } },
            .{ .id = "ld" ++ .{n} ++ "r", .form = .{ .repeat = c } },
            .{ .id = "ld" ++ .{n} ++ "lane", .form = .{ .lane = .{ .name = "ld", .count = c } } },
            .{ .id = "st" ++ .{n} ++ "lane", .form = .{ .lane = .{ .name = "st", .count = c } } },
            .{ .id = "ld" ++ .{n}, .form = .{ .whole = .{ .name = "ld", .count = c } } },
            .{ .id = "st" ++ .{n}, .form = .{ .whole = .{ .name = "st", .count = c } } },
            .{ .id = "ld1x" ++ .{n}, .form = .{ .whole = .{ .name = "ld1", .count = c } } },
            .{ .id = "st1x" ++ .{n}, .form = .{ .whole = .{ .name = "st1", .count = c } } },
        };
    }
    break :blk out ++ [_]Row{
        .{ .id = "crc32x", .form = .{ .text = .{ "crc32x w0, w0, x1", 2 } } },
        .{ .id = "crc32cx", .form = .{ .text = .{ "crc32cx w0, w0, x1", 2 } } },
        .{ .id = "pmull64", .form = .{ .text = .{ "pmull v0.1q, v0.1d, v1.1d", 2 } } },
        .{ .id = "sqdmulls.scalar", .form = .{ .text = .{ "sqdmull d0, s0, s1", 2 } } },
        // The comparisons give integers, of the size of the floats at first.
        .{ .id = "facge", .form = .plain },
        .{ .id = "facgt", .form = .plain },
        .{ .id = "eor3s", .form = .{ .text = .{ "eor3 v0.16b, v0.16b, v1.16b, v2.16b", 3 } } },
        .{ .id = "eor3u", .form = .{ .text = .{ "eor3 v0.16b, v0.16b, v1.16b, v2.16b", 3 } } },
        .{ .id = "bcaxs", .form = .{ .text = .{ "bcax v0.16b, v0.16b, v1.16b, v2.16b", 3 } } },
        .{ .id = "bcaxu", .form = .{ .text = .{ "bcax v0.16b, v0.16b, v1.16b, v2.16b", 3 } } },
        .{ .id = "vsli", .form = .tied, .name = "sli", .constant = true },
        .{ .id = "vsri", .form = .tied, .name = "sri", .constant = true },
        .{ .id = "fp8.fscale", .form = .plain, .name = "fscale" },
        .{ .id = "vcvtfp2fxs", .form = .to_int, .name = "fcvtzs", .constant = true },
        .{ .id = "vcvtfp2fxu", .form = .to_int, .name = "fcvtzu", .constant = true },
        .{ .id = "vcvtfxs2fp", .form = .from_int, .name = "scvtf", .constant = true },
        .{ .id = "vcvtfxu2fp", .form = .from_int, .name = "ucvtf", .constant = true },
        .{ .id = "vcadd.rot90", .form = .plain, .name = "fcadd", .tail = ", #90" },
        .{ .id = "vcadd.rot270", .form = .plain, .name = "fcadd", .tail = ", #270" },
        .{ .id = "vcmla.rot0", .form = .tied, .name = fcmla, .tail = ", #0" },
        .{ .id = "vcmla.rot90", .form = .tied, .name = fcmla, .tail = ", #90" },
        .{ .id = "vcmla.rot180", .form = .tied, .name = fcmla, .tail = ", #180" },
        .{ .id = "vcmla.rot270", .form = .tied, .name = fcmla, .tail = ", #270" },
    };
};
/// LLVM's intrinsics that any processor has.
const general = [_]Row{
    .{ .id = "nearbyint", .form = .plain, .name = "frinti" },
    .{ .id = "roundeven", .form = .plain, .name = "frintn" },
    .{ .id = "fptosi.sat", .form = .to_int, .name = "fcvtzs" },
    .{ .id = "fptoui.sat", .form = .to_int, .name = "fcvtzu" },
    .{ .id = "prefetch", .form = .prefetch },
};

/// The name without the types at its end.
fn stem(name: []const u8) []const u8 {
    var s = name;
    while (mem.findScalarLast(u8, s, '.')) |at| {
        const t = s[at + 1 ..];
        const digits = if (t.len >= 2 and mem.findScalar(u8, "vifp", t[0]) != null) t[1..] else break;
        for (digits) |c| {
            if (!std.ascii.isDigit(c) and !(t[0] == 'v' and (c == 'i' or c == 'f' or c == 'p'))) return s;
        }
        s = s[0..at];
    }
    return s;
}

pub fn find(link: []const u8) ?Row {
    var s = stem(link);
    if (!mem.startsWith(u8, s, "llvm.")) return null;
    s = s["llvm.".len..];
    if (!mem.startsWith(u8, s, "aarch64.")) {
        for (general) |r| if (eql(u8, s, r.id)) return r;
        return null;
    }
    s = s["aarch64.".len..];
    for ([_][]const u8{ "neon.scalar.", "neon.", "crypto." }) |prefix| {
        if (mem.startsWith(u8, s, prefix)) {
            s = s[prefix.len..];
            break;
        }
    }
    for (rows) |r| if (eql(u8, s, r.id)) return r;
    return null;
}

const Writer = struct {
    a: mem.Allocator,
    out: std.ArrayList(u8) = .empty,

    fn print(w: *Writer, comptime f: []const u8, args: anytype) !void {
        try w.out.print(w.a, f, args);
    }

    fn letter(size: u8) !u8 {
        return switch (size) {
            1 => 'b',
            2 => 'h',
            4 => 's',
            8 => 'd',
            16 => 'q',
            else => error.InvalidVendorIntrinsic,
        };
    }

    /// `n`: the register. `whole`: a doubleword is a vector of one, not a scalar.
    fn value(w: *Writer, s: Shape, n: usize, whole: bool) !void {
        switch (s) {
            .vector => |v| if (v.count == 1 and !whole)
                try w.print("d{d}", .{n})
            else
                try w.print("v{d}.{d}{c}", .{ n, v.count, try letter(v.size) }),
            .float, .int => |size| try w.print("{c}{d}", .{ try letter(size), n }),
            .constant => |v| try w.print("#{d}", .{v}),
            .pointer => return error.InvalidVendorIntrinsic,
        }
    }

    fn list(w: *Writer, all: []const Shape, from: usize) !void {
        try w.print("{{", .{});
        for (all, from..) |s, n| {
            if (n != from) try w.print(", ", .{});
            if (s != .vector) return error.InvalidVendorIntrinsic;
            try w.value(s, n, true);
        }
        try w.print("}}", .{});
    }
};

test "codegen.aarch64.vendor names the instruction and its registers" {
    try testing.expect(find("llvm.aarch64.neon.umaxp.v16i8").?.registerOnly());
    try testing.expect(!find("llvm.aarch64.neon.ld2.v1i64.p0").?.registerOnly());
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const V = struct {
        fn v(size: u8, count: u8) Shape {
            return .{ .vector = .{ .size = size, .count = count } };
        }
    }.v;
    const one: Shape = .{ .constant = 1 };
    const Case = struct { []const u8, []const Shape, []const Shape, []const u8 };
    for ([_]Case{
        .{ "neon.umaxp.v16i8", &.{ V(1, 16), V(1, 16) }, &.{V(1, 16)}, "umaxp v0.16b, v0.16b, v1.16b" },
        .{ "neon.uqshl.v1i64", &.{ V(8, 1), V(8, 1) }, &.{V(8, 1)}, "uqshl d0, d0, d1" },
        .{ "neon.uqrshrn.v8i8", &.{ V(2, 8), one }, &.{V(1, 8)}, "uqrshrn v0.8b, v0.8h, #1" },
        .{ "neon.uaddlp.v1i64.v2i32", &.{V(4, 2)}, &.{V(8, 1)}, "uaddlp v0.1d, v0.2s" },
        .{ "neon.uaddlv.i64.v2i32", &.{V(4, 2)}, &.{.{ .int = 8 }}, "uaddlp v0.1d, v0.2s" },
        .{ "neon.fmaxv.f32.v2f32", &.{V(4, 2)}, &.{.{ .float = 4 }}, "fmaxp s0, v0.2s" },
        .{ "neon.facge.i32.f32", &.{ .{ .float = 4 }, .{ .float = 4 } }, &.{.{ .int = 4 }}, "facge s0, s0, s1" },
        .{ "crypto.aese", &.{ V(1, 16), V(1, 16) }, &.{V(1, 16)}, "aese v0.16b, v1.16b" },
        .{ "neon.vcmla.rot90.v4f32", &.{ V(4, 4), V(4, 4), V(4, 4) }, &.{V(4, 4)}, "fcmla v0.4s, v1.4s, v2.4s, #90" },
        .{ "neon.fcvtzs.i64.f64", &.{.{ .float = 8 }}, &.{.{ .int = 8 }}, "" },
        .{ "neon.fcvtns.i64.f64", &.{.{ .float = 8 }}, &.{.{ .int = 8 }}, "fcvtns x0, d0" },
        .{ "neon.vcvtfxs2fp.f32.i32", &.{ .{ .int = 4 }, one }, &.{.{ .float = 4 }}, "scvtf s0, w0, #1" },
        .{
            "neon.tbx2.v8i8",
            &.{ V(1, 8), V(1, 16), V(1, 16), V(1, 8) },
            &.{V(1, 8)},
            "tbx v0.8b, {v1.16b, v2.16b}, v3.8b",
        },
        .{
            "neon.ld2lane.v4i32.p0", &.{ V(4, 4), V(4, 4), one, .pointer },
            &.{ V(4, 4), V(4, 4) },  "ld2 {v0.s, v1.s}[1], [x0]",
        },
        .{ "neon.ld2.v1i64.p0", &.{.pointer}, &.{ V(8, 1), V(8, 1) }, "ld1 {v0.1d, v1.1d}, [x0]" },
        .{ "neon.st1x2.v16i8.p0", &.{ V(1, 16), V(1, 16), .pointer }, &.{}, "st1 {v0.16b, v1.16b}, [x0]" },
        .{ "crc32cx", &.{ .{ .int = 4 }, .{ .int = 8 } }, &.{.{ .int = 4 }}, "crc32cx w0, w0, x1" },
        // Too few arguments, a constant that is none, and a name nobody knows.
        .{ "crc32cx", &.{.{ .int = 4 }}, &.{.{ .int = 4 }}, "" },
        .{ "neon.uqrshrn.v8i8", &.{ V(2, 8), .{ .int = 4 } }, &.{V(1, 8)}, "" },
        .{ "neon.fmlal.v2f32.v4f16", &.{ V(4, 2), V(2, 4), V(2, 4) }, &.{V(4, 2)}, "" },
    }) |case| {
        const name, const args, const out, const want = case;
        const row = find(try mem.concat(a, u8, &.{ "llvm.aarch64.", name })) orelse {
            try testing.expectEqualStrings(want, "");
            continue;
        };
        const got = if (row.text(a, args, out)) |t| t.text else |_| "";
        try testing.expectEqualStrings(want, got);
    }
}
