//! The instruction behind each of LLVM's intrinsics for this processor, as text for the assembler.
//! AVX-512 is in `vendor_texts.txt`, which `dev vendor texts` writes from what LLVM makes of each declaration.
//! What nothing covers is unknown here, which the caller reports by name: AMX, Key Locker and XOP.
const std = @import("std");
const vendor = @import("../vendor.zig");
const asmr = @import("asm.zig");
const Shape = vendor.Shape;
const eql = std.mem.eql;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const mem = std.mem;
const Allocator = std.mem.Allocator;

const eax = "eax";
const ecx = "ecx";
const xmm0 = "xmm0";
const xmm1 = "xmm1";
const vtestpd = "vtestpd";
const vtestps = "vtestps";

const Form = enum {
    /// Two operands, the first of which is also the result. Then the constants.
    tied,
    /// The result, then every argument, then the constants.
    plain,
    /// The result, then the arguments in reverse.
    swapped,
    /// The mask is the last register, the address holds the scale.
    gather,
    /// The name is the whole text, with `#` for the constant.
    text,
    /// A comparison that sets flags, and the condition that makes the result 1.
    flags,
    /// The name is the line of `vendor_texts.txt` behind its first space.
    listed,
    prefetch,
};
pub const Row = struct {
    id: []const u8,
    /// The instruction, or the text.
    name: []const u8,
    form: Form = .text,
    constants: u8 = 0,
    condition: []const u8 = "",
    /// The comparison takes its operands the other way round.
    reversed: bool = false,
    /// Registers, where they are not the usual ones: vectors from 0 up in the order of the arguments, `general`
    /// for the others, and 0 or `rax` for the result.
    in: ?[]const []const u8 = null,
    out: ?[]const []const u8 = null,

    pub fn registerOnly(row: Row) bool {
        return switch (row.form) {
            .tied, .plain, .swapped, .flags => true,
            .text => eql(u8, row.id, "sha256rnds2"),
            .gather, .prefetch, .listed => false,
        };
    }

    pub fn immediate(row: Row, index: usize, count: usize) bool {
        if (row.form == .listed) {
            var words = mem.tokenizeScalar(u8, row.name, ' ');
            for (0..index) |_| _ = words.next();
            const word = words.next() orelse return false;
            return word[0] == '#' or word[0] == '@' or word[0] == '!';
        }
        return index + row.constants >= count;
    }

    /// The feature whose processors know the instruction with VEX, where others know only the form with EVEX.
    /// The name of the intrinsic says neither.
    pub fn older(row: Row) ?[]const u8 {
        if (row.form != .listed) return null;
        const text = row.name[mem.findScalar(u8, row.name, '|').? + 1 ..];
        return if (text[0] == '{') text[1..mem.findScalar(u8, text, '}').?] else null;
    }

    fn onlyCurrent(row: Row) bool {
        return mem.findScalar(u8, row.name, '!') != null;
    }

    /// The registers are those of the System V convention, as LLVM had them.
    fn listed(row: Row, a: Allocator, args: []const Shape, out: []const Shape, vex: bool) !vendor.Call {
        const bad = error.InvalidVendorIntrinsic;
        const bar = mem.findScalar(u8, row.name, '|').?;
        var words = mem.tokenizeScalar(u8, row.name[0..bar], ' ');
        var in: ArrayList([]const u8) = .empty;
        var vectors: u8 = 0;
        var generals: usize = 0;
        var constant: i128 = 0;
        var rounding: i128 = 4;
        for (args) |s| {
            const word = words.next() orelse return bad;
            if (word[0] == '#' or word[0] == '@' or word[0] == '!') {
                if (s != .constant) return bad;
                // LLVM has no code for another rounding.
                if (word[0] == '!' and s.constant != 4) return bad;
                if (word[0] == '#') constant = s.constant else rounding = s.constant;
                continue;
            }
            if (!s.eql(try parse(word))) return bad;
            if (s == .vector or s == .float) {
                try in.append(a, try vectorName(a, s, vectors));
                vectors += 1;
            } else {
                if (generals == 3) return bad;
                try in.append(a, try generalName(a, s, general[generals]));
                generals += 1;
            }
        }
        if (!eql(u8, words.next() orelse return bad, "->")) return bad;
        const word = words.next();
        if (out.len != @intFromBool(word != null) or (word != null and !out[0].eql(try parse(word.?)))) return bad;
        var w: ArrayList(u8) = .empty;
        const start = if (row.older()) |feature| bar + 1 + feature.len + 2 else bar + 1;
        if (vex) try w.appendSlice(a, "{vex} ");
        for (row.name[start..]) |c| switch (c) {
            ';' => try w.append(a, '\n'),
            '#' => try w.print(a, "{d}", .{constant}),
            // 4 is what the processor is set to do, and 8 keeps faults quiet.
            '$' => try w.appendSlice(a, switch (rounding) {
                4 => "",
                8 => ", {rn-sae}",
                9 => ", {rd-sae}",
                10 => ", {ru-sae}",
                11 => ", {rz-sae}",
                else => return bad,
            }),
            '@' => try w.appendSlice(a, switch (rounding) {
                4 => "",
                8, 12 => ", {sae}",
                else => return bad,
            }),
            else => try w.append(a, c),
        };
        const results: []const []const u8 = if (out.len == 0)
            &.{}
        else
            try a.dupe(
                []const u8,
                &.{if (out[0] == .int) try generalName(a, out[0], 0) else try vectorName(a, out[0], 0)},
            );
        return .{ .text = w.items, .in = in.items, .out = results };
    }

    /// `vex`: the form that `older` speaks of.
    pub fn call(row: Row, a: Allocator, args: []const Shape, out: []const Shape, vex: bool) !vendor.Call {
        const bad = error.InvalidVendorIntrinsic;
        if (row.form == .listed) return row.listed(a, args, out, vex);
        var in: ArrayList([]const u8) = .empty;
        var constants: ArrayList(i128) = .empty;
        var vectors: u8 = 0;
        var generals: usize = 0;
        for (args, 0..) |s, i| {
            if ((s == .constant) != row.immediate(i, args.len)) return bad;
            if (s == .constant) {
                try constants.append(a, s.constant);
            } else if (row.in) |names| {
                if (in.items.len == names.len) return bad;
                try in.append(a, names[in.items.len]);
            } else if (s == .vector) {
                try in.append(a, try vectorName(a, s, vectors));
                vectors += 1;
            } else {
                if (generals == general.len) return bad;
                try in.append(a, try generalName(a, s, general[generals]));
                generals += 1;
            }
        }
        if (constants.items.len != row.constants) return bad;
        if (row.in) |names| if (in.items.len != names.len) return bad;
        const results: []const []const u8 = row.out orelse switch (out.len) {
            0 => &.{},
            1 => try a.dupe(
                []const u8,
                &.{if (out[0] == .vector) try vectorName(a, out[0], 0) else try generalName(a, out[0], 0)},
            ),
            else => return bad,
        };
        if (results.len != out.len) return bad;

        var w: ArrayList(u8) = .empty;
        const regs = in.items;
        switch (row.form) {
            .tied => {
                if (results.len != 1 or regs.len == 0 or !eql(u8, regs[0], results[0])) return bad;
                try w.print(a, "{s} {s}", .{ row.name, regs[0] });
                for (regs[1..]) |r| try w.print(a, ", {s}", .{r});
                for (constants.items) |n| try w.print(a, ", {d}", .{n});
            },
            .plain, .swapped => {
                if (results.len != 1 or regs.len == 0) return bad;
                try w.print(a, "{s} {s}", .{ row.name, results[0] });
                for (0..regs.len) |i| try w.print(a, ", {s}", .{regs[if (row.form == .plain) i else regs.len - 1 - i]});
                for (constants.items) |n| try w.print(a, ", {d}", .{n});
            },
            .gather => {
                if (regs.len != 4 or results.len != 1 or constants.items.len != 1 or !eql(u8, regs[0], results[0])) {
                    return bad;
                }
                try w.print(a, "{s} {s}, [{s} + {s}*{d}], {s}", .{
                    row.name, regs[0], regs[1], regs[2], constants.items[0],
                    regs[3],
                });
            },
            .flags => {
                if (regs.len != 2 or results.len != 1 or !eql(u8, results[0], eax)) return bad;
                try w.print(a, "{s} {s}, {s}\n", .{
                    row.name,                          regs[@intFromBool(row.reversed)],
                    regs[@intFromBool(!row.reversed)],
                });
                // What compares unordered sets every flag, and so looks equal.
                if (eql(u8, row.condition, "equal")) {
                    try w.appendSlice(a, "sete al\nsetnp cl\nand al, cl");
                } else if (eql(u8, row.condition, "unequal")) {
                    try w.appendSlice(a, "setne al\nsetp cl\nor al, cl");
                } else try w.print(a, "set{s} al", .{row.condition});
                try w.appendSlice(a, "\nmovzx eax, al");
            },
            .listed => unreachable,
            // Whether it is to write, how near, and whether it is data. A hint may leave out the first.
            .prefetch => {
                if (out.len != 0 or regs.len != 1 or constants.items.len != 3 or constants.items[2] != 1) return bad;
                const near = std.math.cast(u2, constants.items[1]) orelse return bad;
                try w.print(a, "prefetch{s} [{s}]", .{ ([_][]const u8{ "nta", "t2", "t1", "t0" })[near], regs[0] });
            },
            .text => for (row.name) |c| if (c == '#') {
                if (constants.items.len != 1) return bad;
                try w.print(a, "{d}", .{constants.items[0]});
            } else try w.append(a, c),
        }
        return .{ .text = w.items, .in = regs, .out = results };
    }
};

/// rdi, rsi, rdx, r8. Not rcx, which `flags` writes.
const general = [_]u4{ 7, 6, 2, 8 };

fn vectorName(a: Allocator, s: Shape, n: u8) ![]const u8 {
    const size: u32 = switch (s) {
        .vector => |v| @as(u32, v.size) * v.count,
        .float => 16,
        else => return error.InvalidVendorIntrinsic,
    };
    return fmt.allocPrint(a, "{c}mm{d}", .{ @as(u8, switch (size) {
        16 => 'x',
        32 => 'y',
        64 => 'z',
        else => return error.InvalidVendorIntrinsic,
    }), n });
}

fn generalName(a: Allocator, s: Shape, n: u4) ![]const u8 {
    return asmr.generalName(a, n, switch (s) {
        .pointer => 8,
        .int => |size| size,
        else => return error.InvalidVendorIntrinsic,
    }) catch |err| if (err == error.OutOfMemory) error.OutOfMemory else error.InvalidVendorIntrinsic;
}

pub fn find(link: []const u8) ?Row {
    if (eql(u8, link, "llvm.prefetch.p0")) return .{ .id = link, .name = "", .form = .prefetch, .constants = 3 };
    const start = "llvm.x86.";
    if (!mem.startsWith(u8, link, start)) return null;
    return named(link[start.len..]);
}

fn named(id: []const u8) ?Row {
    if (table.get(id)) |row| return row;
    var key: [80]u8 = undefined;
    const word = fmt.bufPrint(&key, "\n{s} ", .{id}) catch return null;
    const at = (mem.find(u8, texts, word) orelse return null) + word.len;
    return .{ .id = id, .name = texts[at..mem.findScalarPos(u8, texts, at, '\n').?], .form = .listed };
}

const texts = "\n" ++ @embedFile("vendor_texts.txt");

/// `4x8` eight elements of four bytes, `f4` `i4` scalars, `p` a pointer.
fn parse(word: []const u8) error{InvalidVendorIntrinsic}!Shape {
    const bad = error.InvalidVendorIntrinsic;
    return switch (word[0]) {
        'p' => .pointer,
        'i' => .{ .int = fmt.parseInt(u8, word[1..], 10) catch return bad },
        'f' => .{ .float = fmt.parseInt(u8, word[1..], 10) catch return bad },
        else => .{ .vector = .{
            .size = fmt.parseInt(u8, word[0..1], 10) catch return bad,
            .count = fmt.parseInt(u8, word[2..], 10) catch return bad,
        } },
    };
}

const table: std.StaticStringMap(Row) = blk: {
    @setEvalBranchQuota(200_000);
    var list: [rows.len]struct { []const u8, Row } = undefined;
    for (rows, &list) |r, *to| to.* = .{ r.id, r };
    break :blk .initComptime(list);
};

const Name = struct { []const u8, []const u8 };

fn same(comptime form: Form, comptime constants: u8, comptime names: []const Name) [names.len]Row {
    var out: [names.len]Row = undefined;
    for (names, &out) |n, *to| to.* = .{ .id = n[0], .name = n[1], .form = form, .constants = constants };
    return out;
}

/// `comieq.ss` and the other comparisons of one element.
fn compared(comptime prefix: []const u8, comptime suffix: []const u8) [12]Row {
    var out: [12]Row = undefined;
    var n: usize = 0;
    for ([_][]const u8{ "comi", "ucomi" }) |i| {
        for ([_]struct { []const u8, []const u8, bool }{
            .{ "eq", "equal", false }, .{ "neq", "unequal", false }, .{ "gt", "a", false }, .{ "ge", "ae", false },
            // Less is greater the other way round, or unordered would be less.
            .{ "lt", "a", true },      .{ "le", "ae", true },
        }) |c| {
            out[n] = .{
                .id = prefix ++ i ++ c[0] ++ "." ++ suffix,
                .name = i ++ suffix,
                .form = .flags,
                .condition = c[1],
                .reversed = c[2],
            };
            n += 1;
        }
    }
    return out;
}

fn flags(comptime names: []const struct { []const u8, []const u8, []const u8 }) [names.len]Row {
    var out: [names.len]Row = undefined;
    for (names, &out) |n, *to| to.* = .{ .id = n[0], .name = n[1], .form = .flags, .condition = n[2] };
    return out;
}

/// The comparisons of strings, by the flag that they return.
fn strings() [14]Row {
    var out: [14]Row = undefined;
    var n: usize = 0;
    for ([_][]const u8{ "e", "i" }) |kind| {
        const in: []const []const u8 = if (kind[0] == 'e') &.{ xmm0, eax, xmm1, "edx" } else &.{ xmm0, xmm1 };
        const name = "pcmp" ++ kind ++ "str";
        out[n] = .{
            .id = "sse42." ++ name ++ "i128",
            .name = name ++ "i xmm0, xmm1, #",
            .constants = 1,
            .in = in,
            .out = &.{ecx},
        };
        out[n + 1] = .{
            .id = "sse42." ++ name ++ "m128",
            .name = name ++ "m xmm0, xmm1, #",
            .constants = 1,
            .in = in,
            .out = &.{xmm0},
        };
        n += 2;
        for ([_]Name{ .{ "a", "a" }, .{ "c", "b" }, .{ "o", "o" }, .{ "s", "s" }, .{ "z", "e" } }) |c| {
            out[n] = .{
                .id = "sse42." ++ name ++ "i" ++ c[0] ++ "128",
                .name = name ++ "i xmm0, xmm1, #\nset" ++ c[1] ++ " al\nmovzx eax, al",
                .constants = 1,
                .in = in,
                .out = &.{eax},
            };
            n += 1;
        }
    }
    return out;
}

/// The mask of the parts to save is in edx:eax.
fn states() [12]Row {
    const names = [_][]const u8{ "xsave", "xsaveopt", "xsavec", "xsaves", "xrstor", "xrstors" };
    var out: [12]Row = undefined;
    for (names, 0..) |name, i| {
        for ([_][]const u8{ "", "64" }, 0..) |wide, j| {
            out[2 * i + j] = .{ .id = name ++ wide, .name = name ++ wide ++ " [rdi]", .in = &.{ "rdi", "edx", eax } };
        }
    }
    return out;
}

/// Products of parts, added to the first argument.
fn dots() [24]Row {
    var out: [24]Row = undefined;
    var n: usize = 0;
    for ([_][]const u8{ "bssd", "bsud", "buud", "wsud", "wusd", "wuud" }) |kind| {
        for ([_][]const u8{ "", "s" }) |s| {
            for ([_][]const u8{ "128", "256" }) |width| {
                out[n] = .{
                    .id = "avx2.vpdp" ++ kind ++ s ++ "." ++ width,
                    .name = "vpdp" ++ kind ++ s,
                    .form = .tied,
                };
                n += 1;
            }
        }
    }
    return out;
}

const rows = same(.tied, 0, &.{
    .{ "aesni.aesenc", "aesenc" },
    .{ "aesni.aesenclast", "aesenclast" },
    .{ "aesni.aesdec", "aesdec" },
    .{ "aesni.aesdeclast", "aesdeclast" },
    .{ "sha1msg1", "sha1msg1" },
    .{ "sha1msg2", "sha1msg2" },
    .{ "sha1nexte", "sha1nexte" },
    .{ "sha256msg1", "sha256msg1" },
    .{ "sha256msg2", "sha256msg2" },
    .{ "sse.max.ps", "maxps" },
    .{ "sse.max.ss", "maxss" },
    .{ "sse.min.ps", "minps" },
    .{ "sse.min.ss", "minss" },
    .{ "sse2.max.pd", "maxpd" },
    .{ "sse2.max.sd", "maxsd" },
    .{ "sse2.min.pd", "minpd" },
    .{ "sse2.min.sd", "minsd" },
    .{ "sse2.cvtsd2ss", "cvtsd2ss" },
    .{ "sse2.packssdw.128", "packssdw" },
    .{ "sse2.packsswb.128", "packsswb" },
    .{ "sse2.packuswb.128", "packuswb" },
    .{ "sse41.packusdw", "packusdw" },
    .{ "sse2.pavg.b", "pavgb" },
    .{ "sse2.pavg.w", "pavgw" },
    .{ "sse2.pmadd.wd", "pmaddwd" },
    .{ "sse2.pmulh.w", "pmulhw" },
    .{ "sse2.pmulhu.w", "pmulhuw" },
    .{ "sse2.psad.bw", "psadbw" },
    .{ "sse2.psll.d", "pslld" },
    .{ "sse2.psll.q", "psllq" },
    .{ "sse2.psll.w", "psllw" },
    .{ "sse2.psra.d", "psrad" },
    .{ "sse2.psra.w", "psraw" },
    .{ "sse2.psrl.d", "psrld" },
    .{ "sse2.psrl.q", "psrlq" },
    .{ "sse2.psrl.w", "psrlw" },
    .{ "ssse3.pmadd.ub.sw.128", "pmaddubsw" },
    .{ "ssse3.pmul.hr.sw.128", "pmulhrsw" },
    .{ "ssse3.pshuf.b.128", "pshufb" },
    .{ "ssse3.psign.b.128", "psignb" },
    .{ "ssse3.psign.w.128", "psignw" },
    .{ "ssse3.psign.d.128", "psignd" },
    .{ "sse4a.extrq", "extrq" },
    .{ "sse4a.insertq", "insertq" },
    .{ "vgf2p8mulb.128", "gf2p8mulb" },
}) ++ same(.tied, 1, &.{
    .{
        "pclmulqdq",
        "pclmulqdq",
    },
    .{ "sha1rnds4", "sha1rnds4" },
    .{ "sse.cmp.ps", "cmpps" },
    .{ "sse.cmp.ss", "cmpss" },
    .{
        "sse2.cmp.pd",
        "cmppd",
    },
    .{ "sse2.cmp.sd", "cmpsd" },
    .{ "sse41.dppd", "dppd" },
    .{ "sse41.dpps", "dpps" },
    .{
        "sse41.insertps",
        "insertps",
    },
    .{ "sse41.mpsadbw", "mpsadbw" },
    .{ "sse41.round.sd", "roundsd" },
    .{ "sse41.round.ss", "roundss" },
    .{ "vgf2p8affineqb.128", "gf2p8affineqb" },
    .{ "vgf2p8affineinvqb.128", "gf2p8affineinvqb" },
}) ++ same(.tied, 2, &.{ .{ "sse4a.extrqi", "extrq" }, .{ "sse4a.insertqi", "insertq" } }) ++ same(.plain, 0, &.{
    .{ "aesni.aesimc", "aesimc" },
    .{ "aesni.aesenc.256", "vaesenc" },
    .{ "aesni.aesenclast.256", "vaesenclast" },
    .{ "aesni.aesdec.256", "vaesdec" },
    .{ "aesni.aesdeclast.256", "vaesdeclast" },
    .{ "avx.cvt.pd2dq.256", "vcvtpd2dq" },
    .{ "avx.cvt.ps2dq.256", "vcvtps2dq" },
    .{ "avx.cvtt.pd2dq.256", "vcvttpd2dq" },
    .{ "avx.cvtt.ps2dq.256", "vcvttps2dq" },
    .{ "avx.max.pd.256", "vmaxpd" },
    .{ "avx.max.ps.256", "vmaxps" },
    .{ "avx.min.pd.256", "vminpd" },
    .{ "avx.min.ps.256", "vminps" },
    .{ "avx.rcp.ps.256", "vrcpps" },
    .{ "avx.rsqrt.ps.256", "vrsqrtps" },
    .{ "avx.vpermilvar.pd", "vpermilpd" },
    .{ "avx.vpermilvar.pd.256", "vpermilpd" },
    .{ "avx.vpermilvar.ps", "vpermilps" },
    .{ "avx.vpermilvar.ps.256", "vpermilps" },
    .{ "avx2.packssdw", "vpackssdw" },
    .{ "avx2.packsswb", "vpacksswb" },
    .{ "avx2.packusdw", "vpackusdw" },
    .{ "avx2.packuswb", "vpackuswb" },
    .{ "avx2.pavg.b", "vpavgb" },
    .{ "avx2.pavg.w", "vpavgw" },
    .{ "avx2.pmadd.ub.sw", "vpmaddubsw" },
    .{ "avx2.pmadd.wd", "vpmaddwd" },
    .{ "avx2.pmul.hr.sw", "vpmulhrsw" },
    .{ "avx2.pmulh.w", "vpmulhw" },
    .{ "avx2.pmulhu.w", "vpmulhuw" },
    .{ "avx2.psad.bw", "vpsadbw" },
    .{ "avx2.pshuf.b", "vpshufb" },
    .{ "avx2.psign.b", "vpsignb" },
    .{ "avx2.psign.w", "vpsignw" },
    .{ "avx2.psign.d", "vpsignd" },
    .{ "avx2.psll.d", "vpslld" },
    .{ "avx2.psll.q", "vpsllq" },
    .{ "avx2.psll.w", "vpsllw" },
    .{ "avx2.psra.d", "vpsrad" },
    .{ "avx2.psra.w", "vpsraw" },
    .{ "avx2.psrl.d", "vpsrld" },
    .{ "avx2.psrl.q", "vpsrlq" },
    .{ "avx2.psrl.w", "vpsrlw" },
    .{ "avx2.psllv.d", "vpsllvd" },
    .{ "avx2.psllv.d.256", "vpsllvd" },
    .{ "avx2.psllv.q", "vpsllvq" },
    .{ "avx2.psllv.q.256", "vpsllvq" },
    .{ "avx2.psrav.d", "vpsravd" },
    .{ "avx2.psrav.d.256", "vpsravd" },
    .{ "avx2.psrlv.d", "vpsrlvd" },
    .{ "avx2.psrlv.d.256", "vpsrlvd" },
    .{ "avx2.psrlv.q", "vpsrlvq" },
    .{ "avx2.psrlv.q.256", "vpsrlvq" },
    .{ "bmi.bextr.32", "bextr" },
    .{ "bmi.bextr.64", "bextr" },
    .{ "bmi.bzhi.32", "bzhi" },
    .{ "bmi.bzhi.64", "bzhi" },
    .{ "bmi.pdep.32", "pdep" },
    .{ "bmi.pdep.64", "pdep" },
    .{ "bmi.pext.32", "pext" },
    .{ "bmi.pext.64", "pext" },
    .{ "sse.cvtss2si", "cvtss2si" },
    .{ "sse.cvtss2si64", "cvtss2si" },
    .{ "sse.cvttss2si", "cvttss2si" },
    .{ "sse.cvttss2si64", "cvttss2si" },
    .{ "sse2.cvtsd2si", "cvtsd2si" },
    .{ "sse2.cvtsd2si64", "cvtsd2si" },
    .{ "sse2.cvttsd2si", "cvttsd2si" },
    .{ "sse2.cvttsd2si64", "cvttsd2si" },
    .{ "sse.rcp.ps", "rcpps" },
    .{ "sse.rcp.ss", "rcpss" },
    .{ "sse.rsqrt.ps", "rsqrtps" },
    .{ "sse.rsqrt.ss", "rsqrtss" },
    .{ "sse2.cvtpd2dq", "cvtpd2dq" },
    .{ "sse2.cvtps2dq", "cvtps2dq" },
    .{ "sse2.cvttpd2dq", "cvttpd2dq" },
    .{ "sse2.cvttps2dq", "cvttps2dq" },
    .{ "sse41.phminposuw", "phminposuw" },
    .{ "vgf2p8mulb.256", "vgf2p8mulb" },
}) ++ same(.plain, 1, &.{
    .{
        "aesni.aeskeygenassist",
        "aeskeygenassist",
    },
    .{ "avx.cmp.pd.256", "vcmppd" },
    .{ "avx.cmp.ps.256", "vcmpps" },
    .{ "avx.dp.ps.256", "vdpps" },
    .{
        "avx.round.pd.256",
        "vroundpd",
    },
    .{ "avx.round.ps.256", "vroundps" },
    .{ "avx2.mpsadbw", "vmpsadbw" },
    .{ "pclmulqdq.256", "vpclmulqdq" },
    .{ "sse41.round.pd", "roundpd" },
    .{ "sse41.round.ps", "roundps" },
    .{
        "vcvtps2ph.128",
        "vcvtps2ph",
    },
    .{ "vcvtps2ph.256", "vcvtps2ph" },
    .{ "vgf2p8affineqb.256", "vgf2p8affineqb" },
    .{ "vgf2p8affineinvqb.256", "vgf2p8affineinvqb" },
}) ++ same(.swapped, 0, &.{ .{ "avx2.permd", "vpermd" }, .{ "avx2.permps", "vpermps" } }) ++ same(.gather, 1, &.{
    .{ "avx2.gather.d.d", "vpgatherdd" },
    .{ "avx2.gather.d.d.256", "vpgatherdd" },
    .{ "avx2.gather.d.pd", "vgatherdpd" },
    .{ "avx2.gather.d.pd.256", "vgatherdpd" },
    .{ "avx2.gather.d.ps", "vgatherdps" },
    .{ "avx2.gather.d.ps.256", "vgatherdps" },
    .{ "avx2.gather.d.q", "vpgatherdq" },
    .{ "avx2.gather.d.q.256", "vpgatherdq" },
    .{ "avx2.gather.q.d", "vpgatherqd" },
    .{ "avx2.gather.q.d.256", "vpgatherqd" },
    .{ "avx2.gather.q.pd", "vgatherqpd" },
    .{ "avx2.gather.q.pd.256", "vgatherqpd" },
    .{ "avx2.gather.q.ps", "vgatherqps" },
    .{ "avx2.gather.q.ps.256", "vgatherqps" },
    .{ "avx2.gather.q.q", "vpgatherqq" },
    .{ "avx2.gather.q.q.256", "vpgatherqq" },
}) ++ flags(&.{
    .{ "avx.ptestnzc.256", "vptest", "a" }, .{ "sse41.ptestnzc", "ptest", "a" },
    .{
        "avx.vtestc.pd.256",
        vtestpd,
        "b",
    },
    .{ "avx.vtestc.ps.256", vtestps, "b" }, .{ "avx.vtestnzc.pd", vtestpd, "a" },
    .{
        "avx.vtestnzc.pd.256",
        vtestpd,
        "a",
    },
    .{ "avx.vtestnzc.ps", vtestps, "a" },   .{ "avx.vtestnzc.ps.256", vtestps, "a" },
    .{ "avx.vtestz.pd.256", vtestpd, "e" }, .{ "avx.vtestz.ps.256", vtestps, "e" },
}) ++ compared("sse.", "ss") ++ compared("sse2.", "sd") ++ strings() ++ states() ++ dots() ++ same(.text, 0, &.{
    .{ "avx.ldu.dq.256", "vlddqu ymm0, [rdi]" },                .{ "sse3.ldu.dq", "lddqu xmm0, [rdi]" },
    // No vector lives across a call, and the upper halves are all that a caller could see.
    .{ "avx.vzeroall", "vzeroupper" },                          .{ "avx.vzeroupper", "vzeroupper" },
    .{ "clflushopt", "clflushopt [rdi]" },                      .{ "sse2.clflush", "clflush [rdi]" },
    .{ "fxsave", "fxsave [rdi]" },                              .{ "fxsave64", "fxsave64 [rdi]" },
    .{ "fxrstor", "fxrstor [rdi]" },                            .{ "fxrstor64", "fxrstor64 [rdi]" },
    .{ "sse.ldmxcsr", "ldmxcsr [rdi]" },                        .{ "sse.stmxcsr", "stmxcsr [rdi]" },
    .{ "sse.sfence", "sfence" },                                .{ "sse2.lfence", "lfence" },
    .{ "sse2.mfence", "mfence" },                               .{ "sse2.pause", "pause" },
    // It writes to rdi.
    .{ "sse2.maskmov.dqu", "maskmovdqu xmm0, xmm1" },           .{ "rdtsc", "rdtsc\nshl rdx, 32\nor rax, rdx" },
    .{ "xend", "xend" },                                        .{ "xtest", "xtest\nsetne al\nmovzx eax, al" },
    // A transaction that fails goes on behind `xbegin` with its status in eax.
    .{ "xbegin", "mov eax, -1\n.byte 0xc7, 0xf8, 0, 0, 0, 0" },
}) ++ [_]Row{
    .{ .id = "xabort", .name = ".byte 0xc6, 0xf8, #", .constants = 1 },
    // The last argument is always in xmm0.
    .{
        .id = "sha256rnds2",
        .name = "sha256rnds2 xmm1, xmm2, xmm0",
        .in = &.{ xmm1, "xmm2", xmm0 },
        .out = &.{xmm1},
    },
    .{ .id = "sse42.crc32.32.8", .name = "crc32 edi, sil", .out = &.{"edi"} },
    .{ .id = "sse42.crc32.32.16", .name = "crc32 edi, si", .out = &.{"edi"} },
    .{ .id = "sse42.crc32.32.32", .name = "crc32 edi, esi", .out = &.{"edi"} },
    .{ .id = "sse42.crc32.64.64", .name = "crc32 rdi, rsi", .out = &.{"rdi"} },
    // Adding -1 to the carry carries if it is 1.
    .{ .id = "addcarry.32", .name = "add dil, -1\nadc esi, edx\nsetc al", .out = &.{ "al", "esi" } },
    .{ .id = "addcarry.64", .name = "add dil, -1\nadc rsi, rdx\nsetc al", .out = &.{ "al", "rsi" } },
    .{ .id = "subborrow.32", .name = "add dil, -1\nsbb esi, edx\nsetc al", .out = &.{ "al", "esi" } },
    .{ .id = "subborrow.64", .name = "add dil, -1\nsbb rsi, rdx\nsetc al", .out = &.{ "al", "rsi" } },
    .{ .id = "rdrand.16", .name = "rdrand ax\nsetc cl\nmovzx ecx, cl", .out = &.{ "ax", ecx } },
    .{ .id = "rdrand.32", .name = "rdrand eax\nsetc cl\nmovzx ecx, cl", .out = &.{ eax, ecx } },
    .{ .id = "rdrand.64", .name = "rdrand rax\nsetc cl\nmovzx ecx, cl", .out = &.{ "rax", ecx } },
    .{ .id = "rdseed.16", .name = "rdseed ax\nsetc cl\nmovzx ecx, cl", .out = &.{ "ax", ecx } },
    .{ .id = "rdseed.32", .name = "rdseed eax\nsetc cl\nmovzx ecx, cl", .out = &.{ eax, ecx } },
    .{ .id = "rdseed.64", .name = "rdseed rax\nsetc cl\nmovzx ecx, cl", .out = &.{ "rax", ecx } },
    .{ .id = "rdtscp", .name = "rdtscp\nshl rdx, 32\nor rax, rdx", .out = &.{ "rax", ecx } },
    .{ .id = "xgetbv", .name = "xgetbv\nshl rdx, 32\nor rax, rdx", .in = &.{ecx} },
    .{ .id = "xsetbv", .name = "xsetbv", .in = &.{ ecx, "edx", eax } },
};

// Each line is a declaration of the library: `dev vendor cases` writes the file.
test "codegen.x86_64.vendor makes code for what the library declares" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const inline_asm = @import("../inline_asm.zig");
    var seen: usize = 0;
    var wrong: u32 = 0;
    var lines = mem.tokenizeScalar(u8, @embedFile("vendor_cases.txt"), '\n');
    while (lines.next()) |line| {
        var words = mem.tokenizeScalar(u8, line, ' ');
        const id = words.next().?;
        const row = named(id) orelse {
            // Whole families are refused, and nothing else.
            const known = for ([_][]const u8{
                "avx512.vp2intersect", "avx10",       "aesdec128kl", "aesdec256kl",
                "aesdecwide",          "aesenc128kl", "aesenc256kl", "aesencwide",
                "encodekey",           "loadiwkey",   "movrs",       "prefetchrs",
                "tbm.",                "vbcstne",     "vcvtne",      "vsha512",
                "vsm3",                "vsm4",        "ldtilecfg",   "sttilecfg",
                "tile",                "tcmm",        "td",          "tcvt",
            }) |family| {
                if (mem.startsWith(u8, id, family)) break true;
            } else false;
            if (!known) {
                std.debug.print("no row: {s}\n", .{line});
                wrong += 1;
            }
            continue;
        };
        seen += @intFromBool(row.form != .listed);
        var args: ArrayList(Shape) = .empty;
        var out: ArrayList(Shape) = .empty;
        var list = &args;
        while (words.next()) |w| if (eql(u8, w, "->")) {
            list = &out;
        } else try list.append(a, try parse(w));
        for (args.items, 0..) |*s, i| {
            if (row.immediate(i, args.items.len)) {
                s.* = .{ .constant = if (row.form != .listed) 1 else if (row.onlyCurrent()) 4 else 8 };
            }
        }
        for ([_]bool{ false, true }) |vex| {
            if (vex and row.older() == null) continue;
            const call = row.call(a, args.items, out.items, vex) catch |err| {
                std.debug.print("{t}: {s}\n", .{ err, line });
                wrong += 1;
                continue;
            };
            var operands: ArrayList(inline_asm.Operand) = .empty;
            var i: usize = 0;
            for (args.items) |s| {
                if (s != .constant) {
                    try operands.append(a, .{ .reg = .{
                        .name = call.in[i],
                        .explicit = true,
                        .in = .{ .offset = @intCast(i * 64), .size = bytes(s) },
                    } });
                    i += 1;
                }
            }
            for (call.out, out.items, 0..) |name, s, n| {
                try operands.append(a, .{ .reg = .{
                    .name = name,
                    .explicit = true,
                    .written = true,
                    .late = true,
                    .out = .{ .offset = @intCast(n * 64), .size = bytes(s) },
                } });
            }
            for ([_]@import("../../ir/ssa/mod.zig").convention.Target{ .sysv, .win64 }) |target| {
                var o: @import("../assembler.zig").Output = .{ .a = a };
                _ = inline_asm.make(&o, target, .{
                    .template = &.{.{ .text = call.text }},
                    .operands = operands.items,
                }) catch |err| {
                    std.debug.print("{t}: {s}: {s}\n", .{ err, line, call.text });
                    wrong += 1;
                    break;
                };
            }
        }
    }
    try t.expectEqual(0, wrong);
    // Every row belongs to a declaration.
    try t.expectEqual(rows.len, seen);
}

fn bytes(s: Shape) u8 {
    return switch (s) {
        .vector => |v| v.size * v.count,
        .int, .float => |size| size,
        .pointer => 8,
        .constant => unreachable,
    };
}

test "codegen.x86_64.vendor puts operands where the instruction reads them" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const V = struct {
        fn v(size: u8, count: u8) Shape {
            return .{ .vector = .{ .size = size, .count = count } };
        }
    }.v;
    const word: Shape = .{ .int = 4 };
    const one: Shape = .{ .constant = 1 };
    const Case = struct { []const u8, []const Shape, []const Shape, []const u8 };
    for ([_]Case{
        .{ "avx2.pshuf.b", &.{ V(1, 32), V(1, 32) }, &.{V(1, 32)}, "vpshufb ymm0, ymm0, ymm1" },
        .{ "avx2.psll.d", &.{ V(4, 8), V(4, 4) }, &.{V(4, 8)}, "vpslld ymm0, ymm0, xmm1" },
        .{ "avx2.permd", &.{ V(4, 8), V(4, 8) }, &.{V(4, 8)}, "vpermd ymm0, ymm1, ymm0" },
        .{
            "avx2.gather.d.q.256",
            &.{ V(8, 4), .pointer, V(4, 4), V(8, 4), .{ .constant = 8 } },
            &.{V(8, 4)},
            "vpgatherdq ymm0, [rdi + xmm1*8], ymm2",
        },
        .{ "avx512.psll.d.512", &.{ V(4, 16), V(4, 4) }, &.{V(4, 16)}, "vpslld zmm0, zmm0, xmm1" },
        .{
            "avx512.mask.cmp.sd",
            &.{ V(8, 2), V(8, 2), .{ .constant = 30 }, .{ .int = 1 }, .{ .constant = 8 } },
            &.{.{ .int = 1 }},
            "kmovw k1, edi\nvcmpsd k0 {k1}, xmm0, xmm1, {sae}, 30\nkmovw eax, k0",
        },
        .{
            "avx512.add.pd.512",
            &.{ V(8, 8), V(8, 8), .{ .constant = 11 } },
            &.{V(8, 8)},
            "vaddpd zmm0, zmm0, zmm1, {rz-sae}",
        },
        .{
            "avx512.scatter.dpd.512",
            &.{ .pointer, .{ .int = 1 }, V(4, 8), V(8, 8), .{ .constant = 8 } },
            &.{},
            "kmovw k1, esi\nvscatterdpd qword ptr [rdi + 8*ymm0] {k1}, zmm1",
        },
        // No rounding, and too few elements.
        .{ "avx512.add.pd.512", &.{ V(8, 8), V(8, 8), .{ .constant = 3 } }, &.{V(8, 8)}, "" },
        .{ "avx512.add.pd.512", &.{ V(8, 8), V(8, 4), .{ .constant = 8 } }, &.{V(8, 8)}, "" },
        .{ "sse.comilt.ss", &.{ V(4, 4), V(4, 4) }, &.{word}, "comiss xmm1, xmm0\nseta al\nmovzx eax, al" },
        .{
            "sse.ucomieq.ss",
            &.{ V(4, 4), V(4, 4) },
            &.{word},
            "ucomiss xmm0, xmm1\nsete al\nsetnp cl\nand al, cl\nmovzx eax, al",
        },
        .{ "bmi.pext.32", &.{ word, word }, &.{word}, "pext eax, edi, esi" },
        .{
            "sse42.pcmpestric128",
            &.{ V(1, 16), word, V(1, 16), word, one },
            &.{word},
            "pcmpestri xmm0, xmm1, 1\nsetb al\nmovzx eax, al",
        },
        // Too few arguments, and a number that is not constant.
        .{ "bmi.pext.32", &.{}, &.{word}, "" },
        .{ "sse.cmp.ps", &.{ V(4, 4), V(4, 4), .{ .int = 1 } }, &.{V(4, 4)}, "" },
    }) |case| {
        const got = if (named(case[0]).?.call(arena.allocator(), case[1], case[2], false)) |x| x.text else |_| "";
        try t.expectEqualStrings(case[3], got);
    }
}
