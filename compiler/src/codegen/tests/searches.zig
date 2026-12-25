//! Loops that look for a byte, as machine code against the same loop in Zig: every length, place and alignment, with
//! memory that is not there on both sides, and the loops that must stay as they are.
const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../../ir/ssa/mod.zig");
const opt = @import("../../ir/opt.zig");
const os = @import("../../fast/os_fast.zig");
const jit = @import("../tier0_aarch64.zig");
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

const Case = enum {
    newline,
    either,
    /// A text of JSON: a control byte, a quote and a backslash each leave by a way of their own.
    json,
    high,
    /// Too many spans for comparisons, so two tables.
    many,
    /// The byte is an argument, and may be more than a byte.
    needle,
    /// The byte is read before the loop, and stands first in the comparison.
    needle_read,
    /// Two pointers in place of an address and a counter, until they are the same.
    pointers,
    /// A second counter, and an address of its own.
    counters,

    fn stops(case: Case, byte: u8, x: u64) bool {
        return switch (case) {
            .newline, .pointers, .counters => byte == '\n',
            .either => byte == '\n' or byte == '"',
            .json => byte < 0x20 or byte == '"' or byte == '\\',
            .high => byte >= 0x80,
            .many => mem.findScalar(u8, separators, byte) != null,
            .needle => byte == x,
            .needle_read => byte == newline,
        };
    }

    /// `x` where it says what to look for, or null where it says from where on.
    fn sought(case: Case) ?u64 {
        return switch (case) {
            .needle => '\n',
            .needle_read => @intFromPtr(&newline),
            else => null,
        };
    }

    fn stop(case: Case, k: usize) u8 {
        return switch (case) {
            .newline, .pointers, .counters, .needle, .needle_read => '\n',
            .either => "\n\""[k % 2],
            .json => "\x00\x1f\"\\\n"[k % 5],
            .high => ([_]u8{ 0x80, 0xff, 0x90 })[k % 3],
            .many => separators[k % separators.len],
        };
    }
};

const newline: u8 = '\n';
const separators = "\x00\n\r\"(,:;[]{}\x7f\xff";

const Refused = enum { write, call, ordered, counter, sum, wide, digits, other_byte, second_way_back };

/// `fn(bytes, x, n)`: twice the place of the first byte that stops the loop, and one more, or twice `n`.
fn program(a: mem.Allocator, case: Case, refused: ?Refused) !ssa.Function {
    var b = try ssa.SsaBuilder.init(a, "search", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const on = try b.createBlock();
    const hit = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    const x = try b.param(1);
    const n = try b.param(2);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const two = try b.constU64(2);
    const from = if (case.sought() != null) zero else x;
    const sought = if (case == .needle_read) try b.load8(try b.reinterpret(x, .ptr), 0) else x;
    const end = try b.gep(p, n, 1);
    try b.writeVar(0, entry, if (case == .pointers) try b.gep(p, from, 1) else from);
    try b.writeVar(1, entry, if (case == .counters) try b.mul(from, try b.constU64(3)) else zero);
    try b.writeVar(2, entry, try b.gep(p, from, 1));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const other = try b.readVar(1, head);
    const own = try b.readVar(2, head);
    try b.branch(if (case == .pointers) try b.cmp(.cmp_ne, i, end) else try b.cmp(.cmp_ult, i, n), body, done);
    b.switchToBlock(body);
    const address = switch (case) {
        .pointers => i,
        .counters => own,
        else => try b.gep(p, i, 1),
    };
    const byte = if (refused == .ordered)
        try b.atomicLoad(.u8, address)
    else if (refused == .wide)
        try b.load16(address, 0)
    else
        try b.load8(address, 0);
    if (refused == .write) try b.store8(try b.gep(p, try b.constU64(400), 1), i, 0);
    if (refused == .call) _ = try b.call(0, .u64, &.{i});
    const eq = struct {
        fn eq(c: *ssa.SsaBuilder, l: ssa.ValueId, r: u64) !ssa.ValueId {
            return c.cmp(.cmp_eq, l, try c.constU64(r));
        }
    }.eq;
    const ask = switch (case) {
        .newline, .pointers, .counters => try eq(&b, byte, '\n'),
        .either => try b.bitOr(try eq(&b, byte, '\n'), try eq(&b, byte, '"')),
        .json => try b.cmp(.cmp_ult, byte, try b.constU64(0x20)),
        .high => try b.bitAnd(byte, try b.constU64(0x80)),
        .many => blk: {
            var any = try eq(&b, byte, separators[0]);
            for (separators[1..]) |c| any = try b.bitOr(any, try eq(&b, byte, c));
            break :blk any;
        },
        .needle => try b.cmp(.cmp_eq, byte, x),
        .needle_read => try b.cmp(.cmp_eq, sought, byte),
    };
    if (refused) |why| switch (why) {
        // A way out that the counter decides, or a sum, or another byte.
        .counter => try b.branch(try b.bitOr(ask, try b.cmp(.cmp_eq, try b.mul(i, i), try b.constU64(2500))), hit, on),
        .other_byte => try b.branch(try b.bitOr(ask, try eq(&b, try b.load8(address, 1), 'z')), hit, on),
        .digits => try b.branch(try b.cmp(.cmp_ult, try b.constU64(9), try b.sub(byte, try b.constU64('0'))), hit, on),
        else => try b.branch(ask, hit, on),
    } else if (case == .json) {
        const quote = try b.createBlock();
        const slash = try b.createBlock();
        try b.branch(ask, hit, quote);
        b.switchToBlock(quote);
        try b.branch(try eq(&b, byte, '"'), hit, slash);
        b.switchToBlock(slash);
        try b.branch(try eq(&b, byte, '\\'), hit, on);
    } else try b.branch(ask, hit, on);
    b.switchToBlock(on);
    try b.writeVar(0, on, if (case == .pointers) try b.gep(i, one, 1) else try b.add(i, one));
    try b.writeVar(
        1,
        on,
        if (refused == .sum)
            try b.add(other, byte)
        else if (case == .counters)
            try b.add(other, try b.constU64(3))
        else
            other,
    );
    try b.writeVar(2, on, try b.gep(own, one, 1));
    if (refused == .second_way_back) {
        const again = try b.createBlock();
        try b.branch(try eq(&b, byte, 'q'), again, head);
        b.switchToBlock(again);
        try b.jump(head);
    } else try b.jump(head);
    b.switchToBlock(hit);
    const place = if (case == .pointers) try b.sub(i, p) else i;
    // The other counter is three times this one, so this is twice the place.
    const twice = if (case == .counters) try b.sub(other, i) else try b.mul(place, two);
    try b.ret(try b.add(twice, one));
    b.switchToBlock(done);
    try b.ret(if (refused == .sum)
        other
    else if (case == .counters)
        try b.sub(other, i)
    else
        try b.mul(if (case == .pointers) try b.sub(i, p) else i, two));
    return b.finish();
}

fn expected(case: Case, bytes: []const u8, x: u64, n: usize) u64 {
    var i: usize = if (case.sought() != null) 0 else x;
    while (i < n) : (i += 1) if (case.stops(bytes[i], x)) return 2 * i + 1;
    return 2 * i;
}

fn vectors(f: *const ssa.Function) bool {
    return mem.findScalar(ssa.Op, f.insts.items(.op), .v128) != null;
}

/// The address of the code, which stays mapped until the test ends.
const Code = struct {
    memory: []align(heap.page_size_min) u8,

    fn init(a: mem.Allocator, f: *const ssa.Function) !Code {
        var module: ssa.Module = .{};
        defer module.deinit(a);
        _ = try module.addFunction(a, try f.clone(a));
        var image = try @import("../aarch64.zig").compileModule(a, &module, .native, .native());
        defer image.deinit(a);
        // A short run must not pay for the vectors: neither for a frame nor for registers that a caller keeps.
        try testing.expectEqual(0, image.fn_frame_sizes.items[0]);
        return .{ .memory = try jit.loadJitBytes(mem.sliceAsBytes(image.words.items)) };
    }

    fn deinit(c: Code) void {
        os.unmapPages(c.memory);
    }

    fn run(c: Code, bytes: [*]const u8, x: u64, n: u64) u64 {
        const entry: *const fn ([*]const u8, u64, u64) callconv(.c) u64 = @ptrCast(c.memory.ptr);
        return entry(bytes, x, n);
    }
};

const runs_here = builtin.cpu.arch == .aarch64 and
    builtin.os.tag != .windows and
    @import("../executable_memory.zig").live;

/// One page of memory between two that are not there.
pub const Island = struct {
    all: []align(heap.page_size_min) u8,
    page: []u8,

    pub fn init() !Island {
        if (builtin.os.tag == .windows) return error.SkipZigTest;
        const size = heap.pageSize();
        const all = try os.mmap(
            null,
            3 * size,
            .{ .READ = true, .WRITE = true },
            .{ .TYPE = .PRIVATE, .ANONYMOUS = true },
            -1,
            0,
        );
        for ([_]usize{ 0, 2 }) |k| {
            if (os.mprotect(@ptrCast(@alignCast(all.ptr + k * size)), size, .{}) != 0) return error.NoProtection;
        }
        return .{ .all = all, .page = all[size..][0..size] };
    }

    pub fn deinit(i: Island) void {
        os.unmapPages(i.all);
    }
};

test "a search in vectors gives what the loop gives, for every length, place and alignment" {
    const a = testing.allocator;
    for (std.enums.values(Case)) |case| {
        errdefer debug.print("search {t}\n", .{case});
        var f = try program(a, case, null);
        defer f.deinit(a);
        _ = try opt.optimizeFuncFor(a, &f, true);
        try ssa.validateFunc(a, &f, null);
        try testing.expect(vectors(&f));
        if (!runs_here) continue;
        const code = try Code.init(a, &f);
        defer code.deinit();
        const land = try Island.init();
        defer land.deinit();
        const page = land.page;
        @memset(page, 'a');
        // From the first byte of the page on, and up to its last.
        for ([_]bool{ false, true }) |up| {
            for (0..201) |n| {
                for (0..16) |shift| {
                    const bytes = if (up) page[page.len - shift - n ..][0..n] else page[shift..][0..n];
                    const start: u64 = case.sought() orelse (n + shift) % 3 * (n / 8);
                    for (0..n + 1) |at| {
                        // A second one behind the first, which must not be found in its place.
                        const second = at + 1 + at % 7;
                        if (at < n) bytes[at] = case.stop(at);
                        if (second < n) bytes[second] = case.stop(second);
                        const got = code.run(bytes.ptr, start, n);
                        const want = expected(case, bytes, start, n);
                        if (got != want) {
                            debug.print("{d} bytes, a stop at {d}, shift {d}, from {d}: {d} for {d}\n", .{
                                n,
                                at,
                                shift,
                                start,
                                got,
                                want,
                            });
                            return error.Different;
                        }
                        if (at < n) bytes[at] = 'a';
                        if (second < n) bytes[second] = 'a';
                    }
                }
            }
        }
    }
}

test "a search whose bound lies behind the end of memory reads nothing that is not there" {
    if (!runs_here) return error.SkipZigTest;
    const a = testing.allocator;
    for (std.enums.values(Case)) |case| {
        errdefer debug.print("search {t}\n", .{case});
        var f = try program(a, case, null);
        defer f.deinit(a);
        _ = try opt.optimizeFuncFor(a, &f, true);
        const code = try Code.init(a, &f);
        defer code.deinit();
        const land = try Island.init();
        defer land.deinit();
        const page = land.page;
        @memset(page, 'a');
        const x: u64 = case.sought() orelse 0;
        for (1..161) |back| {
            for (0..back) |at| {
                const bytes = page[page.len - back ..];
                bytes[at] = case.stop(at);
                defer bytes[at] = 'a';
                for ([_]usize{ 1, 15, 16, 40, 63, 64, 100, 5000, 100_000 }) |past| {
                    try testing.expectEqual(2 * at + 1, code.run(bytes.ptr, x, back + past));
                }
                // The sum of the address and such a bound is less than the address.
                for ([_]u64{ 0, 1, 16, 1 << 20, @intFromPtr(bytes.ptr), @intFromPtr(bytes.ptr) - 40 }) |less| {
                    try testing.expectEqual(2 * at + 1, code.run(bytes.ptr, x, std.math.maxInt(u64) - less));
                }
            }
        }
    }
}

test "a value that is more than a byte is found nowhere, though its low byte is there" {
    if (!runs_here) return error.SkipZigTest;
    const a = testing.allocator;
    var f = try program(a, .needle, null);
    defer f.deinit(a);
    _ = try opt.optimizeFuncFor(a, &f, true);
    const code = try Code.init(a, &f);
    defer code.deinit();
    var bytes: [300]u8 = @splat('b');
    for (0..300) |n| try testing.expectEqual(2 * n, code.run(&bytes, 'b' + 256, n));
    try testing.expectEqual(1, code.run(&bytes, 'b', 300));
}

test "a search inside a loop over lines leaves the outer loop its values" {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "lines", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const outer = try b.createBlock();
    const line = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const on = try b.createBlock();
    const end = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    const n = try b.param(2);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.param(1));
    try b.jump(outer);
    b.switchToBlock(outer);
    try b.branch(try b.cmp(.cmp_ult, try b.readVar(0, outer), n), line, done);
    b.switchToBlock(line);
    const start = try b.readVar(0, line);
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, end);
    b.switchToBlock(body);
    try b.branch(try b.cmp(.cmp_eq, try b.load8(try b.gep(p, i, 1), 0), try b.constU64('\n')), end, on);
    b.switchToBlock(on);
    try b.writeVar(0, on, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    b.switchToBlock(end);
    const length = try b.sub(try b.readVar(0, end), start);
    try b.writeVar(1, end, try b.add(try b.mul(try b.readVar(1, end), try b.constU64(31)), length));
    try b.writeVar(0, end, try b.add(try b.readVar(0, end), try b.constU64(1)));
    try b.jump(outer);
    b.switchToBlock(done);
    try b.ret(try b.readVar(1, done));
    var f = try b.finish();
    defer f.deinit(a);
    _ = try opt.optimizeFuncFor(a, &f, true);
    try ssa.validateFunc(a, &f, null);
    try testing.expect(vectors(&f));
    if (!runs_here) return;
    const code = try Code.init(a, &f);
    defer code.deinit();
    var random: std.Random.DefaultPrng = .init(7);
    var text: [20_000]u8 = undefined;
    for ([_]u64{ 1, 5, 30, 100, 400 }) |mean| {
        for (&text) |*byte| {
            byte.* = if (random.random().uintLessThan(u64, mean) == 0)
                '\n'
            else
                random.random().intRangeAtMost(u8, 11, 255);
        }
        for ([_]usize{ 0, 1, 17, 999, text.len }) |size| {
            var want: u64 = 3;
            var at: usize = 0;
            while (at < size) {
                const stop = mem.findScalarPos(u8, text[0..size], at, '\n') orelse size;
                want = want *% 31 +% (stop - at);
                at = stop + 1;
            }
            try testing.expectEqual(want, code.run(&text, 3, size));
        }
    }
}

test "a loop that writes, calls, or leaves for another reason than its byte stays as it is" {
    const a = testing.allocator;
    for (std.enums.values(Refused)) |why| {
        errdefer debug.print("refused {t}\n", .{why});
        var f = try program(a, .newline, why);
        defer f.deinit(a);
        if (why != .second_way_back) _ = try opt.optimizeFuncFor(a, &f, true) else {
            // The way back that is there twice would be joined before the search saw it.
            var arena: heap.ArenaAllocator = .init(a);
            defer arena.deinit();
            _ = try opt.testing.loop_lanes.run(a, &f, arena.allocator());
        }
        try testing.expect(!vectors(&f));
    }
}
