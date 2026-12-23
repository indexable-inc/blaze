//! Functions whose code came out equal are in a program once. Generics make them: a vector of one pointer grows as a
//! vector of another does. See `icf.md`.
//!
//! Two functions are equal if their instructions, data, landing pads and frames are, and each call in one goes where
//! the call at the same place in the other goes, or to an equal function. So equal functions run the same
//! instructions, and it cannot be told which one a call entered. An address can be compared, so a function whose
//! address the program takes keeps code of its own, which others may share. Nobody can compare the entries of a
//! vtable. A stack trace may name another function with the same code, where the source has a generic twice.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const passes = @import("../ir/opt.zig").passes;
const A = std.mem.Allocator;
const FnId = ssa.FnId;

/// Past so many rounds everything stays apart, which is always right.
const most_rounds = 64;

/// For each function the one whose code it uses: itself, or one that keeps its code. In `a`.
/// `Body` is what a code generator made of a function:
///   `digest(*Body, *std.hash.Wyhash)` of all that `alike(*Body, *Body)` compares, which is all but the callees,
///   `callees(*Body)` and `named(*Body)`, iterators over the functions that it calls and whose address it takes.
pub fn run(comptime Body: type, a: A, m: *const ssa.Module, bodies: []const Body) error{OutOfMemory}![]const FnId {
    const to = try a.alloc(FnId, bodies.len);
    for (to, 0..) |*x, i| x.* = @intCast(i);
    // Without entries someone asks for functions by number, and a trace shows each of them.
    if (m.entries == null or m.traces != null or !passes.runs(.folding)) return to;
    var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer arena.deinit();
    var f: Fold(Body) = .{ .a = arena.allocator(), .m = m, .bodies = bodies, .class = to };
    try f.group();
    if (!try f.split()) {
        for (to, 0..) |*x, i| x.* = @intCast(i);
        return to;
    }
    try f.choose();
    return to;
}

fn Fold(comptime Body: type) type {
    return struct {
        a: A,
        m: *const ssa.Module,
        bodies: []const Body,
        /// The first function of those that are equal as far as we know.
        class: []FnId,
        /// Functions that are not alone in their class.
        shared: []FnId = &.{},

        const Self = @This();

        /// By all but the callees. Two that share only the digest stay apart.
        fn group(f: *Self) !void {
            var first: std.AutoHashMapUnmanaged(u64, FnId) = .empty;
            const twice = try f.a.alloc(bool, f.bodies.len);
            @memset(twice, false);
            var n: usize = 0;
            for (f.bodies, f.m.functions.items, 0..) |*body, *func, i| {
                if (func.absent() or func.machine != null) continue;
                var hash = std.hash.Wyhash.init(0);
                body.digest(&hash);
                const slot = try first.getOrPut(f.a, hash.final());
                if (!slot.found_existing) {
                    slot.value_ptr.* = @intCast(i);
                    continue;
                }
                const other = slot.value_ptr.*;
                if (!body.alike(&f.bodies[other])) continue;
                f.class[i] = other;
                n += 1 + @as(usize, @intFromBool(!twice[other]));
                twice[other] = true;
                twice[i] = true;
            }
            const list = try f.a.alloc(FnId, n);
            var k: usize = 0;
            for (twice, 0..) |yes, i| if (yes) {
                list[k] = @intCast(i);
                k += 1;
            };
            std.debug.assert(k == n);
            f.shared = list;
        }

        /// Takes classes apart until equal functions call equal functions. The start assumes too much and every round
        /// takes back what does not hold, so also functions that call each other in a circle come out equal, but a
        /// result before the end proves nothing. False if there is none.
        fn split(f: *Self) !bool {
            const next = try f.a.alloc(FnId, f.shared.len);
            for (0..most_rounds) |_| {
                std.mem.sortUnstable(FnId, f.shared, @as(*const Self, f), before);
                var changed = false;
                for (f.shared, next, 0..) |i, *to, k| {
                    to.* = if (k != 0 and f.order(f.shared[k - 1], i) == .eq) next[k - 1] else i;
                    changed = changed or to.* != f.class[i];
                }
                if (!changed) return true;
                for (f.shared, next) |i, to| f.class[i] = to;
            }
            return false;
        }

        fn before(f: *const Self, i: FnId, j: FnId) bool {
            return switch (f.order(i, j)) {
                .lt => true,
                .gt => false,
                // The first of a class gives it its name.
                .eq => i < j,
            };
        }

        fn order(f: *const Self, i: FnId, j: FnId) std.math.Order {
            if (f.class[i] != f.class[j]) return std.math.order(f.class[i], f.class[j]);
            var x = f.bodies[i].callees();
            var y = f.bodies[j].callees();
            // They are alike, so they have as many calls.
            while (x.next()) |p| {
                const q = y.next().?;
                if (f.class[p] != f.class[q]) return std.math.order(f.class[p], f.class[q]);
            }
            return .eq;
        }

        /// One of each class keeps its code, and with it all whose address someone may know.
        fn choose(f: *Self) !void {
            const known = try f.addresses();
            const best = try f.a.alloc(FnId, f.bodies.len);
            @memset(best, ssa.NONE);
            for (f.shared) |i| {
                const b = &best[f.class[i]];
                if (b.* == ssa.NONE or f.better(known, i, b.*)) b.* = i;
            }
            for (f.shared) |i| f.class[i] = if (known[i]) i else best[f.class[i]];
        }

        fn better(f: *const Self, known: []const bool, i: FnId, j: FnId) bool {
            if (known[i] != known[j]) return known[i];
            // Std tells the frames of a trace that matter by functions which it keeps from inlining.
            const x = f.m.functions.items[i].attrs.inlining == .never;
            const y = f.m.functions.items[j].attrs.inlining == .never;
            return if (x != y) x else i < j;
        }

        fn addresses(f: *Self) ![]const bool {
            const known = try f.a.alloc(bool, f.bodies.len);
            @memset(known, false);
            for (f.m.entries.?) |id| known[id] = true;
            if (f.m.personality) |id| known[id] = true;
            for (f.m.data_pointers.items) |p| if (p.target == .function) {
                known[p.target.function] = true;
            };
            for (f.m.definitions.items) |d| if (d.at == .code) {
                known[d.at.code.function] = true;
            };
            for (f.bodies) |*body| {
                var it = body.named();
                while (it.next()) |id| known[id] = true;
            }
            return known;
        }
    };
}

const testing = std.testing;

/// What `callees` and `named` give where the functions are the field `name` of the patches.
pub fn Ids(comptime Patch: type, comptime name: []const u8) type {
    return struct {
        patches: []const Patch,

        pub fn next(it: *@This()) ?FnId {
            if (it.patches.len == 0) return null;
            defer it.patches = it.patches[1..];
            return @field(it.patches[0], name);
        }
    };
}

const TestBody = struct {
    code: u8,
    to: []const Ref = &.{},
    names: []const Ref = &.{},

    const Ref = struct { id: FnId };

    pub fn digest(x: *const TestBody, h: *std.hash.Wyhash) void {
        // Bodies 7 and 8 meet in the table although they differ.
        std.hash.autoHash(h, if (x.code == 8) 7 else x.code);
    }
    pub fn alike(x: *const TestBody, y: *const TestBody) bool {
        return x.code == y.code and x.to.len == y.to.len and x.names.len == y.names.len;
    }
    pub fn callees(x: *const TestBody) Ids(Ref, "id") {
        return .{ .patches = x.to };
    }
    pub fn named(x: *const TestBody) Ids(Ref, "id") {
        return .{ .patches = x.names };
    }
};

fn expectFold(expected: []const FnId, bodies: []const TestBody, never: []const FnId, entries: ?[]const FnId) !void {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{ .entries = entries };
    for (bodies) |_| {
        var b = try ssa.SsaBuilder.init(a, "f", &.{}, .void);
        b.switchToBlock(try b.createBlock());
        try b.trap();
        _ = try m.addFunction(a, try b.finish());
    }
    for (never) |id| m.functions.items[id].attrs.inlining = .never;
    try testing.expectEqualSlices(FnId, expected, try run(TestBody, a, &m, bodies));
}

test "codegen fold: functions are equal down to the last one that they call" {
    // 1 and 2 call 3 and 4, which call 5 and 6, which differ. 7 and 8 call 5 both.
    const deep = [_]TestBody{
        .{ .code = 0, .to = &.{ .{ .id = 1 }, .{ .id = 2 }, .{ .id = 7 }, .{ .id = 8 } } },
        .{ .code = 1, .to = &.{.{ .id = 3 }} },
        .{ .code = 1, .to = &.{.{ .id = 4 }} },
        .{ .code = 2, .to = &.{.{ .id = 5 }} },
        .{ .code = 2, .to = &.{.{ .id = 6 }} },
        .{ .code = 7 },
        .{ .code = 8 },
        .{ .code = 1, .to = &.{.{ .id = 5 }} },
        .{ .code = 1, .to = &.{.{ .id = 5 }} },
    };
    try expectFold(&.{ 0, 1, 2, 3, 4, 5, 6, 7, 7 }, &deep, &.{}, &.{0});
    try expectFold(&.{ 0, 1, 2, 3, 4, 5, 6, 8, 8 }, &deep, &.{8}, &.{0});
    try expectFold(&.{ 0, 1, 2, 3, 4, 5, 6, 7, 8 }, &deep, &.{}, null);
    // Two circles, 1 with 2 and 3 with 4, and one that calls itself.
    try expectFold(&.{ 0, 1, 2, 1, 2, 5, 5 }, &.{
        .{ .code = 0 },
        .{ .code = 1, .to = &.{.{ .id = 2 }} },
        .{ .code = 2, .to = &.{.{ .id = 1 }} },
        .{ .code = 1, .to = &.{.{ .id = 4 }} },
        .{ .code = 2, .to = &.{.{ .id = 3 }} },
        .{ .code = 3, .to = &.{.{ .id = 5 }} },
        .{ .code = 3, .to = &.{.{ .id = 6 }} },
    }, &.{}, &.{0});
}

test "codegen fold: functions whose address is taken stay apart, and others use their code" {
    const names: []const TestBody.Ref = &.{ .{ .id = 3 }, .{ .id = 4 } };
    try expectFold(&.{ 0, 3, 3, 3, 4 }, &.{
        .{ .code = 0, .names = names },
        .{ .code = 1 },
        .{ .code = 1 },
        .{ .code = 1 },
        .{ .code = 1 },
    }, &.{1}, &.{0});
}

test "codegen fold: a program holds equal functions once and does the same" {
    const builtin = @import("builtin");
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    // 0 calls 1 and 2, which call 3 and 4. 5 differs from those two in a constant.
    for ([_][]const FnId{ &.{ 1, 2, 5 }, &.{3}, &.{4}, &.{}, &.{}, &.{} }, 0..) |calls, i| {
        var b = try ssa.SsaBuilder.init(a, "f", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        var sum = try b.mul(try b.param(0), try b.constU64(if (i == 5) 1003 else 1001));
        for (calls) |id| sum = try b.add(sum, try b.call(id, .u64, &.{sum}));
        try b.ret(sum);
        _ = try m.addFunction(a, try b.finish());
    }
    const whole = try @import("aarch64/module.zig").compileModule(a, &m, .native, .{});
    m.entries = &.{0};
    const once = try @import("aarch64/module.zig").compileModule(a, &m, .native, .{});
    const starts = once.fn_byte_offsets.items;
    for (0..5, [_]bool{ true, true, false, true, false }) |i, there| try testing.expectEqual(there, starts[i + 1] > starts[i]);
    try testing.expect(once.code_words < whole.code_words);
    const x86 = try @import("x86_64.zig").compileModule(a, &m, .native);
    for (x86.fn_byte_lens.items, [_]bool{ true, true, false, true, false, true }) |len, there| try testing.expectEqual(there, len != 0);
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return;
    const native = @import("tier0_aarch64.zig");
    for ([_]u64{ 0, 1, 37 }) |x| try testing.expectEqual(try native.runJitRaw(whole.words.items, x, 0, 0), try native.runJitRaw(once.words.items, x, 0, 0));
}
