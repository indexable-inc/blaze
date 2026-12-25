//! Every operation and cast of 16-bit and 128-bit floats: native code, the evaluator and Zig agree.
//! The runtime routines are the ones that Zig links into this test.
const std = @import("std");
const host = @import("builtin");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const abi = @import("../code/abi.zig");
const soft = @import("../code/soft.zig");
const lower = @import("../code/lower.zig");
const eval = @import("../code/eval.zig");
const native = @import("../../codegen/tests/calling.zig");
const Float = @import("../code/scalar_eval.zig").Float;
const t = std.testing;
const math = std.math;
const mem = std.mem;

const all = [_]type{ f16, f32, f64, f128, i8, u8, i16, u16, i32, u32, i64, u64, i128, u128 };

fn address(comptime target: abi.Target, routine: soft.Routine) usize {
    const cc = comptime native.callerConvention(target);
    return switch (routine) {
        // No float needs them: `tests/transfer.zig` has these.
        .memcpy, .memmove, .memset => unreachable,
        inline else => |r| {
            const s = comptime r.signature();
            const R = Zig(s.result);
            const A = Zig(s.args[0]);
            // The linked copy follows the host. The wrapper follows the target.
            const LA = Linked(A, R);
            const LR = Linked(R, A);
            const F = if (s.args.len == 1) fn (LA) callconv(.c) LR else fn (LA, LA) callconv(.c) LR;
            const linked = if (r == .__floatuntitf and host.cpu.arch == .x86_64 and host.os.tag == .windows) struct {
                // Zig's copy takes this one integer as two words there.
                fn call(x: u128) R {
                    const halves = @extern(*const fn (u64, u64) callconv(.c) R, .{ .name = @tagName(r) });
                    return halves(@truncate(x), @intCast(x >> 64));
                }
            }.call else @extern(*const F, .{ .name = @tagName(r) });
            const wrapper = struct {
                fn one(x: native.Passed(A)) callconv(cc) native.Returned(R, target) {
                    return native.as(native.Returned(R, target), native.as(R, linked(native.as(LA, native.as(A, x)))));
                }

                fn two(x: native.Passed(A), y: native.Passed(A)) callconv(cc) native.Returned(R, target) {
                    return native.as(
                        native.Returned(R, target),
                        native.as(R, linked(native.as(LA, native.as(A, x)), native.as(LA, native.as(A, y)))),
                    );
                }
            };
            return if (s.args.len == 1) @intFromPtr(&wrapper.one) else @intFromPtr(&wrapper.two);
        },
    };
}

/// How the linked copy takes or returns a T. On an x86-64 Mac, Apple's convention for these routines
/// puts an f16 in an integer register, unless the other format is f128.
fn Linked(comptime T: type, comptime other: type) type {
    if (T == f16 and other != f128 and host.cpu.arch == .x86_64 and host.os.tag.isDarwin()) return u16;
    return if (T == f16) native.Passed(T) else T;
}

fn Zig(comptime prim: ty.Prim) type {
    for (all) |T| if (mem.eql(u8, @typeName(T), @tagName(prim))) return T;
    unreachable;
}

const Bench = struct {
    a: mem.Allocator,
    ts: ty.Types,
    routines: soft.Routines,
    rng: std.Random,
    used: soft.Set = .empty,

    /// Only what `needs` names is supplied, as in a program.
    fn build(self: *Bench, comptime target: abi.Target, body: *g.Body) !@import("../../codegen/jit.zig").JitArena {
        const a = self.a;
        const r = body.statements[0].assign.value;
        const source = body.locals[1].ty;
        var set: soft.Set = .empty;
        try soft.needs(self.ts, ssa.convention.of(target), source, r, &set);
        self.used.setUnion(set);
        var routines: soft.Routines = .{};
        var it = set.iterator();
        while (it.next()) |routine| routines.put(routine, self.routines.getAssertContains(routine));
        var f = try lower.lowerWith(a, self.ts, body, .{ .target = target, .export_c = target, .routines = &routines });
        // The linker's part.
        for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.rhs)) |*op, *lo, *hi| {
            if (op.* == .extern_addr) {
                const at = address(
                    target,
                    @fromBackingInt(@as(@typeInfo(soft.Routine).@"enum".tag_type, @intCast(lo.*))),
                );
                op.* = .const_u64;
                lo.* = @truncate(at);
                hi.* = @truncate(at >> 32);
            }
        }
        var module: ssa.Module = .{};
        _ = try module.addFunction(a, f);
        try ssa.validateFunc(a, &module.functions.items[0], &module);
        return native.publishAbi(a, &module, target);
    }

    fn check(
        self: *Bench,
        comptime target: abi.Target,
        comptime op: []const u8,
        comptime A: type,
        comptime R: type,
    ) !void {
        errdefer std.debug.print("{t} {s} {s} to {s}\n", .{ target, op, @typeName(A), @typeName(R) });
        const pair = comptime std.meta.stringToEnum(g.BinaryOp, op) != null;
        const text = comptime std.fmt.comptimePrint("{d} {s}{s}; 0 {s} 1{s}; ret", .{
            1 + @as(u8, @intFromBool(pair)),
            @typeName(R),
            " " ++ @typeName(A) ++ if (pair) " " ++ @typeName(A) else "",
            op,
            if (pair) " 2" else "",
        });
        var body = try @import("../code/native_test.zig").parse(self.a, text);
        if (comptime mem.eql(u8, op, "cast")) {
            const statements = try self.a.dupe(g.Statement, body.statements);
            statements[0].assign.value.cast.kind = if (!isFloat(A))
                .int_to_float
            else if (isFloat(R))
                .float_to_float
            else
                .float_to_int;
            body.statements = statements;
        }
        var code = try self.build(target, &body);
        defer code.deinit();
        const cc = comptime native.callerConvention(target);
        const F = if (pair)
            fn (native.Passed(A), native.Passed(A)) callconv(cc) native.Returned(R, target)
        else
            fn (native.Passed(A)) callconv(cc) native.Returned(R, target);
        const run = try code.getFn(*const F, 0);
        for (0..1500) |i| {
            const x = value(A, self.rng, i);
            const y = value(A, self.rng, i / 11);
            errdefer std.debug.print("inputs {x} {x}\n", .{ bits(x), bits(y) });
            const got: R = native.as(R, if (pair) run(native.pass(x), native.pass(y)) else run(native.pass(x)));
            const args = [_]u128{ bits(x), bits(y) };
            const expected = try eval.eval(self.a, self.ts, &body, args[0 .. 1 + @as(usize, @intFromBool(pair))]);
            const wanted: R = compute(op, R, x, y);
            if (Float.of(body.locals[0].ty)) |f| {
                if (f.isNan(bits(wanted))) {
                    try t.expect(f.isNan(expected) and f.isNan(bits(got)));
                    continue;
                }
            }
            try t.expectEqual(bits(wanted), expected);
            try t.expectEqual(bits(wanted), bits(got));
        }
    }
};

fn compute(comptime op: []const u8, comptime R: type, x: anytype, y: @TypeOf(x)) R {
    const A = @TypeOf(x);
    if (comptime mem.eql(u8, op, "neg")) return -x;
    if (comptime mem.eql(u8, op, "cast")) {
        if (comptime !isFloat(A)) return @floatFromInt(x);
        return if (comptime isFloat(R)) @import("../code/scalar_eval.zig").cast(R, x) else math.lossyCast(R, x);
    }
    return switch (comptime std.meta.stringToEnum(g.BinaryOp, op) orelse unreachable) {
        .add => x + y,
        .sub => x - y,
        .mul => x * y,
        .div => x / y,
        .rem => if (y == 0 or math.isNan(y) or !math.isFinite(x)) math.nan(A) else @rem(x, y),
        .eq => x == y,
        .ne => x != y,
        .lt => x < y,
        .le => x <= y,
        .gt => x > y,
        .ge => x >= y,
        else => comptime unreachable,
    };
}

fn isFloat(comptime T: type) bool {
    return @typeInfo(T) == .float;
}

fn bits(x: anytype) u128 {
    const T = @TypeOf(x);
    if (T == bool) return @intFromBool(x);
    return @as(@Int(.unsigned, @bitSizeOf(T)), @bitCast(x));
}

/// Eleven edges first. Then bit patterns, and magnitudes spread over the range of the narrower types.
fn value(comptime T: type, rng: std.Random, i: usize) T {
    const U = @Int(.unsigned, @bitSizeOf(T));
    if (comptime !isFloat(T)) {
        if (i % 11 == i) {
            return @bitCast(([_]U{
                0,                              1,              2,
                3,                              7,              1 << (@bitSizeOf(T) - 1),
                (1 << (@bitSizeOf(T) - 1)) - 1, math.maxInt(U), math.maxInt(U) - 1,
                math.maxInt(U) / 3,             100,
            })[i]);
        }
        return @bitCast(rng.int(U) >> rng.uintLessThan(math.Log2Int(U), @bitSizeOf(T) - 1));
    }
    const edges = [_]T{
        0,            -0.0,        1,                -1.5,                 math.inf(T),
        -math.inf(T), math.nan(T), math.floatMin(T), math.floatTrueMin(T), math.floatMax(T),
        0.1,
    };
    if (i % 11 == i) return edges[i];
    if (i % 3 == 0) return @bitCast(rng.int(U));
    const scale = math.ldexp(
        @as(T, 1),
        rng.intRangeAtMost(i32, -26, 20) * @as(i32, if (i % 3 == 1) 1 else if (T == f16) 1 else 6),
    );
    return (@as(T, @floatFromInt(rng.int(i11))) + @as(T, @floatCast(rng.float(f64)))) * scale;
}

test "rust.code soft floats agree with the evaluator and with Zig" {
    if (native.callable.len == 0) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var random = std.Random.DefaultPrng.init(0x1602);
    var routines: soft.Routines = .{};
    for (std.enums.values(soft.Routine)) |routine| routines.put(routine, .{
        .id = 0,
        .how = try .foreign(@backingInt(routine)),
        .signature = try routine.type(ts, @fromBackingInt(1)),
    });
    inline for (native.callable) |target| {
        var bench: Bench = .{ .a = a, .ts = ts, .routines = routines, .rng = random.random() };
        inline for (.{ f16, f128 }) |F| {
            inline for (.{ "add", "sub", "mul", "div", "rem" }) |op| try bench.check(target, op, F, F);
            inline for (.{ "eq", "ne", "lt", "le", "gt", "ge" }) |op| try bench.check(target, op, F, bool);
            try bench.check(target, "neg", F, F);
            inline for (all) |T| {
                try bench.check(target, "cast", F, T);
                if (T != f16 and T != f128) try bench.check(target, "cast", T, F);
            }
        }
        var unused = bench.used.complement();
        for ([_]soft.Routine{ .memcpy, .memmove, .memset }) |r| unused.remove(r);
        if (ssa.convention.of(target).half == .instruction) {
            for ([_]soft.Routine{ .__extendhfsf2, .__truncsfhf2, .__truncdfhf2 }) |r| unused.remove(r);
        }
        try t.expectEqual(0, unused.count());
    }
}
