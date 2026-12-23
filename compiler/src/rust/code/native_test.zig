//! Scalar graph text. Header is argument count, return type, arguments and
//! temporaries. Terminators delimit blocks, numbered from zero.
const std = @import("std");
const host = @import("builtin");
const g = @import("../flow/graph.zig");
const Origin = @import("../body/hir.zig").Origin;
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const jit = @import("../../codegen/jit.zig");
const lower = @import("lower.zig").lower;
const eval = @import("eval.zig").eval;
const A = std.mem.Allocator;
const t = std.testing;

const Words = struct {
    tokens: @TypeOf(std.mem.tokenizeScalar(u8, "", ' ')),

    fn init(line: []const u8) Words {
        return .{ .tokens = std.mem.tokenizeScalar(u8, line, ' ') };
    }
    fn next(self: *Words) ![]const u8 {
        return self.tokens.next() orelse error.MissingOperand;
    }
    fn number(self: *Words) !u32 {
        return std.fmt.parseInt(u32, try self.next(), 10);
    }
    fn block(self: *Words) !g.Block {
        return @fromBackingInt(try self.number());
    }
    fn copy(self: *Words, n: usize) !g.Operand {
        const id = try self.number();
        if (id >= n) return error.BadLocal;
        return .{ .copy = .of(@fromBackingInt(id)) };
    }
};

pub fn parse(arena: A, input: []const u8) !g.Body {
    const origin: Origin = .{ .token = @fromBackingInt(0), .place = .{ .buffer = @fromBackingInt(0), .node = .none } };
    var lines = std.mem.splitScalar(u8, input, ';');
    var head = Words.init(lines.next() orelse return error.NoHeader);
    const args = try head.number();
    var locals: std.ArrayList(g.LocalInfo) = .empty;
    while (head.tokens.next()) |word| {
        const p = std.meta.stringToEnum(ty.Prim, word) orelse return error.BadPrimitive;
        try locals.append(arena, .{ .ty = .prim(p), .mutable = true, .origin = origin });
    }
    const n = locals.items.len;
    if (n <= args) return error.MissingLocals;
    var blocks: std.ArrayList(g.BlockInfo) = .empty;
    var statements: std.ArrayList(g.Statement) = .empty;
    var targets: std.ArrayList(g.Target) = .empty;
    var start: u32 = 0;
    while (lines.next()) |line| {
        var words = Words.init(line);
        const first = try words.next();
        const term: g.Terminator = if (std.mem.eql(u8, first, "ret"))
            .return_
        else if (std.mem.eql(u8, first, "goto"))
            .{ .goto = try words.block() }
        else if (std.mem.eql(u8, first, "switch")) blk: {
            const value = try words.copy(n);
            const otherwise = try words.block();
            const offset: u32 = @intCast(targets.items.len);
            while (words.tokens.next()) |k| {
                try targets.append(arena, .{ .value = try std.fmt.parseInt(u128, k, 10), .block = try words.block() });
            }
            break :blk .{ .switch_int = .{
                .value = value,
                .ty = locals.items[@backingInt(value.copy.local)].ty,
                .targets = .{ .start = offset, .len = @intCast(targets.items.len - offset) },
                .otherwise = otherwise,
            } };
        } else {
            const id = try std.fmt.parseInt(u32, first, 10);
            if (id >= n) return error.BadLocal;
            const opname = try words.next();
            const value: g.Rvalue = if (std.mem.eql(u8, opname, "copy"))
                .{ .use = try words.copy(n) }
            else if (std.mem.eql(u8, opname, "cast"))
                .{ .cast = .{
                    .kind = .int_to_int,
                    .ty = locals.items[id].ty,
                    .value = try words.copy(n),
                } }
            else if (std.mem.eql(u8, opname, "neg") or std.mem.eql(u8, opname, "not"))
                .{ .unary = .{
                    .op = if (std.mem.eql(u8, opname, "neg")) .neg else .not,
                    .value = try words.copy(n),
                } }
            else
                .{ .binary = .{
                    .op = std.meta.stringToEnum(g.BinaryOp, opname) orelse return error.BadOperation,
                    .lhs = try words.copy(n),
                    .rhs = try words.copy(n),
                } };
            if (words.tokens.next() != null) return error.ExtraOperand;
            try statements.append(arena, .{ .assign = .{ .place = .of(@fromBackingInt(id)), .value = value } });
            continue;
        };
        if (words.tokens.next() != null) return error.ExtraOperand;
        try blocks.append(arena, .{
            .statements = .{ .start = start, .len = @intCast(statements.items.len - start) },
            .terminator = term,
            .origin = origin,
        });
        start = @intCast(statements.items.len);
    }
    if (blocks.items.len == 0 or start != statements.items.len) return error.MissingTerminator;
    for (blocks.items) |b| switch (b.terminator) {
        .goto => |dest| if (@backingInt(dest) >= blocks.items.len) return error.BadTarget,
        .switch_int => |sw| if (@backingInt(sw.otherwise.?) >= blocks.items.len) return error.BadTarget,
        .return_ => {},
        else => return error.GapTerminator,
    };
    for (targets.items) |dest| if (@backingInt(dest.block) >= blocks.items.len) return error.BadTarget;
    const origins = try arena.alloc(Origin, start);
    @memset(origins, origin);
    return .{
        .phase = .lowered,
        .owner = .fromRaw(0),
        .args = args,
        .locals = locals.items,
        .blocks = blocks.items,
        .statements = statements.items,
        .statement_origins = origins,
        .targets = targets.items,
        .operands = &.{},
        .projections = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
}

fn local(p: g.Place) !u32 {
    if (p.path.len != 0) return error.GapProjection;
    return @backingInt(p.local);
}

fn operand(op: g.Operand) !u32 {
    return switch (op) {
        .copy => |p| local(p),
        .move, .constant => error.GapOperand,
    };
}

pub fn dump(w: *std.Io.Writer, ts: ty.Types, body: *const g.Body) !void {
    if (body.phase != .lowered or body.spread) return error.GapBody;
    try w.print("{d}", .{body.args});
    for (body.locals) |info| {
        if (ts.tag(info.ty) != .prim) return error.GapType;
        try w.print(" {s}", .{@tagName(ts.get(info.ty).prim)});
    }
    for (body.blocks) |block| {
        if (block.cleanup) return error.GapCleanup;
        const r = block.statements;
        for (body.statements[r.start..][0..r.len]) |stmt| {
            if (stmt != .assign) return error.GapStatement;
            const dest = try local(stmt.assign.place);
            switch (stmt.assign.value) {
                .use => |v| try w.print("; {d} copy {d}", .{ dest, try operand(v) }),
                .cast => |c| {
                    if (c.kind != .int_to_int) return error.GapCast;
                    try w.print("; {d} cast {d}", .{ dest, try operand(c.value) });
                },
                .unary => |u| {
                    if (u.op == .ptr_metadata) return error.GapMetadata;
                    try w.print("; {d} {s} {d}", .{ dest, @tagName(u.op), try operand(u.value) });
                },
                .binary => |b| try w.print("; {d} {s} {d} {d}", .{ dest, @tagName(b.op), try operand(b.lhs), try operand(b.rhs) }),
                else => return error.GapRvalue,
            }
        }
        switch (block.terminator) {
            .return_ => try w.writeAll("; ret"),
            .goto => |dest| try w.print("; goto {d}", .{@backingInt(dest)}),
            .switch_int => |sw| {
                const other = sw.otherwise orelse return error.GapExhaustive;
                try w.print("; switch {d} {d}", .{ try operand(sw.value), @backingInt(other) });
                for (body.targets[sw.targets.start..][0..sw.targets.len]) |item| {
                    try w.print(" {d} {d}", .{ item.value, @backingInt(item.block) });
                }
            },
            else => return error.GapTerminator,
        }
    }
}

pub fn publish(a: A, module: *const ssa.Module) !jit.JitArena {
    return publishAbi(a, module, host_abi);
}

/// The targets whose code a test on this host can run and call. Zig has Apple's convention only on Apple systems.
pub const callable: []const Target = switch (host.cpu.arch) {
    .aarch64 => if (host.os.tag.isDarwin()) &.{ .apple_arm64, .aapcs64 } else &.{.aapcs64},
    .x86_64 => &.{ .sysv, .win64 },
    else => &.{},
};

/// Zig on ARM Darwin passes an f128 as two integers. LLVM, and so rustc, uses a vector register there too.
/// Zig's own x86-64 generator does not pass an f16 as C does. An f32 takes the same register, and its low bits are the f16.
pub fn Passed(comptime T: type) type {
    if (T == f16 and host.zig_backend == .stage2_x86_64) return f32;
    return if (T == f128 and jit.arm_host and host.os.tag.isDarwin()) @Vector(2, u64) else T;
}
/// Zig returns an f128 in xmm0 on Win64. LLVM, and so rustc, writes it where a hidden first argument points,
/// as both do for a record of its size.
pub fn Returned(comptime T: type, comptime target: Target) type {
    return if (T == f128 and target == .win64) extern struct { value: f128 } else Passed(T);
}
pub fn pass(x: anytype) Passed(@TypeOf(x)) {
    return as(Passed(@TypeOf(x)), x);
}
pub fn as(comptime T: type, x: anytype) T {
    const X = @TypeOf(x);
    comptime std.debug.assert(@sizeOf(T) == @sizeOf(X) or T == Passed(X) or X == Passed(T));
    var bytes: [@max(@sizeOf(T), @sizeOf(X))]u8 = @splat(0);
    bytes[0..@sizeOf(X)].* = std.mem.toBytes(x);
    return std.mem.bytesToValue(T, bytes[0..@sizeOf(T)]);
}

// `.c` is the host's convention, so it calls code built for any other target wrongly.
pub fn callerConvention(comptime target: Target) std.lang.CallingConvention {
    return switch (target) {
        .sysv => .{ .x86_64_sysv = .{} },
        .win64 => .{ .x86_64_win = .{} },
        .apple_arm64 => .{ .aarch64_aapcs_darwin = .{} },
        // Zig has no AAPCS call on Darwin. The two agree while every stack argument is 8 bytes wide.
        .aapcs64 => if (host.os.tag.isDarwin()) .c else .{ .aarch64_aapcs = .{} },
    };
}

pub fn publishAbi(a: A, module: *const ssa.Module, comptime abi: Target) !jit.JitArena {
    if (comptime jit.arm_host) {
        var image = try @import("../../codegen/aarch64.zig").compileForTest(a, module);
        defer image.deinit(a);
        return jit.JitArena.load(a, &image);
    }
    if (comptime host.cpu.arch == .x86_64) {
        var image = try @import("../../codegen/x86_64.zig").compileModule(a, module, if (abi == .win64) .native_windows else .native);
        defer image.deinit(a);
        return jit.JitArena.load(a, &image);
    }
    return error.SkipZigTest;
}

fn compare(ts: ty.Types, source: []const u8, division: bool) !void {
    errdefer std.debug.print("graph {s}\n", .{source});
    var storage = std.heap.ArenaAllocator.init(t.allocator);
    defer storage.deinit();
    const body = try parse(storage.allocator(), source);
    var buf: [512]u8 = undefined;
    var w = std.Io.Writer.fixed(&buf);
    try dump(&w, ts, &body);
    try t.expectEqualStrings(source, w.buffered());
    try runCases(ts, &body, division);
}

pub fn runCases(ts: ty.Types, body: *const g.Body, division: bool) !void {
    return runSome(ts, body, division, 2048);
}
/// Every pair of edge values, then `count` random pairs.
pub fn runSome(ts: ty.Types, body: *const g.Body, division: bool, count: usize) !void {
    var module: ssa.Module = .{};
    defer module.deinit(t.allocator);
    try module.functions.ensureUnusedCapacity(t.allocator, 1);
    const id = try module.addFunction(t.allocator, try lower(t.allocator, ts, body));
    var code = try publish(t.allocator, &module);
    defer code.deinit();
    var guard = code.installCrashBacktrace();
    defer guard.deinit();
    const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, id);
    var scratch = std.heap.ArenaAllocator.init(t.allocator);
    defer scratch.deinit();
    var prng = std.Random.DefaultPrng.init(923485);
    const rng = prng.random();
    const width = 8 * @import("../layout/mod.zig").primitive(ts.get(body.locals[1].ty).prim).size;
    const mask = @as(u64, std.math.maxInt(u64)) >> @as(u6, @intCast(64 - width));
    const high = @as(u64, 1) << @intCast(width - 1);
    const edges = [_]u64{ 0, 1, 2, 63, 64, 65, high, high - 1, mask };
    const boundary = edges.len * edges.len;
    for (0..boundary + count) |i| {
        defer _ = scratch.reset(.retain_capacity);
        const x = if (i < boundary) edges[i / edges.len] else rng.int(u64);
        var y = if (i < boundary) edges[i % edges.len] else rng.int(u64);
        if (division and (y & mask == 0 or (x & mask == high and y & mask == mask))) y = 1;
        errdefer std.debug.print("inputs {x}, {x}\n", .{ x, y });
        const expected = try eval(scratch.allocator(), ts, body, &.{ x, y });
        const actual = run(x, y);
        if (@import("scalar_eval.zig").Float.of(body.locals[0].ty)) |ft| {
            if (ft.isNan(expected) and ft.isNan(actual)) continue;
        }
        try t.expectEqual(expected, @as(u128, actual));
    }
}

test "rust.code lowered scalar graphs agree with native code" {
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    for ([_][]const u8{ "u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64" }) |kind| {
        for (std.enums.values(g.BinaryOp)) |op| {
            const out = switch (op) {
                .cmp, .offset => continue,
                .eq, .ne, .lt, .le, .gt, .ge => "bool",
                .shl, .shr, .add, .sub, .mul, .div, .rem, .bit_and, .bit_xor, .bit_or => kind,
            };
            var buf: [128]u8 = undefined;
            const text = try std.fmt.bufPrint(&buf, "2 {s} {s} {s}; 0 {s} 1 2; ret", .{ out, kind, kind, @tagName(op) });
            try compare(ts, text, op == .div or op == .rem);
        }
    }
    for ([_][]const u8{ "i", "u" }) |sign| {
        for ([_][]const u8{ "add", "sub", "mul", "shl", "shr", "bit_xor", "bit_or", "bit_and" }) |op| {
            var buf: [180]u8 = undefined;
            const text = try std.fmt.bufPrint(&buf, "2 u64 {s}64 {s}64 {s}128 {s}128; 3 cast 1; 4 cast 2; 3 {s} 3 4; 3 shr 3 2; 0 cast 3; ret", .{ sign, sign, sign, sign, op });
            try compare(ts, text, false);
        }
    }
    for ([_][]const u8{
        "2 i64 i64 i64 i8; 3 cast 1; 0 cast 3; ret",
        "2 u64 u64 u64 u16; 3 cast 1; 0 cast 3; ret",
        "2 i64 i64 i64 i32; 3 cast 1; 0 cast 3; ret",
        "2 i64 i64 i64; 0 neg 1; ret",
        "2 u64 u64 u64; 0 not 1; ret",
    }) |source| try compare(ts, source, false);
    try compare(ts, "2 u64 u64 u64 bool; 3 lt 1 2; switch 3 2 0 1; 0 copy 1; goto 3; 0 copy 2; goto 3; ret", false);
    try compare(ts, "2 u64 u64 u64 u64; 3 mul 1 2; 3 add 3 1; 0 bit_xor 3 2; ret", false);
}

test "rust.code graph text faults and lowering refusals" {
    var storage = std.heap.ArenaAllocator.init(t.allocator);
    defer storage.deinit();
    const a = storage.allocator();
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const Case = struct { source: []const u8, fault: anyerror };
    for ([_]Case{
        .{ .source = "1 u64", .fault = error.MissingLocals },
        .{ .source = "0 u64; goto 1", .fault = error.BadTarget },
        .{ .source = "1 u64 u64; switch 1 0 1 2", .fault = error.BadTarget },
        .{ .source = "1 u64 u64; 0 copy 2; ret", .fault = error.BadLocal },
        .{ .source = "1 u64 u64; 0 copy 1", .fault = error.MissingTerminator },
        .{ .source = "1 u64 u64; 0 mul 1; ret", .fault = error.MissingOperand },
        .{ .source = "1 u64 u64; ret 1", .fault = error.ExtraOperand },
    }) |c| try t.expectError(c.fault, parse(a, c.source));
    for ([_]Case{
        .{ .source = "2 f128 f128 f128; 0 add 1 2; ret", .fault = error.GapFloatRoutine },
    }) |c| {
        const body = try parse(a, c.source);
        try t.expectError(c.fault, lower(t.allocator, ts, &body));
    }
    var early = try parse(a, "1 u64 u64; 0 copy 1; ret");
    for ([_]g.Phase{ .built, .checked }) |phase| {
        early.phase = phase;
        try t.expectError(error.GraphNotLowered, lower(t.allocator, ts, &early));
        var buf: [64]u8 = undefined;
        var w = std.Io.Writer.fixed(&buf);
        try t.expectError(error.GapBody, dump(&w, ts, &early));
    }
}

test "rust.code checked integer overflow flags agree with native code" {
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]ty.Prim{ .u8, .i8, .u16, .i16, .u32, .i32, .u64, .i64 }) |p| {
        const int = ty.Ty.prim(p);
        const pair = try ts.make(.{ .tuple = .{ .elems = try ts.list(&.{ .of(.ty, int), .of(.ty, .bool) }) } });
        var body = try parse(a, "2 bool u64 u64 u64; 3 add 1 2; 0 copy 3; ret");
        const locals = try a.dupe(g.LocalInfo, body.locals);
        locals[1].ty = int;
        locals[2].ty = int;
        locals[3].ty = pair;
        body.locals = locals;
        const statements = try a.dupe(g.Statement, body.statements);
        body.statements = statements;
        body.projections = &.{.{ .field = .{ .index = 1, .ty = .bool } }};
        statements[1].assign.value.use.copy.path.len = 1;
        for ([_]g.BinaryOp{ .add, .sub, .mul, .shl, .shr }) |op| {
            errdefer std.debug.print("checked {s} {s}\n", .{ @tagName(p), @tagName(op) });
            statements[0].assign.value = .{ .checked = .{ .op = op, .lhs = .{ .copy = .of(@fromBackingInt(1)) }, .rhs = .{ .copy = .of(@fromBackingInt(2)) } } };
            try runCases(ts, &body, false);
        }
    }
}

test "rust.code direct calls pass word tails and return both limbs" {
    const api = @import("lower.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const item = try ts.make(.{ .fn_def = .{ .def = .fromRaw(1), .args = .no_args } });
    const word = ty.Ty.prim(.u64);
    for ([_]u32{ 1, 6, 7, 8, 9, 30, 31, 32, 33, 97 }) |count| {
        var caller = try parse(a, "2 u128 u64 u64; goto 1; ret");
        const origin = caller.locals[0].origin;
        var callee = try parse(a, "1 u128 u64; ret");
        const locals = try a.alloc(g.LocalInfo, count + 1);
        locals[0] = caller.locals[0];
        @memset(locals[1..], caller.locals[1]);
        callee.locals = locals;
        callee.args = count;
        const args = try a.alloc(g.Operand, count);
        const statements = try a.alloc(g.Statement, count + 1);
        const origins = try a.alloc(Origin, count + 1);
        @memset(origins, origin);
        const types = try a.alloc(ty.Arg, count + 1);
        @memset(types[0..count], .of(.ty, word));
        types[count] = .of(.ty, locals[0].ty);
        const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(types), .abi = .empty, .flags = .{} } });
        const first: g.Place = .of(@fromBackingInt(1));
        for (args, 0..) |*arg, i| {
            arg.* = .{ .copy = .of(@fromBackingInt(@as(u32, @intCast(i % 2)) + 1)) };
            if (i == 0) continue;
            statements[i - 1] = .{ .assign = .{ .place = first, .value = .{ .binary = .{ .op = .add, .lhs = .{ .copy = first }, .rhs = .{ .copy = .of(@fromBackingInt(@as(u32, @intCast(i)) + 1)) } } } } };
        }
        statements[count - 1] = .{ .assign = .{ .place = .of(.ret), .value = .{ .cast = .{ .kind = .int_to_int, .value = .{ .copy = first }, .ty = locals[0].ty } } } };
        statements[count] = .{ .assign = .{ .place = .of(.ret), .value = .{ .binary = .{ .op = .mul, .lhs = .{ .copy = .of(.ret) }, .rhs = .{ .copy = .of(.ret) } } } } };
        callee.statements = statements;
        callee.statement_origins = origins;
        callee.blocks = &.{.{ .origin = origin, .statements = .{ .len = count + 1 }, .terminator = .return_ }};
        caller.operands = args;
        caller.blocks = &.{ .{ .origin = origin, .statements = .{}, .terminator = .{ .call = .{
            .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } },
            .args = .{ .len = count },
            .dest = .of(.ret),
            .target = @fromBackingInt(1),
            .unwind = .unreachable_,
        } } }, caller.blocks[1] };
        var module: ssa.Module = .{};
        const id = try module.addFunction(a, try lower(a, ts, &callee));
        var map: api.calls.Instances = .{};
        try map.put(a, item, .{ .id = id, .signature = try .ofSig(ts, sig) });
        var native_caller = caller;
        if (count == 33) {
            try @import("dispatch.zig").throughTemporary(a, ts, &native_caller, item, sig);
        }
        const entry = try module.addFunction(a, try api.lowerWith(a, ts, &native_caller, .{ .instances = &map }));
        for (module.functions.items) |*f| try @import("../../ir/opt/validate.zig").validateFunc(a, f, &module);
        var code = try publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (u64, u64) callconv(.c) u128, entry);
        var bodies: api.evaluator.Bodies = .{};
        try bodies.put(a, item, &callee);
        var scratch = std.heap.ArenaAllocator.init(t.allocator);
        defer scratch.deinit();
        try t.expectError(error.EvalLimit, api.evaluator.evalProgram(a, ts, &caller, &.{ 1, 2 }, &bodies, 0));
        if (count == 1) {
            var repeated = caller;
            var blocks: [10]g.BlockInfo = @splat(caller.blocks[0]);
            for (blocks[0..9], 1..) |*block, next| block.terminator.call.target = @fromBackingInt(@as(u32, @intCast(next)));
            blocks[9] = caller.blocks[1];
            repeated.blocks = &blocks;
            try t.expectError(error.EvalLimit, api.evaluator.evalProgram(a, ts, &repeated, &.{ 3, 4 }, &bodies, 1));
            try t.expectEqual(@as(u128, 9), try api.evaluator.evalProgram(a, ts, &repeated, &.{ 3, 4 }, &bodies, 2));
            blocks[8].terminator.call.target = .entry;
            try t.expectError(error.EvalLimit, api.evaluator.evalProgram(a, ts, &repeated, &.{ 3, 4 }, &bodies, 2));
        }
        var prng = std.Random.DefaultPrng.init(count);
        const rng = prng.random();
        for (0..2048) |_| {
            const x = rng.int(u64);
            const y = rng.int(u64);
            const result = run(x, y);
            const sum: u128 = x *% ((count + 1) / 2) +% y *% (count / 2);
            defer _ = scratch.reset(.retain_capacity);
            const expected = try api.evaluator.evalProgram(scratch.allocator(), ts, &native_caller, &.{ x, y }, &bodies, count + 4 + @as(u32, @intCast(native_caller.statements.len)));
            try t.expectEqual(sum * sum, expected);
            try t.expectEqual(expected, result);
        }
    }
}

const Target = @import("lower.zig").calls.Target;
const host_abi: Target = @import("abi.zig").convention.host orelse .sysv;

// The external oracle links zig cc callees into a separate test root.
// Keep the generated C, symbol table and object out of the normal build.
pub fn checkC(comptime convention: Target, ts: ty.Types, target: usize, kinds: []const ty.Prim, seed: u64) !void {
    const api = @import("lower.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var caller = try parse(a, "3 u64 u64 u64 u64; goto 1; ret");
    const locals = try a.alloc(g.LocalInfo, 4 + kinds.len);
    @memcpy(locals[0..4], caller.locals);
    caller.locals = locals;
    const types = try a.alloc(ty.Arg, kinds.len + 1);
    const operands = try a.alloc(g.Operand, kinds.len);
    const stmts = try a.alloc(g.Statement, kinds.len);
    const origins = try a.alloc(Origin, kinds.len);
    @memset(origins, locals[0].origin);
    for (kinds, 0..) |kind, i| {
        const term = ty.Ty.prim(kind);
        const int = try api.Integer.of(ts, term);
        const place = g.Place.of(@fromBackingInt(@as(u32, @intCast(i)) + 4));
        locals[4 + i] = .{ .ty = term, .origin = origins[i], .mutable = true };
        types[i] = .of(.ty, term);
        operands[i] = .{ .copy = place };
        stmts[i] = .{ .assign = .{ .place = place, .value = .{ .cast = .{ .kind = .int_to_int, .value = .{ .copy = .of(@fromBackingInt(@as(u32, if (int.signed) 2 else 3))) }, .ty = term } } } };
    }
    caller.statements = stmts;
    caller.statement_origins = origins;
    types[kinds.len] = .of(.ty, .prim(.u64));
    const abi: @import("../ids.zig").Symbol = @fromBackingInt(1);
    const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(types), .flags = .{}, .abi = abi } });
    locals[1].ty = try ts.make(.{ .fn_ptr = .{ .regions = 0, .sig = sig } });
    locals[2].ty = .prim(.i64);
    caller.operands = operands;
    const blocks = try a.dupe(g.BlockInfo, caller.blocks);
    caller.blocks = blocks;
    blocks[0].statements.len = @intCast(stmts.len);
    blocks[0].terminator = .{ .call = .{
        .callee = .{ .copy = .of(@fromBackingInt(1)) },
        .args = .{ .len = @intCast(kinds.len) },
        .dest = .of(.ret),
        .target = @fromBackingInt(1),
        .unwind = .unreachable_,
    } };
    try t.expectError(error.GapAbi, lower(a, ts, &caller));
    var module: ssa.Module = .{};
    const id = try module.addFunction(a, try api.lowerWith(a, ts, &caller, .{ .c_abi = .only(abi, "C"), .target = convention }));
    var code = try publishAbi(a, &module, convention);
    defer code.deinit();
    const run = try code.getFn(*const fn (usize, u64, u64) callconv(callerConvention(convention)) u64, id);
    var prng = std.Random.DefaultPrng.init(seed);
    const rng = prng.random();
    for (0..2048) |_| {
        const x = rng.int(u64);
        const y = rng.int(u64);
        var expected: u64 = 1;
        for (kinds) |kind| {
            const word: u64 = switch (kind) {
                .i8 => @bitCast(@as(i64, @as(i8, @truncate(@as(i64, @bitCast(x)))))),
                .i16 => @bitCast(@as(i64, @as(i16, @truncate(@as(i64, @bitCast(x)))))),
                .i32 => @bitCast(@as(i64, @as(i32, @truncate(@as(i64, @bitCast(x)))))),
                .i64 => x,
                .u8 => y & 255,
                .u16 => y & 65535,
                .u32 => y & 0xffffffff,
                .u64 => y,
                else => return error.BadOracleType,
            };
            expected = expected *% 31 +% word;
        }
        try t.expectEqual(expected, run(target, x, y));
    }
}

fn cWords(a: i64, b: u64, c: i64, d: u64, e: u64, f: i64, h: u64, i: u64, j: i64, k: u64) callconv(.c) u64 {
    var value: u64 = 1;
    for ([_]u64{ @bitCast(a), b, @bitCast(c), d, e, @bitCast(f), h, i, @bitCast(j), k }) |word| value = value *% 31 +% word;
    return value;
}

test "rust.code indirect C word calls cross the register boundary" {
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const api = @import("lower.zig");
    const ts: ty.Types = .{ .global = global };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const body = try parse(a, "12 i16 u64 u64 u64 u64 u64 u64 u64 u64 i8 u8 i16 i32 i16 i16; 0 cast 9; 13 cast 10; 0 add 0 13; 0 add 0 11; 14 cast 12; 0 add 0 14; ret");
    try t.expectError(error.GapCTarget, api.lowerWith(a, ts, &body, .{ .export_c = .sysv }));
    var module: ssa.Module = .{};
    const id = try module.addFunction(a, try api.lowerWith(a, ts, &body, .{ .export_c = host_abi, .target = host_abi }));
    var image = try publish(a, &module);
    defer image.deinit();
    const run = try image.getFn(*const fn (u64, u64, u64, u64, u64, u64, u64, u64, i8, u8, i16, i32) callconv(.c) i16, id);
    var prng = std.Random.DefaultPrng.init(32);
    const rng = prng.random();
    for (0..2048) |_| {
        const x = rng.int(i8);
        const y = rng.int(u8);
        const z = rng.int(i16);
        const w = rng.int(i32);
        try t.expectEqual(@as(i16, x) +% y +% z +% @as(i16, @truncate(w)), run(0, 1, 2, 3, 4, 5, 6, 7, x, y, z, w));
    }
    try checkC(host_abi, .{ .global = global }, @intFromPtr(&cWords), &.{ .i64, .u64, .i64, .u64, .u64, .i64, .u64, .u64, .i64, .u64 }, 9834);
}

test "rust.code native float casts agree with the evaluator" {
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]ty.Prim{ .f32, .f64 }) |float| {
        for ([_]g.BinaryOp{ .add, .sub, .mul, .div, .rem, .eq, .ne, .lt, .le, .gt, .ge }) |op| {
            const out = switch (op) {
                .add, .sub, .mul, .div, .rem => float,
                else => ty.Prim.bool,
            };
            const source = try std.fmt.allocPrint(a, "2 {s} {s} {s}; 0 {s} 1 2; ret", .{ @tagName(out), @tagName(float), @tagName(float), @tagName(op) });
            errdefer std.debug.print("{s}\n", .{source});
            const graph = try parse(a, source);
            try runCases(ts, &graph, false);
        }
        for ([_]ty.Prim{ .i8, .u8, .i16, .u16, .i32, .u32, .i64, .u64, .f32, .f64 }) |other| {
            for ([_]bool{ true, false }) |to_float| {
                const src = if (to_float) other else float;
                const dst = if (to_float) float else other;
                if (src == dst or (float == .f64 and other == .f32)) continue;
                var body = try parse(a, "2 u64 u64 u64; 0 cast 1; ret");
                const locals = try a.dupe(g.LocalInfo, body.locals);
                locals[0].ty = .prim(dst);
                locals[1].ty = .prim(src);
                body.locals = locals;
                const stmt = try a.dupe(g.Statement, body.statements);
                stmt[0].assign.value.cast.ty = locals[0].ty;
                stmt[0].assign.value.cast.kind = if (other == .f32 or other == .f64) .float_to_float else if (to_float) .int_to_float else .float_to_int;
                body.statements = stmt;
                errdefer std.debug.print("{s} -> {s}\n", .{ @tagName(src), @tagName(dst) });
                try runCases(ts, &body, false);
            }
        }
    }
}

test {
    _ = @import("dispatch.zig");
}

test {
    _ = @import("intrinsics_test.zig");
    _ = @import("location_test.zig");
    _ = @import("atomic_test.zig");
    _ = @import("constants.zig");
    _ = @import("records.zig");
    _ = @import("../../codegen/macho.zig");
}

test "rust.code literal shift amounts stay immediate across integer widths" {
    const Integer = @import("lower.zig").Integer;
    var b = try ssa.SsaBuilder.init(t.allocator, "shift", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const variable = try b.param(0);
    for ([_]u8{ 1, 7, 8, 16, 31, 32, 63, 64, 128 }) |bits| {
        for ([_]bool{ false, true }) |signed| {
            const int = Integer{ .bits = bits, .signed = signed };
            try t.expectEqual(null, b.constantOf(try int.amount(&b, variable)));
            for ([_]u64{ 0, bits - 1, bits, @as(u64, bits) + 1, std.math.maxInt(u64) }) |by| {
                const n = try b.constU64(by);
                const k = try int.amount(&b, n);
                try t.expectEqual(by % bits, b.constantOf(k).?);
                try t.expectEqual(by, b.constantOf(n).?);
            }
        }
    }
}
