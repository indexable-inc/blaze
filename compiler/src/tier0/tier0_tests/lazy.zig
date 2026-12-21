const std = @import("std");
const builtin = @import("builtin");
const allocator = std.testing.allocator;
const io = std.testing.io;
const expect = std.testing.expect;
const equal = std.testing.expectEqual;
const Clock = std.Io.Clock.awake;

const ir_ssa = @import("../../ir/ssa/mod.zig");
test "lazy native run promotes indirect recursive calls once and leaves untaken branch cold" {
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.SkipZigTest;
    const ssa = @import("../../ir/ssa/mod.zig");
    const jit = @import("../../codegen/jit.zig");
    const aarch64 = @import("../../codegen/aarch64.zig");
    var module: ssa.Module = .{};
    defer module.deinit(allocator);

    const triangular = module.functions.items.len;
    {
        var b = try ssa.SsaBuilder.init(allocator, "triangular", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const n = try b.param(0);
        const recurse = try b.createBlock();
        const base = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ne, n, try b.constU64(0)), recurse, base);
        try b.sealBlock(base);
        b.switchToBlock(base);
        try b.ret(n);
        try b.sealBlock(recurse);
        b.switchToBlock(recurse);
        const prev = try b.sub(n, try b.constU64(1));
        try b.ret(try b.add(n, try b.call(@intCast(triangular), .u64, &.{prev})));
        _ = try module.addFunction(allocator, try b.finish());
    }
    const cold = blk: {
        var b = try ssa.SsaBuilder.init(allocator, "cold", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        try b.ret(try b.constU64(99));
        break :blk try module.addFunction(allocator, try b.finish());
    };
    const entry = blk: {
        var b = try ssa.SsaBuilder.init(allocator, "entry", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const empty = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const input = try b.param(0);
        try b.writeVar(0, 0, input);
        try b.writeVar(1, 0, zero);
        try b.branch(try b.cmp(.cmp_ne, input, zero), head, empty);
        try b.sealBlock(empty);
        b.switchToBlock(empty);
        try b.ret(try b.call(cold, .u64, &.{input}));
        b.switchToBlock(head);
        const n = try b.readVar(0, head);
        const total = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ne, n, zero), body, done);
        try b.sealBlock(body);
        b.switchToBlock(body);
        const term = try b.callIndirect(try b.fnPtr(@intCast(triangular)), .u64, &.{n});
        try b.writeVar(0, body, try b.sub(n, one));
        try b.writeVar(1, body, try b.add(total, term));
        try b.jump(head);
        try b.sealBlock(head);
        try b.sealBlock(done);
        b.switchToBlock(done);
        try b.ret(total);
        break :blk try module.addFunction(allocator, try b.finish());
    };

    var eager = try aarch64.compileModule(allocator, &module, .native);
    defer eager.deinit(allocator);
    var reference = try jit.JitArena.loadNamed(allocator, &eager, &module);
    defer reference.deinit();
    var lazy: jit.Lazy = undefined;
    var image = try lazy.prepare(allocator, &module);
    defer image.deinit(allocator);
    defer lazy.deinit();
    var arena = try lazy.load(allocator, &image);
    defer arena.deinit();
    try lazy.promote(entry);
    try equal(@as(usize, 1), lazy.count);
    for ([_]u64{ 5, 7, 1 }) |input| {
        const expected = try reference.call1(entry, input);
        try equal(input * (input + 1) * (input + 2) / 6, expected);
        try equal(expected, try arena.call1(entry, input));
        try equal(@as(usize, 2), lazy.count);
    }
    try equal(@as(u64, 99), try arena.call1(entry, 0));
    try equal(@as(usize, 3), lazy.count);
}

test "lazy native run CLI executes loop, indirect calls and recursion" {
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.SkipZigTest;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data =
        \\fn inc(x: i64) -> i64 { x + 1 }
        \\fn apply(f: fn(i64) -> i64, x: i64) -> i64 { f(x) }
        \\fn fact(x: i64) -> i64 { if x < 2 { 1 } else { x * fact(x - 1) } }
        \\fn cold(x: i64) -> i64 { x + 17 }
        \\fn main() -> i64 {
        \\    let mut x = 0i64;
        \\    while x < 5 { x = apply(inc, x); }
        \\    if x > 5 { return cold(x); }
        \\    fact(x)
        \\}
    });
    const path = try tmp.dir.realPathFileAlloc(io, "main.rs", allocator);
    defer allocator.free(path);
    const res = try std.process.run(allocator, io, .{
        .argv = &.{ "zig-out/bin/blaze", "run", "--no-cache", "--stats", path },
        .timeout = .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(5) } },
    });
    defer allocator.free(res.stdout);
    defer allocator.free(res.stderr);
    errdefer std.debug.print("{s}{s}", .{ res.stdout, res.stderr });
    try expect(res.term == .exited and res.term.exited == 120);
    try expect(std.mem.indexOf(u8, res.stderr, "result=120 ") != null);
}

const X86 = @import("../../codegen/jit.zig").X86;

test "x86_64 JIT trampoline loads the full target into rax and jumps" {
    var code: [12]u8 = undefined;
    try X86.trampoline(&code, 0xfedc_ba98_7654_3210);
    try std.testing.expectEqualSlices(u8, &.{ 0x48, 0xb8, 0x10, 0x32, 0x54, 0x76, 0x98, 0xba, 0xdc, 0xfe, 0xff, 0xe0 }, &code);
}

test "x86_64 JIT call and jump use signed rel32 from the next instruction" {
    const next = 0x1_0000_0000;
    for ([_]u8{ 0xe8, 0xe9 }) |opcode| {
        var code = [_]u8{ opcode, 0, 0, 0, 0 };
        try X86.patchBranch(&code, next - 5, next + 0x7fff_ffff);
        try std.testing.expectEqualSlices(u8, &.{ opcode, 0xff, 0xff, 0xff, 0x7f }, &code);
        try X86.patchBranch(&code, next - 5, next - 0x8000_0000);
        try std.testing.expectEqualSlices(u8, &.{ opcode, 0, 0, 0, 0x80 }, &code);
        const before = code;
        try std.testing.expectError(error.OutOfRange, X86.patchBranch(&code, next - 5, next + 0x8000_0000));
        try std.testing.expectError(error.OutOfRange, X86.patchBranch(&code, next - 5, next - 0x8000_0001));
        try std.testing.expectEqualSlices(u8, &before, &code);
    }
}

test "x86_64 JIT address patches preserve movabs and RIP-relative lea registers" {
    var absolute = [_]u8{ 0x49, 0xbb, 0, 0, 0, 0, 0, 0, 0, 0 };
    try X86.patchAddress(&absolute, 0x1000, 0x0123_4567_89ab_cdef);
    try std.testing.expectEqualSlices(u8, &.{ 0x49, 0xbb, 0xef, 0xcd, 0xab, 0x89, 0x67, 0x45, 0x23, 0x01 }, &absolute);

    var relative = [_]u8{ 0x4c, 0x8d, 0x15, 0, 0, 0, 0 };
    try X86.patchAddress(&relative, 0x1000, 0xfff);
    try std.testing.expectEqualSlices(u8, &.{ 0x4c, 0x8d, 0x15, 0xf8, 0xff, 0xff, 0xff }, &relative);
    try std.testing.expectError(error.OutOfRange, X86.patchAddress(&relative, 0x1000, 0x8000_1007));
}

test "x86_64 JIT publishes a relocated entry and calls it" {
    if (builtin.cpu.arch != .x86_64) return error.SkipZigTest;
    const jit = @import("../../codegen/jit.zig");
    var image: @import("../../codegen/x86_64.zig").CompiledModule = .{ .code_len = 18 };
    defer image.deinit(allocator);
    try image.fn_byte_offsets.append(allocator, 0);
    try image.bytes.appendNTimes(allocator, 0, 12);
    try image.bytes.appendSlice(allocator, &.{ 0xb8, 42, 0, 0, 0, 0xc3 });
    var arena = try jit.JitArena.loadX86(allocator, &image, &.{.{ .offset = 0, .kind = .trampoline, .target = .{ .image = 12 } }});
    defer arena.deinit();
    try equal(42, try arena.call0(0));
}

test "lazy native run lowers only taken functions from source through recursive and indirect calls" {
    const jit = @import("../../codegen/jit.zig");
    if (!jit.Lazy.supported_host) return error.SkipZigTest;
    const lower = @import("../../sema/lower.zig");
    const Demand = @import("../demand.zig").Demand;
    const gpa = std.heap.smp_allocator;
    var source = std.Io.Writer.Allocating.init(gpa);
    defer source.deinit();
    const cold = 128;
    for (0..cold) |i| try source.writer.print("fn cold{d}() -> i64 {{ {d} }}\n", .{ i, i });
    try source.writer.writeAll(
        \\fn inc(x: i64) -> i64 { x + 1 }
        \\fn apply(f: fn(i64) -> i64, x: i64) -> i64 { f(x) }
        \\fn fact(x: i64) -> i64 { if x < 2 { 1 } else { x * fact(x - 1) } }
        \\fn middle(x: i64) -> i64 { fact(x) }
        \\fn outer(x: i64) -> i64 { middle(x) }
        \\fn main() -> i64 {
        \\    let mut x = 0i64;
        \\    while x < 5 { x = apply(inc, x); }
        \\    if x > 5 {
    );
    for (0..cold) |i| try source.writer.print("x = x + cold{d}();\n", .{i});
    try source.writer.writeAll("} outer(x) }");

    var ws = try lower.workspace.Workspace.loadFromSourceWithOptions(gpa, io, "lazy", source.written(), .{});
    defer ws.deinit(gpa);
    var res = try lower.resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try lower.typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    const opts = lower.LowerOptions{ .emit_macho_entry = false };
    var eager = try lower.lowerWorkspace(gpa, &ws, &res, &tc, opts);
    defer eager.deinit(gpa);
    var native = try @import("../../codegen/aarch64.zig").compileModule(gpa, &eager.module, .native);
    defer native.deinit(gpa);
    var reference = try jit.JitArena.loadNamed(gpa, &native, &eager.module);
    defer reference.deinit();
    const expected = try reference.call0(eager.main_fn.?);
    try equal(@as(u64, 120), expected);

    var state: Demand = .{ .ws = &ws, .res = res, .tc = &tc, .opts = opts };
    defer state.deinit(gpa);
    var out = try state.start(gpa);
    defer out.deinit(gpa);
    var lazy: jit.Lazy = undefined;
    var image = try lazy.prepare(gpa, &out.module);
    defer image.deinit(gpa);
    defer lazy.deinit();
    state.attach(&lazy, &out);
    var arena = try lazy.load(gpa, &image);
    defer arena.deinit();
    const main = out.main_fn.?;
    try lazy.promote(main);
    try equal(1, state.lowered_fn_count);
    try expect(out.work_queue.items.len >= cold + 1);
    for (0..2) |_| {
        try equal(expected, try arena.call0(main));
        try equal(6, state.lowered_fn_count);
        try equal(6, lazy.count);
        try equal(eager.work_queue.items.len, out.work_queue.items.len);
        var unlowered: usize = 0;
        for (out.work_queue.items) |id| {
            if (out.module.functions.items[id].blocks.items.len == 0) unlowered += 1;
        }
        try equal(cold, unlowered);
    }
}

const LazyEngine = @import("../demand.zig").LazyJitEngine;
const lazy_main = 499;
const lazy_result = 12_345_678 + 1 + 2 + 3 + 4;

/// main -> 400 -> 300 -> 200 -> 100 -> 0. The leaf folds x0..x7 as
/// decimal digits so a register permutation changes the answer too.
fn lazyModule(a: std.mem.Allocator) !ir_ssa.Module {
    var module: ir_ssa.Module = .{};
    errdefer module.deinit(a);
    const params: [8]ir_ssa.IrType = @splat(.u64);
    for (0..lazy_main + 1) |id| {
        const main = id == lazy_main;
        var b = try ir_ssa.SsaBuilder.init(a, if (main) "main" else "digits", if (main) &.{} else &params, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        var args: [8]ir_ssa.ValueId = undefined;
        for (&args, 0..) |*arg, i| arg.* = if (main) try b.constU64(i + 1) else try b.param(@intCast(i));
        if (main) {
            try b.ret(try b.call(400, .u64, &args));
        } else if (id != 0 and id % 100 == 0) {
            const result = try b.call(@intCast(id - 100), .u64, &args);
            try b.ret(try b.add(result, try b.constU64(id / 100)));
        } else {
            const ten = try b.constU64(10);
            var value = args[0];
            for (args[1..]) |arg| value = try b.add(try b.mul(value, ten), arg);
            try b.ret(value);
        }
        _ = try module.addFunction(a, try b.finish());
    }
    return module;
}

test "lazy slot preserves eight arguments and patches only five callees out of 499" {
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.SkipZigTest;
    var module = try lazyModule(allocator);
    defer module.deinit(allocator);
    var engine: LazyEngine = undefined;
    try engine.init(allocator, &module, lazy_main);
    defer engine.deinit();
    try equal(1, engine.backend.count);
    var addresses: [500]usize = undefined;
    @memcpy(&addresses, engine.table.slots[0..500]);
    try equal(lazy_result, try engine.call(0));
    try equal(6, engine.backend.count);
    for (addresses, engine.table.slots[0..500], 0..) |before, after, i| {
        try expect(before != 0);
        try equal(i % 100 == 0, before != after);
    }
    @memcpy(&addresses, engine.table.slots[0..500]);
    try equal(lazy_result, try engine.call(0));
    try equal(6, engine.backend.count);
    try std.testing.expectEqualSlices(usize, &addresses, engine.table.slots[0..500]);
}

test "lazy slot cold SSA to exit vs eager compile and execute 500 functions" {
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.SkipZigTest;
    const a = std.heap.smp_allocator;
    var module = try lazyModule(a);
    defer module.deinit(a);
    var engine: LazyEngine = undefined;
    const start = Clock.now(io);
    try engine.init(a, &module, lazy_main);
    defer engine.deinit();
    const result = try engine.call(0);
    const middle = Clock.now(io);
    var eager = try @import("../../codegen/aarch64.zig").compileModule(a, &engine.module, .native);
    defer eager.deinit(a);
    var arena = try @import("../../codegen/jit.zig").JitArena.loadNamed(a, &eager, &engine.module);
    defer arena.deinit();
    const reference = try arena.call0(lazy_main);
    const end = Clock.now(io);
    try equal(lazy_result, reference);
    try equal(reference, result);
    try equal(6, engine.backend.count);
    const lazy_ns: f64 = @floatFromInt(start.durationTo(middle).nanoseconds);
    const eager_ns: f64 = @floatFromInt(middle.durationTo(end).nanoseconds);
    std.debug.print("\n[lazy slot] mode={s} lazy_compiled=6/500 lazy_ms={d:.3} eager_ms={d:.3} speedup={d:.2}x\n", .{ @tagName(builtin.mode), lazy_ns / 1e6, eager_ns / 1e6, eager_ns / lazy_ns });
    if (builtin.mode == .fast) {
        try expect(lazy_ns < 5e6);
        try expect(eager_ns >= lazy_ns * 5);
    }
}

test "lazy slot reuses 40 of 5000 functions and resolves a sparse chain through slot 4999" {
    if (!@import("../../codegen/jit.zig").Lazy.supported_host) return error.SkipZigTest;
    const a = std.heap.smp_allocator;
    var module: ir_ssa.Module = .{};
    defer module.deinit(a);
    for (0..5000) |id| {
        var b = try ir_ssa.SsaBuilder.init(a, "add", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const delta: u64 = switch (id) {
            100 => 1,
            4999 => 0x1234_5678_9abc_def0,
            2500 => 3,
            else => id + 1,
        };
        const sum_arg = try b.add(try b.param(0), try b.constU64(delta));
        const next: ?ir_ssa.FnId = switch (id) {
            0...38 => @intCast(id + 1),
            100 => 4999,
            4999 => 2500,
            else => null,
        };
        try b.ret(if (next) |callee| try b.call(callee, .u64, &.{sum_arg}) else sum_arg);
        _ = try module.addFunction(a, try b.finish());
    }
    var engine: LazyEngine = undefined;
    try engine.init(a, &module, 0);
    defer engine.deinit();
    try equal(5000, engine.table.slots.len);
    for (0..2) |_| {
        try equal(920, try engine.call(100));
        try equal(40, engine.backend.count);
    }
    try equal(0x1234_5678_9abc_def6, try engine.table.call1(100, 2));
    try equal(43, engine.backend.count);
}
