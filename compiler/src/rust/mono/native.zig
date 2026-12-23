//! Machine code of a module. Only commands import it, so that an edit of a code generator keeps the library's image.
const std = @import("std");
const A = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const dep = @import("../../codegen/dep_fn_cache.zig");
const summary = @import("../../codegen/fn_summary.zig");
const arm = @import("../../codegen/aarch64/module.zig");
const types = @import("../../codegen/aarch64/types.zig");
const executable = @import("../../codegen/executable.zig");
const Image = executable.Image;
const inlineSingle = @import("../../ir/opt/inliner.zig").inlineSingle;

// Build.consider hashes the physical signature and every SSA column. Include
// the remaining function metadata in the shard key. Bucket by code shape so
// a small edit doesn't republish a single pack containing every cached leaf.
fn shard(f: *const ssa.Function) summary.FnValId {
    var key: summary.FnValId = @splat(0);
    key[0] = @bitCast(f.attrs);
    std.mem.writeInt(u32, key[1..5], f.param_noalias_mask, .little);
    key[5] = @backingInt(f.ret_type);
    key[6] = f.param_count;
    key[7] = @truncate(f.insts.len);
    return key;
}

/// `hits` counts functions that an earlier build left in the store. Only arm64 has one.
pub fn compile(a: A, io: std.Io, home: []const u8, target: executable.Target, input: *const ssa.Module, hits: *usize) !Image {
    return compileFor(a, io, home, target, input, hits, .build);
}

pub const Goal = enum { build, speed, size };

// The ordinary view borrows unchanged SSA columns. Whole-function passes and
// inlining can rewrite any column, including callees referenced by later calls.
fn optimized(a: A, temp: A, input: *const ssa.Module, goal: Goal) !ssa.Module {
    var view = switch (goal) {
        .build => return prepare(a, temp, input),
        .speed => try prepare(a, temp, input),
        // Substituting tiny marked leaves often removes a whole call sequence.
        .size => try inlineSingle(a, input),
    };
    const clone = @import("../../ir/verify_packet.zig").cloneFunction;
    for (view.functions.items) |*f| f.* = try clone(a, f);
    if (goal == .speed) {
        _ = try @import("../../ir/opt/driver.zig").optimizeModule(a, &view);
        return view;
    }
    var arena = std.heap.ArenaAllocator.init(temp);
    defer arena.deinit();
    for (view.functions.items) |*f| {
        if (f.insts.len < 5) continue;
        defer _ = arena.reset(.retain_capacity);
        const scratch = arena.allocator();
        const cfg = @import("../../ir/opt/cfg.zig");
        const pass = @import("../../ir/opt/pass.zig").optimizePass;
        _ = try pass(.release, a, f, scratch, null, false);
        const changed = try cfg.simplifyCfgWithScratch(a, f, scratch);
        if (f.blocks.items.len > 1) try cfg.joinAdjacent(a, f);
        if (changed) _ = try pass(.dev, a, f, scratch, null, false);
    }
    return view;
}

pub fn compileFor(a: A, io: std.Io, home: []const u8, target: executable.Target, input: *const ssa.Module, hits: *usize, goal: Goal) !Image {
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var view = try optimized(arena.allocator(), a, input, goal);
    const module = &view;
    return switch (target) {
        .aarch64_macos => .{ .aarch64_macos = try cached(a, io, home, .native, target.features(), module, hits, goal) },
        .aarch64_linux => .{ .aarch64_linux = try cached(a, io, home, .linux, target.features(), module, hits, goal) },
        .x86_64_linux => .{ .x86_64_linux = try @import("../../codegen/x86_64.zig").compileModule(a, module, .native) },
        .x86_64_windows => .{ .x86_64_windows = try @import("../../codegen/x86_64.zig").compileModule(a, module, .native_windows) },
    };
}

// Function columns are shared with the kept Rust product. Publish a private
// copy only when the checked loop actually became a vector map.
pub fn prepare(a: A, temp: A, input: *const ssa.Module) !ssa.Module {
    const view = try inlineSingle(a, input);
    const clone = @import("../../ir/verify_packet.zig").cloneFunction;
    const autovec = @import("../../ir/opt/autovec.zig");
    const opt = @import("../../ir/opt/driver.zig");
    var arena = std.heap.ArenaAllocator.init(temp);
    defer arena.deinit();
    for (view.functions.items) |*f| {
        const counted = f.blocks.items.len == 4 and f.phi_incomings.items.len == 2 and std.mem.findScalar(ssa.Op, f.insts.items(.op), .store8) != null;
        if (!counted and !autovec.mayMapElements(f)) continue;
        defer _ = arena.reset(.retain_capacity);
        const scratch = arena.allocator();
        var candidate = try clone(scratch, f);
        if (!counted) _ = try opt.optimizeFunc(scratch, &candidate);
        if (!try autovec.elementMap(scratch, &candidate)) continue;
        _ = try opt.optimizeFuncDev(scratch, &candidate);
        f.* = try clone(a, &candidate);
    }
    return view;
}

fn cached(a: A, io: std.Io, home: []const u8, mode: types.CodegenMode, cpu: types.CpuFeatures, module: *ssa.Module, hits: *usize, goal: Goal) !types.CompiledModule {
    const compiler = summary.depKey(@import("sources").arm64, "rust.mono.aarch64.v2 " ++ @import("builtin").zig_version_string, @splat(0), "", 0);
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    var cache: dep.Build = .{
        .store = .{ .io = io, .dir = try dep.openDir(io, home) },
        .compiler = compiler,
        .mode = mode,
        .cpu = cpu,
        .arena = scratch,
        .tier = @backingInt(goal),
        .lookup = if (module.functions.items.len >= 16) .batched else .immediate,
    };
    defer cache.deinit();

    // BZFN uses a nonempty path for lookup and capture. Function names
    // are immaterial. Direct FnIds are part of the post-optimization SSA.
    try cache.prepare(module.functions.items.len);
    for (module.functions.items, 0..) |*f, i| {
        f.name = "rust.mono";
        try cache.consider(shard(f), module, i);
    }
    if (cache.lookup == .batched) try cache.matchBatch(module, 0);
    const image = try arm.compileWithDeps(a, module, &cache);
    hits.* = cache.count;
    return image;
}

test "rust.mono native leaves survive renaming and reordering but invalidate on body or metadata changes" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var storage = std.heap.ArenaAllocator.init(t.allocator);
    defer storage.deinit();
    const a = storage.allocator();
    const home = try dir.dir.realPathFileAlloc(t.io, ".", a);
    const Case = struct {
        value: u64 = 7,
        name: []const u8 = "",
        cold: bool = false,
        hint: bool = false,
        first: bool = true,
        hits: usize,
    };
    for ([_]Case{
        .{ .hits = 0 },
        .{ .hits = 1, .first = false, .name = "other" },
        .{ .hits = 1, .value = 8 },
        .{ .hits = 1, .cold = true },
        .{ .hits = 2 },
        // Once the caller itself is a leaf, changing just its callee
        // must invalidate both entries.
        .{ .hint = true, .value = 9, .hits = 0 },
        .{ .hint = true, .value = 9, .hits = 2 },
        .{ .hint = true, .value = 10, .hits = 0 },
    }) |case| {
        var m: ssa.Module = .{};
        var leaf = try ssa.SsaBuilder.init(a, case.name, &.{}, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        try leaf.ret(try leaf.constU64(case.value));
        var f = try leaf.finish();
        f.attrs.cold = case.cold;
        if (case.hint) f.attrs.inlining = .hint;
        const id: ssa.FnId = @intFromBool(!case.first);
        var caller = try ssa.SsaBuilder.init(a, "caller", &.{}, .u64);
        defer caller.deinit();
        caller.switchToBlock(try caller.createBlock());
        try caller.ret(try caller.call(id, .u64, &.{}));
        if (case.first) _ = try m.addFunction(a, f);
        _ = try m.addFunction(a, try caller.finish());
        if (!case.first) _ = try m.addFunction(a, f);
        const view = try inlineSingle(a, &m);
        const expected = try arm.compileModule(a, &view, .native, executable.Target.aarch64_macos.features());
        var hits: usize = 0;
        const actual = (try compile(a, t.io, home, .aarch64_macos, &m, &hits)).aarch64_macos;
        try t.expectEqual(case.hits, hits);
        try t.expectEqualStrings(case.name, m.functions.items[id].name);
        try t.expectEqualSlices(u32, expected.words.items, actual.words.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
    }
}

test "rust.mono optimization goals keep the stored program intact" {
    const t = std.testing;
    var storage = std.heap.ArenaAllocator.init(t.allocator);
    defer storage.deinit();
    const a = storage.allocator();
    var m: ssa.Module = .{};
    var leaf = try ssa.SsaBuilder.init(a, "scale", &.{.u64}, .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    const six = try leaf.add(try leaf.constU64(2), try leaf.constU64(4));
    try leaf.ret(try leaf.mul(try leaf.param(0), six));
    const id = try m.addFunction(a, try leaf.finish());
    var caller = try ssa.SsaBuilder.init(a, "caller", &.{}, .u64);
    defer caller.deinit();
    caller.switchToBlock(try caller.createBlock());
    try caller.ret(try caller.call(id, .u64, &.{try caller.constU64(7)}));
    _ = try m.addFunction(a, try caller.finish());

    for ([_]Goal{ .speed, .size, .build }) |goal| {
        const view = try optimized(a, t.allocator, &m, goal);
        try @import("../../ir/opt/validate.zig").validateModule(a, &view);
        const funcs = view.functions.items;
        const ret = funcs[1].terminator(0).lhs;
        if (goal == .speed) {
            try t.expectEqual(ssa.Op.const_u64, funcs[1].insts.items(.op)[ret]);
            try t.expectEqual(42, funcs[1].constValueAt(ret));
        } else {
            try t.expectEqual(ssa.Op.call, funcs[1].insts.items(.op)[ret]);
            try t.expectEqual(goal == .size, funcs[0].insts.len < m.functions.items[0].insts.len);
        }
        try t.expect(std.mem.findScalar(ssa.Op, m.functions.items[0].insts.items(.op), .add) != null);
        try t.expect(std.mem.findScalar(ssa.Op, m.functions.items[1].insts.items(.op), .call) != null);
    }

    m.functions.items[0].attrs.inlining = .hint;
    const small = try optimized(a, t.allocator, &m, .size);
    try @import("../../ir/opt/validate.zig").validateModule(a, &small);
    const folded = small.functions.items[1];
    const result = folded.terminator(0).lhs;
    try t.expectEqual(ssa.Op.const_u64, folded.insts.items(.op)[result]);
    try t.expectEqual(42, folded.constValueAt(result));
}

test "rust.mono speed runs the module pipeline on ordinary native functions" {
    const t = std.testing;
    var storage = std.heap.ArenaAllocator.init(t.allocator);
    defer storage.deinit();
    const a = storage.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "groups", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.udiv(try b.param(0), try b.constU64(7)));
    _ = try m.addFunction(a, try b.finish());
    const fast = try optimized(a, t.allocator, &m, .speed);
    try @import("../../ir/opt/validate.zig").validateModule(a, &fast);
    const ops = fast.functions.items[0].insts.items(.op);
    try t.expect(std.mem.findScalar(ssa.Op, ops, .udiv) == null);
    try t.expect(std.mem.findScalar(ssa.Op, ops, .umulh) != null);
    try t.expect(std.mem.findScalar(ssa.Op, m.functions.items[0].insts.items(.op), .udiv) != null);
}
