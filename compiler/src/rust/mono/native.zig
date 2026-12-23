//! Machine code of a module. Only commands import it, so that an edit of a code generator keeps the library's image.
const std = @import("std");
const A = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const saved = @import("../../codegen/native_store.zig");
const arm = @import("../../codegen/aarch64/module.zig");
const executable = @import("../../codegen/executable.zig");
const Image = executable.Image;
const inlineSingle = @import("../../ir/opt/inliner.zig").inlineSingle;

/// The ladder and single-module clients have one slot. A project names each
/// output separately so that its test programs do not evict one another.
pub fn compile(a: A, io: std.Io, home: []const u8, target: executable.Target, input: *const ssa.Module, hits: *usize) !Image {
    return build(a, io, home, target, input, hits, .{ .name = "module" });
}

pub fn build(a: A, io: std.Io, home: ?[]const u8, target: executable.Target, input: *const ssa.Module, hits: *usize, options: saved.Options) !Image {
    defer @import("../../codegen/regalloc_check.zig").reportTime();
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    const module = try prepare(scratch, a, input);
    const cpu = target.features();
    var cache: ?saved.Store = if (home) |dir| try .open(scratch, io, dir, options, target, cpu, &module) else null;
    const store = if (cache) |*s| s else null;
    defer hits.* = if (store) |s| s.hits else 0;
    const x86 = @import("../../codegen/x86_64.zig");
    return switch (target) {
        .aarch64_macos => .{ .aarch64_macos = try arm.compileStored(a, &module, .native, cpu, store) },
        .aarch64_linux => .{ .aarch64_linux = try arm.compileStored(a, &module, .linux, cpu, store) },
        .x86_64_linux => .{ .x86_64_linux = try x86.compileStored(a, &module, .native, store) },
        .x86_64_windows => .{ .x86_64_windows = try x86.compileStored(a, &module, .native_windows, store) },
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

test "rust.mono native functions survive renaming and reordering but invalidate on body or metadata changes" {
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
        .{ .hits = 0, .value = 8 },
        .{ .hits = 1, .cold = true },
        .{ .hits = 1 },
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

test "rust.mono native files reject damage and other targets and keep only the edits outside the base" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var m: ssa.Module = .{};
    for (0..20) |i| {
        var b = try ssa.SsaBuilder.init(a, "", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(if (i == 0) try b.call(1, .u64, &.{}) else try b.constU64(i));
        _ = try m.addFunction(a, try b.finish());
    }
    var hits: usize = 0;
    const options: saved.Options = .{ .name = "module" };
    for (std.enums.values(executable.Target)) |target| {
        const first = try compile(a, t.io, home, target, &m, &hits);
        try t.expectEqual(0, hits);
        const second = try compile(a, t.io, home, target, &m, &hits);
        try t.expectEqual(20, hits);
        try t.expectEqualSlices(u8, try first.link(a, 0, "m"), try second.link(a, 0, "m"));
        const store = try saved.Store.open(a, t.io, home, options, target, target.features(), &m);
        const file = store.paths[0];
        const dir = std.Io.Dir.cwd();
        const base = try dir.readFileAlloc(t.io, file, a, .limited(1 << 20));
        m.functions.items[2].attrs.cold = !m.functions.items[2].attrs.cold;
        _ = try compile(a, t.io, home, target, &m, &hits);
        try t.expectEqual(19, hits);
        try t.expectEqualSlices(u8, base, try dir.readFileAlloc(t.io, file, a, .limited(1 << 20)));
        _ = try compile(a, t.io, home, target, &m, &hits);
        try t.expectEqual(20, hits);
        base[base.len - 1] ^= 1;
        try dir.writeFile(t.io, .{ .sub_path = file, .data = base });
        try dir.writeFile(t.io, .{ .sub_path = store.paths[1], .data = base[0..16] });
        _ = try compile(a, t.io, home, target, &m, &hits);
        try t.expectEqual(0, hits);
    }
}
