//! Shared eager pipeline for native executables and in-memory images.
const std = @import("std");
const A = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const saved = @import("native_store.zig");
pub const TestFiles = @import("native_store.zig").TestFiles;
const arm = @import("aarch64/module.zig");
const executable = @import("executable.zig");
const Image = executable.Image;
const inlineSingle = @import("../ir/opt/inliner.zig").inlineSingle;

/// The ladder and single-module clients have one slot. A project names each
/// output separately so that its test programs do not evict one another.
pub fn compile(a: A, io: std.Io, home: []const u8, target: executable.Target, input: *const ssa.Module, hits: *usize) !Image {
    return build(a, io, home, target, input, hits, .{ .name = "module" });
}

const explain = @import("../ir/explain.zig");
pub const extra_symbols = @import("../ir/opt/specialize.zig").max_clones;
pub const Explanation = explain.Explanation;
pub fn buildExplained(a: A, io: std.Io, home: ?[]const u8, target: executable.Target, input: *const ssa.Module, hits: *usize, options: saved.Options, ex: ?*Explanation) !Image {
    if (ex == null) return build(a, io, home, target, input, hits, options);
    hits.* = 0;
    return generate(a, target, input, options.goal, null, ex);
}

pub fn build(a: A, io: std.Io, home: ?[]const u8, target: executable.Target, input: *const ssa.Module, hits: *usize, options: saved.Options) !Image {
    return measured(a, io, home, target, input, hits, options, null);
}

pub const Inventory = saved.Inventory;

pub fn measured(a: A, io: std.Io, home: ?[]const u8, target: executable.Target, input: *const ssa.Module, hits: *usize, options: saved.Options, inventory: ?*Inventory) !Image {
    hits.* = 0;
    if (home == null) return generate(a, target, input, options.goal, null, null);
    const dir = home.?;
    var session: Session = .{ .io = io, .home = dir, .target = @tagName(target), .cpu = target.features(), .options = options };
    return generate(a, target, input, options.goal, .{ .session = &session, .hits = hits, .inventory = inventory }, null);
}

pub fn emit(a: A, target: executable.Target, input: *const ssa.Module, goal: Goal) !Image {
    return generate(a, target, input, goal, null, null);
}

const Cache = struct { session: *Session, hits: *usize, inventory: ?*Inventory };

fn generate(a: A, target: executable.Target, input: *const ssa.Module, goal: Goal, cache: ?Cache, ex: ?*Explanation) !Image {
    defer @import("regalloc_check.zig").reportTime();
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    var source = input.*;
    if (ex) |log| {
        source.traces = try scratch.alloc(explain.Trace, log.symbols.len);
        for (source.traces.?, log.symbols, 0..) |*t, name, i| t.* = .{ .enabled = std.mem.find(u8, name, log.filter) != null, .original = if (i < input.functions.items.len) &input.functions.items[i] else null };
    }
    defer if (source.traces) |ts| {
        for (ts) |*t| t.arena.deinit();
    };
    try explain.Trace.capture(&source, "input");
    const session = if (cache) |c| c.session else null;
    var timer = @import("../accel/platform.zig").Timer.start();
    const module = try optimizeCached(scratch, a, if (ex != null) &source else input, goal, session);
    timer.lap("native optimize");
    const cpu = target.features();
    var saved_store: ?saved.Store = if (session) |s| try .open(scratch, s.io, s.home, s.options, target, cpu, &module) else null;
    const store = if (saved_store) |*s| s else null;
    if (cache) |c| saved_store.?.inventory = c.inventory;
    timer.lap("native open");
    defer timer.report("native generate");
    defer if (cache) |c| {
        c.hits.* = saved_store.?.pack.hits;
    };
    const x86 = @import("x86_64.zig");
    const image: Image = switch (target) {
        .aarch64_macos => .{ .aarch64_macos = try arm.compileStored(a, &module, .native, cpu, store) },
        .aarch64_linux => .{ .aarch64_linux = try arm.compileStored(a, &module, .linux, cpu, store) },
        .x86_64_linux => .{ .x86_64_linux = try x86.compileStored(a, &module, .native, store) },
        .x86_64_windows => .{ .x86_64_windows = try x86.compileStored(a, &module, .native_windows, store) },
    };
    if (ex) |log| {
        try explain.Trace.capture(&module, "native");
        switch (image) {
            inline else => |machine| try explain.write(a, log, &module, @tagName(goal), target.triple(), machine),
        }
    }
    return image;
}

// Function columns are shared with the kept Rust product. Publish a private
// copy only when the checked loop actually became a vector map.
pub fn prepare(a: A, temp: A, input: *const ssa.Module) !ssa.Module {
    const view = try inlineSingle(a, input);
    try explain.Trace.capture(&view, "inline");
    const clone = @import("../ir/verify_packet.zig").cloneFunction;
    const autovec = @import("../ir/opt/autovec.zig");
    const opt = @import("../ir/opt/driver.zig");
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
    try explain.Trace.capture(&view, "vector");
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
    var previous: ?[]const Inventory.Function = null;
    for ([_]Case{
        .{ .hits = 0 },
        .{ .hits = 2, .first = false, .name = "other" },
        .{ .hits = 1, .value = 8 },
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
        var inv: Inventory = .{ .a = a };
        const actual = (try measured(a, t.io, home, .aarch64_macos, &m, &hits, .{ .name = "module" }, &inv)).aarch64_macos;
        if (case.first and !case.hint and !case.cold) {
            if (previous) |before| {
                try t.expect(!std.mem.eql(u8, before[0].digest, inv.functions[0].digest));
                try t.expectEqualStrings(before[1].digest, inv.functions[1].digest);
            }
            previous = inv.functions;
        }
        try t.expectEqual(case.hits, hits);
        try t.expectEqualStrings(case.name, m.functions.items[id].name);
        try t.expectEqualSlices(u32, expected.words.items, actual.words.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
    }
}

test "rust.mono native files reject damage and other targets and keep only the edits outside the base" {
    const Rows = struct {
        const Hash = std.crypto.hash.sha2.Sha256;
        count: usize = 0,
        sum: Hash = Hash.init(.{}),

        fn emit(ctx: *anyopaque, domain: [32]u8, key: [32]u8, bytes: []const u8) void {
            const rows: *@This() = @ptrCast(@alignCast(ctx));
            rows.count += 1;
            rows.sum.update(&domain);
            rows.sum.update(&key);
            rows.sum.update(bytes);
        }
    };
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
    var rows: Rows = .{};
    const options: saved.Options = .{ .name = "module" };
    var inventory: Inventory = .{ .a = a, .stream = .{ .context = &rows, .emit = Rows.emit } };
    for (std.enums.values(executable.Target)) |target| {
        rows = .{};
        const first = try measured(a, t.io, home, target, &m, &hits, options, &inventory);
        try t.expectEqual(0, hits);
        try t.expectEqual(20, rows.count);
        const cold = rows.sum.finalResult();
        rows = .{};
        const second = try measured(a, t.io, home, target, &m, &hits, options, &inventory);
        try t.expectEqual(20, hits);
        try t.expectEqual(20, rows.count);
        try t.expectEqualSlices(u8, &cold, &rows.sum.finalResult());
        try t.expectEqualSlices(u8, try first.link(a, 0, "m"), try second.link(a, 0, "m"));
        // Retarget a call without moving the caller. Compare patched bytes on every backend.
        const caller = &m.functions.items[0];
        const site = std.mem.findScalar(ssa.Op, caller.insts.items(.op), .call).?;
        caller.insts.items(.aux)[site] = 3;
        const moved = try compile(a, t.io, home, target, &m, &hits);
        try t.expectEqual(20, hits);
        const fresh = try emit(a, target, &m, .build);
        try t.expectEqualSlices(u8, try fresh.link(a, 0, "m"), try moved.link(a, 0, "m"));
        caller.insts.items(.aux)[site] = 1;
        const store = try saved.Store.open(a, t.io, home, options, target, target.features(), &m);
        const file = store.pack.paths[0];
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
        try dir.writeFile(t.io, .{ .sub_path = store.pack.paths[1], .data = base[0..16] });
        _ = try compile(a, t.io, home, target, &m, &hits);
        try t.expectEqual(0, hits);
    }
}
pub const Goal = saved.Goal;
// The ordinary view borrows unchanged SSA columns. Whole-function passes and
// inlining can rewrite any column, including callees referenced by later calls.
fn optimized(a: A, temp: A, input: *const ssa.Module, goal: Goal) !ssa.Module {
    return optimizeCached(a, temp, input, goal, null);
}

/// Capture the inliner decisions before the trace arenas disappear. Vector
/// widths come from actual operations in the final SSA, after simplification.
pub fn inspect(a: A, temp: A, input: *const ssa.Module, selected: []const bool, sink: anytype) !void {
    std.debug.assert(input.functions.items.len == selected.len);
    var source = input.*;
    const traces = try a.alloc(explain.Trace, selected.len + extra_symbols);
    source.traces = traces;
    for (traces, 0..) |*t, i| t.* = .{
        .enabled = i < selected.len and selected[i],
        .original = if (i < selected.len) &input.functions.items[i] else null,
    };
    defer for (traces) |*t| t.arena.deinit();
    try explain.Trace.capture(&source, "input");
    const view = try optimized(a, temp, &source, .speed);
    for (selected, 0..) |yes, i| {
        if (!yes) continue;
        for (traces[i].sites.items) |site| try sink.inlined(i, site.callee);
        const f = &view.functions.items[i];
        for (f.insts.items(.op), f.insts.items(.aux), f.insts.items(.ty)) |op, aux, ty| {
            const packet = if (ty.isVector()) ty else if (op == .v128 or op == .vector)
                (ssa.VectorOp.decode(aux) orelse continue).packet() orelse continue
            else
                continue;
            try sink.width(i, packet.byteWidth() / packet.lane().byteWidth());
        }
    }
}

const Session = @import("../ir/opt/cache.zig").Session;
fn optimizeCached(a: A, temp: A, input: *const ssa.Module, goal: Goal, reuse: ?*Session) !ssa.Module {
    var view = switch (goal) {
        .build => return prepare(a, temp, input),
        .speed => try prepare(a, temp, input),
        // Substituting tiny marked leaves often removes a whole call sequence.
        .size => try inlineSingle(a, input),
    };
    try explain.Trace.capture(&view, "inline");
    const driver = @import("../ir/opt/driver.zig");
    if (goal == .speed) {
        _ = try driver.optimizeModuleWithOptions(a, &view, .{ .cache = reuse, .borrowed = true });
    } else {
        _ = try driver.runBatch(.compact, a, &view, null, 0, null, if (reuse) |s| .{ .session = s, .index = 0 } else null, .{});
    }
    return view;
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
        try @import("../ir/opt/validate.zig").validateModule(a, &view);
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
    try @import("../ir/opt/validate.zig").validateModule(a, &small);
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
    try @import("../ir/opt/validate.zig").validateModule(a, &fast);
    const ops = fast.functions.items[0].insts.items(.op);
    try t.expect(std.mem.findScalar(ssa.Op, ops, .udiv) == null);
    try t.expect(std.mem.findScalar(ssa.Op, ops, .umulh) != null);
    try t.expect(std.mem.findScalar(ssa.Op, m.functions.items[0].insts.items(.op), .udiv) != null);
}

test "rust.mono parallel size cleanup preserves shared input across workers" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "shared", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.add(try b.constU64(11), try b.constU64(31)));
    const original = try b.finish();
    for (0..64) |_| _ = try m.addFunction(a, original);
    const small = try optimized(a, t.allocator, &m, .size);
    for (small.functions.items) |*f| {
        const value = f.terminator(0).lhs;
        try t.expectEqual(ssa.Op.const_u64, f.insts.items(.op)[value]);
        try t.expectEqual(42, f.constValueAt(value));
    }
    try t.expectEqual(ssa.Op.add, original.insts.items(.op)[original.terminator(0).lhs]);
}

test "rust.mono reuse optimized callers across private edits but track callee heat" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const digest = @import("../ir/ssa/digest.zig");
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]Goal{ .speed, .size }) |goal| {
        var session: Session = .{ .home = home, .io = t.io, .target = "aarch64_macos", .cpu = .{}, .options = .{ .name = "calls", .goal = goal } };
        for (0..4) |step| {
            var m: ssa.Module = .{};
            var leaf = try ssa.SsaBuilder.init(a, "leaf", &.{.u64}, .u64);
            defer leaf.deinit();
            leaf.switchToBlock(try leaf.createBlock());
            try leaf.ret(try leaf.add(try leaf.param(0), try leaf.constU64(if (step == 0) 11 else 13)));
            var f = try leaf.finish();
            f.attrs.inlining = .never;
            f.attrs.cold = step >= 2;
            _ = try m.addFunction(a, f);
            for (0..24) |i| {
                var b = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                try b.ret(try b.add(try b.call(0, .u64, &.{try b.param(0)}), try b.constU64(i)));
                _ = try m.addFunction(a, try b.finish());
            }
            session.hits = 0;
            const actual = try optimizeCached(a, t.allocator, &m, goal, &session);
            const expected = try optimized(a, t.allocator, &m, goal);
            try t.expectEqual(expected.functions.items.len, actual.functions.items.len);
            for (expected.functions.items, actual.functions.items) |*x, *y| try t.expectEqual(digest.of(x), digest.of(y));
            const hits: usize = switch (step) {
                0 => 0,
                1 => 24,
                2 => if (goal == .speed) 0 else 24,
                3 => 25,
                else => unreachable,
            };
            try t.expectEqual(hits, session.hits);
        }
    }
}

test "explain preserves executable bytes for every goal and selects symbols" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "step", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const c = try b.add(try b.constU64(3), try b.constU64(5));
    try b.ret(try b.mul(x, c));
    _ = try m.addFunction(a, try b.finish());
    var hits: usize = 0;
    for ([_]Goal{ .build, .size, .speed }) |goal| {
        const opts: saved.Options = .{ .goal = goal, .name = "step" };
        const plain = try build(a, t.io, null, .aarch64_macos, &m, &hits, opts);
        var log = Explanation{ .symbols = &.{"step"}, .filter = "tep" };
        const traced = try buildExplained(a, t.io, null, .aarch64_macos, &m, &hits, opts, &log);
        try t.expectEqualSlices(u8, try plain.link(a, 0, "step"), try traced.link(a, 0, "step"));
        const row = try std.json.parseFromSliceLeaky(std.json.Value, a, log.bytes, .{});
        try t.expectEqualStrings("step", row.object.get("function").?.string);
        try @import("../ir/explain_test.zig").check(a, log.bytes, goal != .build);
        log.filter = "absent";
        _ = try buildExplained(a, t.io, null, .aarch64_macos, &m, &hits, opts, &log);
        try t.expectEqual(0, log.bytes.len);
    }
}

test "explain filtered caller includes the leaf before inlining and follows joins" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "twice", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    try b.ret(try b.add(p, p));
    var leaf = try b.finish();
    leaf.attrs.inlining = .hint;
    _ = try m.addFunction(a, leaf);
    var caller = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    caller.switchToBlock(try caller.createBlock());
    const next = try caller.createBlock();
    const v = try caller.call(0, .u64, &.{try caller.param(0)});
    try caller.jump(next);
    caller.switchToBlock(next);
    try caller.ret(v);
    _ = try m.addFunction(a, try caller.finish());
    var hits: usize = 0;
    for (std.enums.values(executable.Target)) |target| {
        const opts: saved.Options = .{ .name = "caller", .goal = .size };
        var log = Explanation{ .symbols = &.{ "twice", "caller" }, .filter = "caller" };
        const plain = try build(a, t.io, null, target, &m, &hits, opts);
        const traced = try buildExplained(a, t.io, null, target, &m, &hits, opts, &log);
        try t.expectEqualSlices(u8, try plain.link(a, 1, "caller"), try traced.link(a, 1, "caller"));
        const row = try std.json.parseFromSliceLeaky(std.json.Value, a, log.bytes, .{});
        try t.expectEqual(1, row.object.get("inlines").?.array.items.len);
        try t.expect(row.object.get("words").?.array.items.len != 0);
        if (target == .aarch64_macos) try @import("../ir/explain_test.zig").check(a, log.bytes, false);
    }
}

test "explain unwind removal includes a call-free entry graph under filtering" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "leaf", &.{}, .u64);
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.constU64(5));
    _ = try m.addFunction(a, try b.finish());
    var caller = try ssa.SsaBuilder.init(a, "caller", &.{}, .u64);
    caller.switchToBlock(try caller.createBlock());
    const normal = try caller.createBlock();
    const pad = try caller.createBlock();
    const result = try caller.call(0, .u64, &.{});
    try caller.unwind(normal, pad);
    caller.switchToBlock(normal);
    try caller.ret(result);
    caller.switchToBlock(pad);
    _ = try caller.caught(.cleanup);
    try caller.trap();
    _ = try m.addFunction(a, try caller.finish());
    var hits: usize = 0;
    var log = Explanation{ .symbols = &.{ "leaf", "caller" }, .filter = "caller" };
    _ = try buildExplained(a, t.io, null, .aarch64_macos, &m, &hits, .{ .name = "caller", .goal = .speed }, &log);
    const row = try std.json.parseFromSliceLeaky(std.json.Value, a, log.bytes, .{});
    try @import("../ir/explain_test.zig").checkUnwind(row);
}

test "explain includes vector stack homes in the allocation input" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "vector", &.{.ptr}, .u64);
    b.switchToBlock(try b.createBlock());
    const ptr = try b.param(0);
    const v = try b.load128(.u8x16, ptr);
    _ = try b.vector(.vstore128, try b.binary128(.vxor128, v, v), ptr, ssa.NONE);
    try b.ret(try b.load64(ptr, 0));
    _ = try m.addFunction(a, try b.finish());
    var hits: usize = 0;
    for (std.enums.values(executable.Target)) |target| {
        var log = Explanation{ .symbols = &.{"vector"} };
        _ = try buildExplained(a, t.io, null, target, &m, &hits, .{ .name = "vector", .goal = .build }, &log);
        const row = try std.json.parseFromSliceLeaky(std.json.Value, a, log.bytes, .{});
        try t.expect(row.object.contains("lowered"));
        try t.expect(row.object.get("homes").?.object.get("ranges").?.array.items.len != 0);
    }
}

test "explain distinguishes a mask proved by the table from a bound" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "mask", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    const byte = try b.bitAnd(try b.param(0), try b.constU64(255));
    const word = try b.bitAnd(byte, try b.constU64(65535));
    try b.ret(try b.bitAnd(try b.mul(word, try b.constU64(3)), try b.constU64(65535)));
    _ = try m.addFunction(a, try b.finish());
    var hits: usize = 0;
    var log = Explanation{ .symbols = &.{"mask"} };
    _ = try buildExplained(a, t.io, null, .aarch64_macos, &m, &hits, .{ .name = "mask", .goal = .size }, &log);
    try t.expect(std.mem.find(u8, log.bytes, "(bit_and (bit_and x A) B)") != null);
    try t.expect(std.mem.find(u8, log.bytes, "[\"unknown\",\"scalar\"]") != null);
}

test "explain keeps promotion across a join separate from scalar equalities" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "join", &.{ .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const other = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    const p = try b.stackAlloc(8, 8);
    try b.store64(p, x, 0);
    try b.branch(try b.cmp(.cmp_ult, x, y), other, join);
    b.switchToBlock(other);
    try b.store64(p, y, 0);
    try b.jump(join);
    b.switchToBlock(join);
    try b.ret(try b.load64(p, 0));
    _ = try m.addFunction(a, try b.finish());
    var hits: usize = 0;
    var log = Explanation{ .symbols = &.{"join"} };
    const opts: saved.Options = .{ .goal = .speed, .name = "join" };
    const plain = try build(a, t.io, null, .aarch64_macos, &m, &hits, opts);
    const traced = try buildExplained(a, t.io, null, .aarch64_macos, &m, &hits, opts, &log);
    try t.expectEqualSlices(u8, try plain.link(a, 0, "join"), try traced.link(a, 0, "join"));
    try t.expect(std.mem.find(u8, log.bytes, "[\"unknown\",\"mem2reg\"]") != null);
}
