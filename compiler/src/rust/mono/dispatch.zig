const std = @import("std");
const rust = @import("../mod.zig");
const T = rust.ty.Term;
const Worker = rust.session.Database.Worker;
const Solver = rust.types.solve.Solver(*Worker);

pub const Dispatch = struct {
    vtables: @import("../code/virtual.zig").Registry = .{},
    resolved: std.AutoHashMapUnmanaged(T, T) = .empty,

    pub fn resolve(self: *Dispatch, queue: anytype, key: T) !T {
        const ts = queue.ts;
        if (ts.tag(key) != .fn_def or queue.closures.items.contains(key)) return key;
        const f = ts.get(key).fn_def;
        if (queue.q.kind(f.def) != .assoc_fn) return key;
        const owner = queue.q.parent(f.def) orelse return error.MissingMethodOwner;
        if (queue.q.kind(owner) != .trait) return key;
        if (self.resolved.get(key)) |t| return t;
        const params = ts.items(f.args);
        if (params.len != 0 and ts.tag(params[0].term()) == .dynamic) {
            _ = try self.interface(queue, params[0].term());
            if (!self.vtables.methods.contains(key)) return error.GapVirtualMethod;
            return key;
        }
        var infer = rust.types.infer.Table.init(queue.scratch, ts);
        defer infer.deinit();
        var solver = Solver.init(queue.q, &infer, &queue.solve_cache, T.no_args);
        const selected = try rust.types.select.resolveInstance(&solver, f.def, f.args);
        const args = try queue.concrete(selected.args, T.no_args);
        const t = try ts.make(.{ .fn_def = .{ .def = selected.def, .args = args } });
        try self.resolved.put(queue.a, key, t);
        return t;
    }

    fn interface(self: *Dispatch, queue: anytype, object: T) anyerror![]const T {
        const registry = &self.vtables;
        if (registry.interfaces.get(object)) |known| return known;
        const ts = queue.ts;
        var infer = rust.types.infer.Table.init(queue.scratch, ts);
        defer infer.deinit();
        var solver = Solver.init(queue.q, &infer, &queue.solve_cache, T.no_args);
        const slots = try rust.types.select.vtable(&solver, object);
        defer queue.scratch.free(slots);
        if (slots.len <= 3) return error.GapEmptyVtable;
        // The native ABI stores only method displacements. Drop and layout
        // metadata must never be interpreted as relative function pointers.
        const keys = try queue.a.alloc(T, slots.len - 3);
        for (slots[3..], keys, 0..) |slot, *key, i| {
            if (slot != .method) return error.GapSuperVtable;
            const method = slot.method;
            const args = try queue.concrete(method.args, T.no_args);
            key.* = try ts.make(.{ .fn_def = .{ .def = method.def, .args = args } });
            const signature = try queue.concrete((try queue.q.signature(method.def)).sig, args);
            try registry.methods.put(queue.a, key.*, .{ .interface = object, .index = @intCast(i), .signature = signature });
        }
        try registry.interfaces.put(queue.a, object, keys);
        return keys;
    }

    pub fn cast(self: *Dispatch, queue: anytype, body: rust.graph.Body, cast_value: @FieldType(rust.graph.Rvalue, "cast"), depth: u32) anyerror!void {
        const ts = queue.ts;
        const places = @import("../code/places.zig");
        const object = try places.pointee(ts, cast_value.ty);
        if (ts.tag(object) != .dynamic) return;
        const pointer = switch (cast_value.value) {
            .constant => |k| k.ty,
            .copy, .move => |p| if (p.path.len == 0) body.locals[@backingInt(p.local)].ty else return error.GapProjectedUnsize,
        };
        const source = try places.pointee(ts, pointer);
        if (ts.tag(source) == .dynamic) return error.GapObjectUpcast;
        if (self.vtables.tables.contains(.{ .interface = object, .source = source })) return;
        const keys = try self.interface(queue, object);
        const entries = try queue.a.alloc(T, keys.len);
        for (keys, entries) |key, *entry| {
            const f = ts.get(key).fn_def;
            const args = try queue.scratch.dupe(rust.ty.Arg, ts.items(f.args));
            defer queue.scratch.free(args);
            if (args.len == 0 or args[0].term() != object) return error.InvalidObjectSelf;
            args[0] = .of(.ty, source);
            const item = try ts.make(.{ .fn_def = .{ .def = f.def, .args = try ts.list(args) } });
            entry.* = try self.resolve(queue, item);
            try queue.demand(entry.*, depth + 1);
        }
        const module = &queue.out.module;
        try module.functions.resize(queue.a, queue.jobs.items.len);
        try self.vtables.bind(queue.a, ts, module, &queue.ids, source, object, keys, entries);
    }
};

const ssa = @import("../../ir/ssa/mod.zig");
pub const Assertions = @import("../code/dispatch.zig").Assertions;

pub fn assertions(queue: anytype, b: rust.graph.Body, depth: u32) !?*Assertions {
    var result: ?*Assertions = null;
    for (b.blocks, 0..) |block, idx| {
        if (block.terminator != .assert) continue;
        const message = block.terminator.assert.message;
        const hook = switch (message) {
            .bounds => queue.q.lang(.panic_bounds_check),
            .misaligned => queue.q.lang(.panic_misaligned_pointer_dereference),
            .div_by_zero, .rem_by_zero, .overflow, .overflow_neg => return error.GapArithmeticPanic,
            .invalid_enum, .null_pointer => return error.GapInvalidValuePanic,
            .resumed_after_return, .resumed_after_drop, .resumed_after_panic => return error.GapResumePanic,
        } orelse return error.GapPanicRuntime;
        if (@import("../items/data.zig").hasAttribute(queue.q, hook, "track_caller")) return error.GapCallerLocation;
        const ts = queue.ts;
        var key = try ts.make(.{ .fn_def = .{ .def = hook, .args = T.no_args } });
        try queue.demand(key, depth + (if (message == .bounds) @as(u32, 2) else 1));
        const target = queue.ids.get(key).?;
        if (message == .bounds) {
            // The assertion ABI supplies length first. Rust expects index first.
            const id = try rust.ids.Def.init(@fromBackingInt(@intCast(queue.q.db.crates.len)), 0);
            key = try ts.make(.{ .fn_def = .{ .def = id, .args = T.no_args } });
            if (!queue.ids.contains(key)) {
                const n = std.math.cast(u32, queue.jobs.items.len) orelse return error.TooManyInstances;
                try queue.ids.put(queue.a, key, .{ .id = n, .signature = target.signature });
                try queue.jobs.append(queue.a, .{ .key = key, .depth = depth + 1, .bounds = target.id, .c = false });
                queue.out.chain = @max(queue.out.chain, depth + 1);
            }
        }
        if (result == null) {
            result = try queue.scratch.create(Assertions);
            result.?.* = .empty;
        }
        try result.?.put(queue.scratch, @fromBackingInt(@intCast(idx)), key);
    }
    return result;
}

pub fn bounds(a: std.mem.Allocator, target: ssa.FnId) !ssa.Function {
    var b = try ssa.SsaBuilder.init(a, "", &.{ .u64, .u64 }, .void);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    _ = try b.call(target, .void, &.{ try b.param(1), try b.param(0) });
    try b.trap();
    return b.finish();
}

// Flow preserves unreachable continuations for diagnostics. On the abort
// tier only normal edges can demand another instance or a constant.
pub fn reachable(a: std.mem.Allocator, b: rust.graph.Body) ![]bool {
    const g = rust.graph;
    const live = try a.alloc(bool, b.blocks.len);
    @memset(live, false);
    const todo = try a.alloc(g.Block, b.blocks.len);
    defer a.free(todo);
    const Visit = struct {
        live: []bool,
        todo: []g.Block,
        n: usize = 0,
        fn add(self: *@This(), block: g.Block) !void {
            const i = @backingInt(block);
            if (i >= self.live.len) return error.InvalidBlock;
            if (self.live[i]) return;
            self.live[i] = true;
            self.todo[self.n] = block;
            self.n += 1;
        }
    };
    var v = Visit{ .todo = todo, .live = live };
    try v.add(.entry);
    var i: usize = 0;
    while (i < v.n) : (i += 1) switch (b.blocks[@backingInt(todo[i])].terminator) {
        .goto => |dest| try v.add(dest),
        .switch_int => |sw| {
            for (try rust.code.range(g.Target, b.targets, sw.targets)) |t| try v.add(t.block);
            if (sw.otherwise) |dest| try v.add(dest);
        },
        .call => |c| if (c.target) |dest| try v.add(dest),
        inline .assert, .drop => |c| try v.add(c.target),
        .unreachable_, .return_, .tail_call => {},
        .asm_ => return error.GapAssembly,
        .yield, .false_edge, .false_unwind, .unwind_resume, .unwind_terminate => return error.InvalidLoweredTerminator,
    };
    return live;
}
