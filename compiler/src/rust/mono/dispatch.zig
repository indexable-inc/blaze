const abi = @import("../code/abi.zig");
const std = @import("std");
const rust = @import("../mod.zig");
const T = rust.ty.Term;
const Worker = rust.session.Database.Worker;
const Solver = rust.types.solve.Solver(*Worker);
const intrinsics = @import("intrinsics.zig");
const Symbol = struct { name: rust.ids.Symbol, internal: bool };

const has = @import("../items/data.zig").hasAttribute;

/// `#[track_caller]`, on the function or on the trait method it implements.
pub fn tracked(q: *Worker, d: Def) !bool {
    if (has(q, d, "track_caller")) return true;
    const owner = q.parent(d) orelse return false;
    if (q.kind(d) != .assoc_fn or q.kind(owner) != .impl) return false;
    const implemented = (try q.impl(owner)).trait orelse return false;
    for ((try q.trait(implemented.def)).items) |item| {
        if (q.kind(item) == .assoc_fn and q.name(item) == q.name(d)) return has(q, item, "track_caller");
    }
    return false;
}

/// Where a function reports its caller when it is called through a pointer: its own first token after the attributes.
pub fn definitionSite(q: *Worker, d: Def) rust.code.constants.Site {
    const place = q.db.crates[d.crate].row(d).place;
    return .{ .crate = d.crate, .origin = .{ .place = place, .token = q.src(d, place).tree.token(place.node) } };
}

pub const Dispatch = struct {
    vtables: @import("../code/virtual.zig").Registry = .{},
    resolved: std.AutoHashMapUnmanaged(T, T) = .empty,

    intrinsics: @import("../code/intrinsics.zig").Table = .empty,
    rules: std.AutoHashMapUnmanaged(Def, ?intrinsics.Rule) = .empty,
    providers: std.AutoHashMapUnmanaged(Symbol, Def) = .empty,
    indexed: bool = false,

    fn internal(self: *Dispatch, queue: anytype, key: T) anyerror!T {
        const q = queue.q;
        const f = queue.ts.get(key).fn_def;
        if (q.kind(f.def) != .fn_ or q.node(f.def) != .item_fn or q.node(f.def).item_fn.body != .none) return key;
        const owner = q.parent(f.def) orelse return key;
        if (q.kind(owner) != .foreign_mod or has(q, owner, "link") or has(q, f.def, "link_ordinal")) return key;
        const compiler_symbol = has(q, f.def, "rustc_std_internal_symbol");
        if (!self.indexed) {
            for (q.db.crates) |crate| {
                for (crate.rows.items(.kind), 0..) |kind, i| {
                    if (kind != .fn_) continue;
                    const d = try Def.init(crate.options.id, @intCast(i));
                    if (q.node(d) != .item_fn or q.node(d).item_fn.body == .none) continue;
                    const internal_symbol = has(q, d, "rustc_std_internal_symbol");
                    if (!internal_symbol and !has(q, d, "no_mangle")) continue;
                    const slot = try self.providers.getOrPut(queue.a, .{ .name = q.name(d), .internal = internal_symbol });
                    slot.value_ptr.* = if (slot.found_existing) Def.none else d;
                }
            }
            self.indexed = true;
        }
        const name = if (has(q, f.def, "link_name")) try q.symbol(try linkName(queue.scratch, q, f.def)) else q.name(f.def);
        const d = self.providers.get(.{ .name = name, .internal = compiler_symbol }) orelse {
            if (compiler_symbol) return error.GapInternalSymbol;
            return key;
        };
        if (d == Def.none) return error.DuplicateInternalSymbol;
        if (f.args != T.no_args or (try q.generics(d)).count() != 0) return error.GapGenericInternalSymbol;
        const decl = try queue.concrete((try q.signature(f.def)).sig, T.no_args);
        const impl = try queue.concrete((try q.signature(d)).sig, T.no_args);
        const a = queue.ts.get(decl).sig;
        const b = queue.ts.get(impl).sig;
        if (a.tys != b.tys or a.abi != b.abi or a.flags.variadic != b.flags.variadic) return error.GapInternalSymbolAbi;
        const result = try queue.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } });
        try self.resolved.put(queue.a, key, result);
        return result;
    }

    /// Reads a function item. Null for every callee that needs an instance.
    pub fn rule(self: *Dispatch, queue: anytype, callee: g.Operand) !?intrinsics.Rule {
        if (callee != .constant or queue.ts.tag(callee.constant.ty) != .fn_def) return null;
        const d = queue.ts.get(callee.constant.ty).fn_def.def;
        // Bounds and promotion items use a crate number past the session's.
        if (d.crate >= queue.q.db.crates.len) return null;
        const slot = try self.rules.getOrPut(queue.a, d);
        if (slot.found_existing) return slot.value_ptr.*;
        errdefer _ = self.rules.remove(d);
        slot.value_ptr.* = intrinsics.find(queue.q, d) catch |err| {
            if (err == error.GapIntrinsic) queue.out.fault = try std.fmt.allocPrint(queue.a, "GapIntrinsic {s}", .{queue.q.text(queue.q.name(d))});
            return err;
        };
        return slot.value_ptr.*;
    }

    pub fn intrinsic(self: *Dispatch, queue: anytype, key: T) !bool {
        const found = try self.rule(queue, .{ .constant = .{ .ty = key, .value = .zero_sized } }) orelse return false;
        if (found == .symbol) return false;
        if (try intrinsics.machine(queue.ts, found, key)) |op| try self.intrinsics.put(queue.a, key, op);
        return true;
    }

    /// The C library function that implements this item.
    pub fn symbol(self: *Dispatch, d: Def) ?[]const u8 {
        const found = (self.rules.get(d) orelse return null) orelse return null;
        return if (found == .symbol) found.symbol else null;
    }

    pub fn resolve(self: *Dispatch, queue: anytype, key: T) !T {
        const ts = queue.ts;
        if (ts.tag(key) != .fn_def or queue.closures.items.contains(key)) return key;
        const f = ts.get(key).fn_def;
        if (self.resolved.get(key)) |t| return t;
        if (queue.q.kind(f.def) != .assoc_fn) return self.internal(queue, key);
        const owner = queue.q.parent(f.def) orelse return error.MissingMethodOwner;
        if (queue.q.kind(owner) != .trait) return key;
        const params = ts.items(f.args);
        if (params.len != 0 and ts.tag(params[0].term()) == .dynamic) {
            _ = try self.interface(queue, params[0].term());
            if (!self.vtables.methods.contains(key)) return error.GapVirtualMethod;
            return key;
        }
        var infer = rust.types.infer.Table.init(queue.scratch, ts);
        defer infer.deinit();
        infer.erased = true;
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
        infer.erased = true;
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
            const signature = try queue.represent((try queue.q.signature(method.def)).sig, args);
            try registry.methods.put(queue.a, key.*, .{ .interface = object, .index = @intCast(i), .signature = signature, .location = has(queue.q, method.def, "track_caller") });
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
            if (!self.vtables.methods.get(key).?.location) try queue.addressed(entry.*, depth + 1);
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

// Empty and single-field environments retain closure identity only in function keys.

const A = std.mem.Allocator;
const g = rust.graph;
const Child = struct { body: g.Body, signature: T };

pub const Family = struct {
    items: std.AutoHashMapUnmanaged(T, Child) = .empty,
    positions: std.AutoHashMapUnmanaged(T, []const u32) = .empty,
    envs: std.AutoHashMapUnmanaged(T, T) = .empty,

    pub fn add(self: *Family, queue: anytype, typed: *const rust.typed.Typed, children: []const g.Body) !void {
        const ts = queue.ts;
        const a = queue.a;
        var captures: std.AutoHashMapUnmanaged(rust.ids.Def, []const rust.typed.Capture) = .empty;
        defer captures.deinit(a);
        for (typed.closures) |info| try captures.put(a, info.def, info.captures);
        for (children) |child| {
            if (child.args == 0 or child.locals.len <= child.args) return error.InvalidClosureBody;
            const receiver = ts.get(child.locals[1].ty);
            const closure_ty = if (receiver == .ref) receiver.ref.ty else child.locals[1].ty;
            const closure = ts.get(closure_ty);
            if (closure != .closure or closure.closure.def != child.owner) return error.InvalidClosureReceiver;
            const key = try ts.make(.{ .fn_def = .{ .def = child.owner, .args = closure.closure.args } });
            if (self.items.contains(key)) continue;
            const fields = captures.get(child.owner) orelse return error.GapClosureInfo;
            const env = switch (fields.len) {
                0 => T.unit,
                1 => try queue.represent(fields[0].ty, T.no_args),
                else => blk: {
                    const types = try a.alloc(T, fields.len);
                    const layouts = try queue.scratch.alloc(rust.layout.Layout, fields.len);
                    defer queue.scratch.free(layouts);
                    for (fields, types, layouts) |field, *t, *layout| {
                        t.* = try queue.represent(field.ty, T.no_args);
                        layout.* = try queue.layout.get(t.*);
                    }
                    const record = try ts.make(.{ .adt = .{ .def = child.owner, .args = closure.closure.args } });
                    var info = try rust.layout.record(a, layouts, .{});
                    // The backend packs register pairs in address order. Keep
                    // Rust offsets while translating declaration indices.
                    const order = try queue.scratch.alloc(u32, fields.len);
                    defer queue.scratch.free(order);
                    for (order, 0..) |*slot, i| slot.* = @intCast(i);
                    std.mem.sort(u32, order, info.offsets, struct {
                        fn less(offsets: []const u64, x: u32, y: u32) bool {
                            return offsets[x] < offsets[y];
                        }
                    }.less);
                    const offsets = try a.alloc(u64, fields.len);
                    const physical_types = try a.alloc(T, fields.len);
                    const positions = try a.alloc(u32, fields.len);
                    for (order, 0..) |logical, i| {
                        positions[logical] = @intCast(i);
                        physical_types[i] = types[logical];
                        offsets[i] = info.offsets[logical];
                    }
                    info.offsets = offsets;
                    try self.positions.put(a, closure_ty, positions);
                    try queue.records.put(a, record, .{ .fields = physical_types, .info = info, .c = false });
                    break :blk record;
                },
            };
            try self.envs.put(a, closure_ty, env);
            const parts = try a.alloc(rust.ty.Arg, child.args + 1);
            for (parts[0..child.args], child.locals[1..][0..child.args]) |*arg, local| arg.* = .of(.ty, try queue.represent(try self.physical(ts, local.ty), T.no_args));
            parts[child.args] = .of(.ty, try queue.represent(try self.physical(ts, child.locals[0].ty), T.no_args));
            const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(parts), .flags = .{}, .abi = .empty } });
            // A scoring lane drops the parent's arena before visiting the child.
            var body = child;
            if (child.promoted.len != 0 or child.asms.len != 0) return error.GapClosureData;
            inline for (.{ "locals", "blocks", "statements", "statement_origins", "operands", "targets", "annotations" }) |field| {
                const slice = @field(child, field);
                @field(body, field) = try a.dupe(std.meta.Elem(@TypeOf(slice)), slice);
            }
            const indices = self.positions.get(closure_ty) orelse &.{};
            const paths = try a.alloc(g.Projection, child.projections.len + @max(1, indices.len) * 3);
            @memcpy(paths[0..child.projections.len], child.projections);
            @memset(paths[child.projections.len..], .deref);
            for (indices, 0..) |idx, i| paths[child.projections.len + i * 3 + 1] = .{ .field = .{ .index = idx, .ty = fields[i].ty } };
            body.projections = paths;
            try self.items.put(a, key, .{ .body = body, .signature = sig });
        }
    }

    pub fn reorder(self: *Family, a: A, ts: rust.ty.Types, ag: @FieldType(g.Rvalue, "aggregate"), operands: []g.Operand) !void {
        if (ag.kind != .closure or ag.fields.len < 2) return;
        const cl = ag.kind.closure;
        const ty = try ts.make(.{ .closure = .{ .def = cl.def, .args = cl.args } });
        const positions = self.positions.get(ty) orelse return error.GapClosureInfo;
        if (positions.len != ag.fields.len) return error.InvalidClosureLayout;
        const values = operands[ag.fields.start..][0..ag.fields.len];
        const source = try a.dupe(g.Operand, values);
        defer a.free(source);
        for (source, positions) |op, i| values[i] = op;
    }

    pub fn aggregate(self: *Family, ts: rust.ty.Types, ag: @FieldType(g.Rvalue, "aggregate")) !g.Rvalue {
        const cl = ag.kind.closure;
        const ty = try ts.make(.{ .closure = .{ .def = cl.def, .args = cl.args } });
        const t = self.envs.get(ty) orelse return error.GapClosureInfo;
        if (ts.tag(t) != .adt or ts.get(t).adt.def != cl.def) return error.InvalidClosureLayout;
        return .{ .aggregate = .{ .kind = .{ .adt = .{ .def = cl.def, .args = cl.args, .variant = 0 } }, .fields = ag.fields } };
    }

    pub fn physical(self: *Family, ts: rust.ty.Types, t: T) !T {
        if (self.envs.count() == 0) return t;
        if (self.envs.get(t)) |env| return env;
        const k = ts.get(t);
        if (k == .ref) {
            var r = k.ref;
            r.ty = self.envs.get(r.ty) orelse return t;
            return ts.make(.{ .ref = r });
        }
        return t;
    }

    pub fn place(self: *Family, ts: rust.ty.Types, b: g.Body, p: g.Place) !g.Place {
        if (p.path.len == 0 or @backingInt(p.local) != 1 or b.args == 0) return p;
        const receiver = b.locals[1].ty;
        const r = ts.get(receiver);
        const closure_ty = if (r == .ref) r.ref.ty else receiver;
        if (!self.envs.contains(closure_ty) or ts.get(closure_ty).closure.def != b.owner) return p;
        const path = b.projection(p);
        const first: u32 = @intFromBool(r == .ref);
        if (first == 1 and path[0] != .deref) return error.GapCaptureProjection;
        if (path.len == first) return p;
        if (path[first] != .field) return error.GapCaptureProjection;
        const field = path[first].field.index;
        var result = p;
        if (self.positions.get(closure_ty)) |positions| {
            if (field >= positions.len or path.len > first + 2 or (path.len == first + 2 and path[first + 1] != .deref)) return error.GapCaptureProjection;
            result.path.start = @intCast(b.projections.len - (positions.len - field) * 3 + (1 - first));
        } else if (field != 0) return error.GapCaptureProjection else if (first == 0) {
            result.path.start += 1;
            result.path.len -= 1;
        } else if (path.len == 2) result.path.len = 1 else if (path[2] == .deref and path.len == 3) {
            result.path = .{ .start = @intCast(b.projections.len - 2), .len = 2 };
        } else return error.GapCaptureProjection;
        return result;
    }
};

const Def = rust.ids.Def;
const Item = @FieldType(@FieldType(g.Constant, "value"), "item");

pub const Promotions = struct {
    ids: std.AutoHashMapUnmanaged(Item, Def) = .empty,

    pub fn put(self: *Promotions, q: anytype, body: g.Body, ref: T, item: Item, args: T) anyerror!Def {
        var key = item;
        key.args = args;
        if (self.ids.get(key)) |id| return id;
        const index = key.promoted orelse return error.InvalidPromotion;
        if (index >= body.promoted.len or key.def != body.owner) return error.InvalidPromotion;
        const b = body.promoted[index];
        if (b.blocks.len != 1 or b.blocks[0].terminator != .return_ or b.statements.len != 2 or b.locals.len != 2) return error.GapPromotionBody;
        const init = b.statements[0];
        const ret = b.statements[1];
        if (init != .assign or ret != .assign or ret.assign.value != .ref or ret.assign.place.local != .ret or ret.assign.place.path.len != 0) return error.GapPromotionBody;
        const borrow = ret.assign.value.ref;
        if (borrow.kind != .shared or borrow.place.path.len != 0 or @backingInt(borrow.place.local) != 1 or !std.meta.eql(borrow.place, init.assign.place)) return error.GapPromotionBody;
        const ty = try q.represent(b.locals[1].ty, args);
        if (q.ts.tag(ref) != .ref or q.ts.get(ref).ref.ty != ty) return error.InvalidPromotion;
        const info = try q.layout.get(ty);
        if (info.metadata != .none or info.size > std.math.maxInt(u32)) return error.GapPromotionLayout;
        const bytes = try q.scratch.alloc(u8, @intCast(info.size));
        defer q.scratch.free(bytes);
        @memset(bytes, 0);
        switch (init.assign.value) {
            .use => |op| try write(q, op, bytes, ty),
            .aggregate => |ag| {
                const fields = try rust.code.range(g.Operand, b.operands, ag.fields);
                switch (q.ts.get(ty)) {
                    .array => |array| {
                        const stride = (try q.layout.get(array.elem)).size;
                        if (ag.kind != .array or @as(u128, stride) * fields.len != bytes.len) return error.InvalidPromotion;
                        for (fields, 0..) |op, i| try write(q, op, bytes[i * stride ..][0..stride], array.elem);
                    },
                    .tuple => |tuple| {
                        const elems = q.ts.items(tuple.elems);
                        if (ag.kind != .tuple or elems.len != fields.len or info.offsets.len != fields.len) return error.InvalidPromotion;
                        for (elems, fields, info.offsets) |elem, op, off| {
                            const len = (try q.layout.get(elem.term())).size;
                            if (off > bytes.len or len > bytes.len - off) return error.InvalidPromotion;
                            try write(q, op, bytes[off..][0..len], elem.term());
                        }
                    },
                    else => return error.GapPromotionLayout,
                }
            },
            else => return error.GapPromotionBody,
        }
        // This crate index lies outside the closed session and never enters queries.
        const id = try Def.init(@fromBackingInt(@intCast(q.q.db.crates.len)), self.ids.count());
        try q.pool.immutable(id, bytes, info.alignment);
        try self.ids.put(q.a, key, id);
        return id;
    }

    fn write(q: anytype, op: g.Operand, bytes: []u8, ty: T) !void {
        if (op != .constant or op.constant.ty != ty) return error.GapPromotedOperand;
        if (ty == T.unit and op.constant.value == .zero_sized) return;
        if (q.ts.tag(ty) != .prim or op.constant.value != .term or bytes.len > 16) return error.GapPromotedRelocation;
        const term = q.ts.get(op.constant.value.term);
        if (term != .ct_int or term.ct_int.ty != ty) return error.GapPromotedOperand;
        var buf: [16]u8 = undefined;
        const n = term.ct_int;
        inline for (.{ n.w0, n.w1, n.w2, n.w3 }, 0..) |w, i| std.mem.writeInt(u32, buf[i * 4 ..][0..4], w, .little);
        @memcpy(bytes, buf[0..bytes.len]);
    }
};

pub fn thunk(a: std.mem.Allocator, ts: rust.ty.Types, signature: rust.ty.Sig, symbol: u32, opts: rust.code.calls.Options) !ssa.Function {
    if (ts.tag(signature) != .sig) return error.InvalidSignature;
    const sig = ts.get(signature).sig;
    if (sig.abi == .empty or sig.abi != opts.c_abi) return error.GapAbi;
    if (sig.flags.variadic) return error.GapForeignVariadic;
    const types = ts.items(sig.tys);
    if (types.len == 0) return error.InvalidSignature;
    for (types) |arg| if (arg.sort != .ty) return error.InvalidSignature;
    const result = types[types.len - 1].term();
    var plan = try abi.Plan.init(ts, result, true, opts);
    for (types[0 .. types.len - 1]) |param| try plan.add(ts, param.term());
    const physical = plan.signature();
    var b = try ssa.SsaBuilder.init(a, "", physical.params, physical.result);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    // Both sides follow one convention, so every register passes through unread.
    var args: [ssa.MAX_PARAMS]ssa.ValueId = undefined;
    const pair = physical.result.isPair();
    if (pair) args[0] = try b.stackAlloc(16, 16);
    const forwarded = args[@intFromBool(pair)..][0..physical.params.len];
    for (forwarded, 0..) |*arg, i| arg.* = try b.param(@intCast(i));
    // The callee owns its argument area, so it gets a copy and not the caller's.
    if (plan.bytes() != 0) {
        const size = std.mem.alignForward(u32, plan.bytes(), 8);
        const in = try b.argumentArea(.incoming, size);
        const out = try b.argumentArea(.outgoing, size);
        var at: u32 = 0;
        while (at < size) : (at += 8) try b.store64(out, try b.load64(in, at), at);
    }
    const address = try b.externAddr(symbol);
    const value = try b.invoke(.{ .indirect = address }, physical, args[0 .. forwarded.len + @intFromBool(pair)]);
    if (result == rust.ty.Ty.never) {
        try b.trap();
    } else {
        try b.ret(if (physical.result == .void) null else if (pair) args[0] else value);
    }
    return b.finish();
}

/// The import spelling of a foreign item: `library!name` when its block links a framework.
pub fn importName(a: std.mem.Allocator, q: *rust.session.Database.Worker, block: rust.ids.Def, d: rust.ids.Def) ![]const u8 {
    const name = try linkName(a, q, d);
    if (std.mem.findScalar(u8, name, '!') != null) return error.GapForeignName;
    const framework = try linkedFramework(a, q, block) orelse return name;
    return std.fmt.allocPrint(a, "/System/Library/Frameworks/{0s}.framework/{0s}!{1s}", .{ framework, name });
}

// A framework's install path follows from its name. Every other kind needs a library search.
fn linkedFramework(a: std.mem.Allocator, q: *rust.session.Database.Worker, block: rust.ids.Def) !?[]const u8 {
    var result: ?[]const u8 = null;
    for (q.attrs(block)) |place| {
        const home = q.db.crates[block.crate];
        const tree = &q.src(block, place).tree;
        if (tree.tag(place.node) != .attr) continue;
        const attr = tree.as(.attr, place.node);
        const segments = tree.list(tree.as(.path, attr.path).segments);
        if (segments.len != 1) continue;
        const v = home.view(place.buffer);
        if (!std.mem.eql(u8, v.word(@backingInt(tree.token(segments[0]))), "link")) continue;
        var i = @backingInt(attr.args.start);
        const end = @backingInt(attr.args.end);
        if (result != null or end - i < 2 or v.tokens.tags[i] != .l_paren or v.mate[i] + 1 != end) return error.GapLinkedLibrary;
        i += 1;
        var name: ?[]const u8 = null;
        var framework = false;
        while (i + 1 < end) : (i += 4) {
            if (i + 3 >= end or v.tokens.tags[i + 1] != .eq) return error.GapLinkedLibrary;
            const value = try @import("../names/builtin.zig").decode(a, v, i + 2);
            const key = v.word(i);
            if (std.mem.eql(u8, key, "name")) {
                name = value;
            } else if (std.mem.eql(u8, key, "kind") and std.mem.eql(u8, value, "framework")) {
                framework = true;
            } else return error.GapLinkedLibrary;
            if (i + 4 < end and v.tokens.tags[i + 3] != .comma) return error.GapLinkedLibrary;
        }
        const found = name orelse return error.GapLinkedLibrary;
        if (!framework or found.len == 0 or std.mem.findAny(u8, found, "/!\x00") != null) return error.GapLinkedLibrary;
        result = found;
    }
    return result;
}

pub fn linkName(a: std.mem.Allocator, q: *rust.session.Database.Worker, d: rust.ids.Def) ![]const u8 {
    var result: ?[]const u8 = null;
    for (q.attrs(d)) |place| {
        const home = q.db.crates[d.crate];
        const tree = &q.src(d, place).tree;
        if (tree.tag(place.node) != .attr) continue;
        const attr = tree.as(.attr, place.node);
        const segments = tree.list(tree.as(.path, attr.path).segments);
        if (segments.len != 1) continue;
        const v = home.view(place.buffer);
        if (!std.mem.eql(u8, v.word(@backingInt(tree.token(segments[0]))), "link_name")) continue;
        const i = @backingInt(attr.args.start);
        if (result != null or @backingInt(attr.args.end) - i != 2 or v.tokens.tags[i] != .eq) return error.GapForeignName;
        const name = try @import("../names/builtin.zig").decode(a, v, i + 1);
        if (name.len == 0 or name[0] == 1 or std.mem.indexOfScalar(u8, name, 0) != null) return error.GapForeignName;
        result = name;
    }
    return result orelse q.text(q.name(d));
}

test "rust.code a framework import reaches the library its block names" {
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    const t = std.testing;
    const head =
        \\#![feature(no_core,lang_items)]
        \\#![no_core]
        \\#![no_main]
        \\#[lang="pointee_sized"] pub trait PointeeSized {}
        \\#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
        \\#[lang="sized"] pub trait Sized: MetaSized {}
        \\
    ;
    const tail =
        \\ unsafe extern "C" { #[link_name="CFStringConvertEncodingToWindowsCodepage"] fn page(x:u32)->i32; }
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { unsafe { page(134217984) } }
    ;
    inline for (.{
        .{ "#[link(name=\"CoreFoundation\", kind=\"framework\")]", null },
        .{ "#[link(kind=\"framework\", name=\"CoreFoundation\",)]", null },
        .{ "#[link(name=\"z\")]", error.GapLinkedLibrary },
        .{ "#[link(name=\"CoreFoundation\", kind=\"static\")]", error.GapLinkedLibrary },
        .{ "#[link(kind=\"framework\")]", error.GapLinkedLibrary },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const mono = @import("mod.zig");
        var out: mono.Product = .{};
        errdefer std.debug.print("{s}: {?s}\n", .{ case[0], out.fault });
        const answer = mono.single(a, head ++ case[0] ++ tail, null, &out);
        if (@as(?anyerror, case[1])) |fault| {
            try t.expectError(fault, answer);
            continue;
        }
        try answer;
        try t.expectEqualStrings("/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation!CFStringConvertEncodingToWindowsCodepage", out.module.extern_syms.items[0]);
        var code = try @import("../../codegen/aarch64.zig").compileForTest(a, &out.module);
        var image = try @import("../../codegen/jit.zig").JitArena.load(a, &code);
        defer image.deinit();
        const run = try image.getFn(*const fn () callconv(.c) i32, out.entry);
        try t.expectEqual(65001, run());
    }
}
// Code emits symbolic addresses as pool offsets. Classify them before
// native caching so writable addresses always carry a global relocation.
pub const Globals = struct {
    const Init = struct { offset: u32, size: u32, bits: u64 };
    entries: std.AutoArrayHashMapUnmanaged(u32, Init) = .empty,
    end: u32 = 0,

    pub fn bind(self: *Globals, queue: anytype, d: Def, depth: u32) anyerror!void {
        if (has(queue.q, d, "thread_local")) return error.GapThreadLocal;
        if (has(queue.q, d, "linkage")) return error.GapLinkage;
        const node = queue.q.node(d);
        if (node != .item_static or node.item_static.value == .none) return error.GapForeignStatic;
        const writable = node.item_static.flags.is_mut;
        if (writable and queue.program != null) return error.MutableStaticInConstant;
        if (queue.pool.statics.contains(d)) return;
        errdefer if (queue.out.constant == Def.none) {
            queue.out.constant = d;
        };
        if (depth >= 128) return error.ConstantDepth;
        const body = try queue.graph(d, T.no_args);
        const bits = try queue.scalar(body, T.no_args, depth + 1);
        const int = try rust.code.Integer.of(queue.ts, body.locals[0].ty);
        const size: u32 = @max(1, int.bits / 8);
        var bytes: [16]u8 = undefined;
        std.mem.writeInt(u128, &bytes, bits, .little);
        try queue.pool.immutable(d, bytes[0..size], size);
        if (writable) {
            const start = std.mem.alignForward(u64, self.end, size);
            if (start + size > std.math.maxInt(u32)) return error.GlobalsTooLarge;
            self.end = @intCast(start + size);
            try self.entries.put(queue.a, queue.pool.statics.get(d).?.offset, .{ .offset = @intCast(start), .size = size, .bits = @truncate(bits) });
        }
    }

    pub fn relocate(self: *const Globals, f: *ssa.Function) void {
        if (self.end == 0) return;
        for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.rhs)) |*op, *lhs, *rhs| {
            if (op.* != .str_ptr) continue;
            const entry = self.entries.get(lhs.*) orelse continue;
            op.* = .global_addr;
            lhs.* = entry.offset;
            rhs.* = ssa.NONE;
        }
    }

    pub fn initialize(self: *const Globals, b: *ssa.SsaBuilder) !void {
        for (self.entries.values()) |v| {
            if (v.bits == 0) continue;
            const ptr = try b.globalAddr(v.offset);
            const val = try b.constU64(v.bits);
            switch (v.size) {
                1 => try b.store8(ptr, val, 0),
                2 => try b.store16(ptr, val, 0),
                4 => try b.store32(ptr, val, 0),
                8 => try b.store64(ptr, val, 0),
                else => return error.InvalidGlobalWidth,
            }
        }
    }
};
