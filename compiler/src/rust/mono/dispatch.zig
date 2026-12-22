const abi = @import("../code/abi.zig");
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const rust = @import("../mod.zig");
const T = rust.ty.Term;
const Worker = rust.session.Database.Worker;
const Solver = rust.types.solve.Solver(*Worker);
const intrinsics = @import("intrinsics.zig");
const Symbol = struct { name: rust.ids.Symbol, kind: enum { hook, internal, exported } };

/// `def` is none when the program defines the symbol twice.
const Provider = struct { def: Def, weak: bool };

const has = @import("../items/data.zig").hasAttribute;

/// How `#[linkage]` places a definition. A weak one gives way to another definition of its symbol.
/// The program is one module that exports no names, so nothing outside can replace it.
pub fn linkage(q: *Worker, d: Def) enum { external, weak, other } {
    if (!has(q, d, "linkage")) return .external;
    var space: [512]u8 = undefined;
    var fixed = std.heap.FixedBufferAllocator.init(&space);
    const text = (attributeText(fixed.allocator(), q, d, "linkage") catch null) orelse return .other;
    if (std.mem.eql(u8, text, "weak")) return .weak;
    return if (std.mem.eql(u8, text, "external")) .external else .other;
}

/// The symbol that a function with a body defines for declarations elsewhere.
fn defined(q: *Worker, d: Def) !?Symbol {
    if (has(q, d, "panic_handler")) return .{ .name = try q.symbol("panic_impl"), .kind = .hook };
    if (has(q, d, "rustc_std_internal_symbol")) return .{ .name = q.name(d), .kind = .internal };
    return if (has(q, d, "no_mangle")) .{ .name = q.name(d), .kind = .exported } else null;
}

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
    resolved: IdMap(T, T) = .empty,

    intrinsics: @import("../code/intrinsics.zig").Table = .empty,
    rules: IdMap(Def, ?intrinsics.Rule) = .empty,
    providers: IdMap(Symbol, Provider) = .empty,
    /// Declarations whose provider has another signature, or needs no code (null).
    forwards: IdMap(T, ?T) = .empty,
    /// Foreign declarations of a language item, which another crate defines.
    hooks: IdMap(Def, rust.ids.Symbol) = .empty,
    indexed: bool = false,

    /// The library's own definition of a runtime symbol that the program does not define.
    fn fallback(queue: anytype, wanted: Symbol) !Symbol {
        const name = queue.q.text(wanted.name);
        const start = "__rust_";
        if (wanted.kind != .internal or !std.mem.startsWith(u8, name, start)) return wanted;
        return .{ .name = try queue.q.symbol(try std.mem.concat(queue.scratch, u8, &.{ "__rdl_", name[start.len..] })), .kind = .internal };
    }

    fn internal(self: *Dispatch, queue: anytype, key: T) anyerror!T {
        const q = queue.q;
        const f = queue.ts.get(key).fn_def;
        if (q.kind(f.def) != .fn_ or q.node(f.def) != .item_fn) return key;
        const replaceable: ?Symbol = if (q.node(f.def).item_fn.body == .none) null else blk: {
            if (linkage(q, f.def) != .weak) return key;
            break :blk try defined(q, f.def) orelse return key;
        };
        if (replaceable == null) {
            const owner = q.parent(f.def) orelse return key;
            if (q.kind(owner) != .foreign_mod or has(q, owner, "link") or has(q, f.def, "link_ordinal")) return key;
        }
        if (!self.indexed) {
            for (q.db.crates) |crate| {
                for (crate.langItems()) |item| {
                    const parent = crate.row(item.def).parent;
                    if (parent != Def.none and crate.row(parent).kind == .foreign_mod) try self.hooks.put(queue.a, item.def, item.name);
                }
                for (crate.rows.items(.kind), 0..) |kind, i| {
                    if (kind != .fn_) continue;
                    const d = try Def.init(crate.options.id, @intCast(i));
                    if (q.node(d) != .item_fn or q.node(d).item_fn.body == .none) continue;
                    const found = try defined(q, d) orelse continue;
                    const weak = linkage(q, d) == .weak;
                    const slot = try self.providers.getOrPut(queue.a, found);
                    if (!slot.found_existing or (slot.value_ptr.weak and !weak)) {
                        slot.value_ptr.* = .{ .def = d, .weak = weak };
                    } else if (!weak) slot.value_ptr.def = Def.none;
                }
            }
            self.indexed = true;
        }
        const wanted: Symbol = replaceable orelse if (self.hooks.get(f.def)) |item| .{ .name = item, .kind = .hook } else .{
            .name = if (has(q, f.def, "link_name")) try q.symbol(try linkName(queue.scratch, q, f.def)) else q.name(f.def),
            .kind = if (has(q, f.def, "rustc_std_internal_symbol")) .internal else .exported,
        };
        const provider = self.providers.get(wanted) orelse self.providers.get(try fallback(queue, wanted)) orelse return switch (wanted.kind) {
            .hook => error.GapRuntimeHook,
            .internal => if (std.mem.eql(u8, q.text(wanted.name), "__rust_no_alloc_shim_is_unstable_v2")) {
                // The library calls it to show that the compiler supplies the allocator symbols.
                try self.forwards.put(queue.a, key, null);
                return key;
            } else error.GapInternalSymbol,
            .exported => key,
        };
        const d = provider.def;
        if (d == Def.none) return error.DuplicateInternalSymbol;
        if (d == f.def) return key;
        if (f.args != T.no_args or (try q.generics(d)).count() != 0) return error.GapGenericInternalSymbol;
        const decl = try queue.concrete((try q.signature(f.def)).sig, T.no_args);
        const impl = try queue.concrete((try q.signature(d)).sig, T.no_args);
        const a = queue.ts.get(decl).sig;
        const b = queue.ts.get(impl).sig;
        if (a.flags.variadic or b.flags.variadic) return error.GapInternalSymbolAbi;
        const result = try queue.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } });
        if (a.tys != b.tys or a.abi != b.abi) {
            // A symbol joins the two sides by registers alone.
            try self.forwards.put(queue.a, key, result);
            return key;
        }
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
        if (try intrinsics.machine(queue, found, key)) |op| try self.intrinsics.bind(queue.a, key, op);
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
        if (try @import("callable.zig").find(queue, key)) return key;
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
        // The native ABI stores only method displacements. Drop and layout metadata must never be
        // interpreted as relative function pointers, and a supertrait's own table has a reader
        // only in an upcast, which `cast` refuses.
        var methods: std.ArrayList(rust.types.select.Instance) = .empty;
        defer methods.deinit(queue.scratch);
        for (slots) |slot| switch (slot) {
            .method => |m| try methods.append(queue.scratch, m),
            .drop, .size, .alignment, .super_vptr => {},
        };
        if (methods.items.len == 0) return error.GapEmptyVtable;
        const keys = try queue.a.alloc(T, methods.items.len);
        for (methods.items, keys, 0..) |method, *key, i| {
            const args = try queue.concrete(method.args, T.no_args);
            key.* = try ts.make(.{ .fn_def = .{ .def = method.def, .args = args } });
            const signature = try queue.represent((try queue.q.signature(method.def)).sig, args);
            const declared = ts.get(signature).sig;
            const owned = ts.items(declared.tys)[0].term() == object;
            const taken = if (owned) by: {
                const types = try queue.scratch.dupe(rust.ty.Arg, ts.items(declared.tys));
                types[0] = .of(.ty, try ts.make(.{ .ptr = .{ .ty = object, .mutability = .mut } }));
                break :by try ts.make(.{ .sig = .{ .tys = try ts.list(types), .flags = declared.flags, .abi = declared.abi } });
            } else signature;
            try registry.methods.put(queue.a, key.*, .{ .interface = object, .index = @intCast(i), .signature = taken, .owned = owned, .location = has(queue.q, method.def, "track_caller") });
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
            const method = self.vtables.methods.get(key).?;
            if (method.owned and method.location) return error.GapOwnedCallerLocation;
            entry.* = if (method.owned) try @import("callable.zig").byValue(queue, item, source) else try self.resolve(queue, item);
            try queue.demand(entry.*, depth + 1);
            if (!method.location) try queue.addressed(entry.*, depth + 1);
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
            .null_pointer => queue.q.lang(.panic_null_pointer_dereference),
            .div_by_zero => queue.q.lang(.panic_const_div_by_zero),
            .rem_by_zero => queue.q.lang(.panic_const_rem_by_zero),
            .overflow_neg => queue.q.lang(.panic_const_neg_overflow),
            .overflow => |op| switch (op) {
                inline .add, .sub, .mul, .div, .rem, .shl, .shr => |known| queue.q.lang(@field(@import("../types/query.zig").LangItem, "panic_const_" ++ @tagName(known) ++ "_overflow")),
                .bit_xor, .bit_and, .bit_or, .eq, .lt, .le, .ne, .ge, .gt, .cmp, .offset => return error.InvalidOverflowCheck,
            },
            .invalid_enum => return error.GapInvalidValuePanic,
            .resumed_after_return, .resumed_after_drop, .resumed_after_panic => return error.GapResumePanic,
        } orelse return error.GapPanicRuntime;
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
                try queue.ids.put(queue.a, key, .{ .id = n, .signature = target.signature, .location = target.location });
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

pub fn bounds(a: std.mem.Allocator, target: ssa.FnId, location: bool) !ssa.Function {
    const n = 2 + @as(usize, @intFromBool(location));
    var b = try ssa.SsaBuilder.init(a, "", (&[_]ssa.IrType{ .u64, .u64, .u64 })[0..n], .void);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const words = [_]ssa.ValueId{ try b.param(1), try b.param(0), if (location) try b.param(2) else ssa.NONE };
    _ = try b.call(target, .void, words[0..n]);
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
        .unwind_terminate => {},
        .yield, .false_edge, .false_unwind, .unwind_resume => return error.InvalidLoweredTerminator,
    };
    return live;
}

// Empty and single-field environments retain closure identity only in function keys.

const A = std.mem.Allocator;
const g = rust.graph;
const Child = struct { body: g.Body, signature: T };

/// The bodies that flow builds for the closures inside an item, found by the item a call names.
pub const Family = struct {
    items: IdMap(T, Child) = .empty,

    pub fn add(self: *Family, queue: anytype, children: []const g.Body) !void {
        const ts = queue.ts;
        const a = queue.a;
        for (children) |child| {
            if (child.args == 0 or child.locals.len <= child.args) return error.InvalidClosureBody;
            const receiver = ts.get(child.locals[1].ty);
            const closure = if (receiver == .ref) ts.get(receiver.ref.ty) else receiver;
            if (closure != .closure or closure.closure.def != child.owner) return error.InvalidClosureReceiver;
            const key = try ts.make(.{ .fn_def = .{ .def = child.owner, .args = closure.closure.args } });
            if (self.items.contains(key)) continue;
            const parts = try a.alloc(rust.ty.Arg, child.args + 1);
            for (parts[0..child.args], child.locals[1..][0..child.args]) |*arg, local| arg.* = .of(.ty, try queue.represent(local.ty, T.no_args));
            parts[child.args] = .of(.ty, try queue.represent(child.locals[0].ty, T.no_args));
            const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(parts), .flags = .{}, .abi = .empty } });
            // A scoring lane drops the parent's arena before visiting the child.
            var body = child;
            if (child.promoted.len != 0 or child.asms.len != 0) return error.GapClosureData;
            inline for (.{ "locals", "blocks", "statements", "statement_origins", "operands", "projections", "targets", "annotations" }) |field| {
                const slice = @field(child, field);
                @field(body, field) = try a.dupe(std.meta.Elem(@TypeOf(slice)), slice);
            }
            try self.items.put(a, key, .{ .body = body, .signature = sig });
        }
    }
};

const Def = rust.ids.Def;
const Item = @FieldType(@FieldType(g.Constant, "value"), "item");

/// Calls the function that defines a declared symbol. Both sides must use the same registers.
pub fn forward(a: std.mem.Allocator, ts: rust.ty.Types, declared: rust.ty.Sig, c: bool, target: ?rust.code.calls.Instance, opts: rust.code.calls.Options) !ssa.Function {
    const outer = try registers(a, ts, declared, c, opts);
    var b = try ssa.SsaBuilder.init(a, "", outer.params, outer.result);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const to = target orelse {
        if (outer.params.len != 0 or outer.result != .void) return error.GapInternalSymbolAbi;
        try b.ret(null);
        return b.finish();
    };
    const inner = try registers(a, ts, to.signature, ts.get(to.signature).sig.abi != .empty, opts);
    if (to.location or !std.mem.eql(ssa.IrType, outer.params, inner.params) or outer.result != inner.result) return error.GapInternalSymbolAbi;
    var args: [ssa.MAX_PARAMS]ssa.ValueId = undefined;
    for (args[0..outer.params.len], 0..) |*arg, i| arg.* = try b.param(@intCast(i));
    const value = try b.invoke(.{ .direct = to.id }, inner, args[0..outer.params.len]);
    const types = ts.items(ts.get(declared).sig.tys);
    if (types[types.len - 1].term() == T.never) try b.trap() else try b.ret(if (outer.result == .void) null else value);
    return b.finish();
}

fn registers(a: std.mem.Allocator, ts: rust.ty.Types, signature: rust.ty.Sig, c: bool, opts: rust.code.calls.Options) !ssa.Signature {
    const types = ts.items(ts.get(signature).sig.tys);
    var plan = try abi.Plan.init(ts, types[types.len - 1].term(), c, opts);
    for (types[0 .. types.len - 1]) |t| try plan.add(ts, t.term());
    const result = plan.signature();
    // Words past the registers and a result in memory need a copy.
    if (plan.bytes() != 0 or result.result.isPair() or plan.count != result.params.len) return error.GapInternalSymbolAbi;
    return .{ .params = try a.dupe(ssa.IrType, result.params), .result = result.result };
}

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
    return try attributeText(a, q, d, "link_name") orelse q.text(q.name(d));
}

/// The string of `#[key = "..."]`.
fn attributeText(a: std.mem.Allocator, q: *rust.session.Database.Worker, d: rust.ids.Def, key: []const u8) !?[]const u8 {
    var result: ?[]const u8 = null;
    for (q.attrs(d)) |place| {
        const home = q.db.crates[d.crate];
        const tree = &q.src(d, place).tree;
        if (tree.tag(place.node) != .attr) continue;
        const attr = tree.as(.attr, place.node);
        const segments = tree.list(tree.as(.path, attr.path).segments);
        if (segments.len != 1) continue;
        const v = home.view(place.buffer);
        if (!std.mem.eql(u8, v.word(@backingInt(tree.token(segments[0]))), key)) continue;
        const i = @backingInt(attr.args.start);
        if (result != null or @backingInt(attr.args.end) - i != 2 or v.tokens.tags[i] != .eq) return error.GapForeignName;
        const name = try @import("../names/builtin.zig").decode(a, v, i + 1);
        if (name.len == 0 or name[0] == 1 or std.mem.indexOfScalar(u8, name, 0) != null) return error.GapForeignName;
        result = name;
    }
    return result;
}

test "rust.code a weak definition gives way to another definition of its symbol" {
    const dispatch = @import("../code/dispatch.zig");
    const weak = "mod w {#[linkage=\"weak\"] #[unsafe(no_mangle)] pub extern \"C\" fn pick()->i32{37}} unsafe extern \"C\" {fn pick()->i32;}";
    try dispatch.expectSource(weak ++ " fn f()->i32{if w::pick()==37 {unsafe{pick()}} else {0}}", 37);
    const strong = "mod s {#[unsafe(no_mangle)] pub extern \"C\" fn pick()->i32{41}}";
    try dispatch.expectSource(weak ++ strong ++ " fn f()->i32{if w::pick()==41 {unsafe{pick()}} else {0}}", 41);
    try dispatch.expectSource(strong ++ weak ++ " fn f()->i32{if w::pick()==41 {unsafe{pick()}} else {0}}", 41);
    try std.testing.expectError(error.GapLinkage, dispatch.expectSource("#[linkage=\"available_externally\"] fn g()->i32{37} fn f()->i32{g()}", 37));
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
