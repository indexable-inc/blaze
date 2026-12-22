const abi = @import("../code/abi.zig");
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ty = @import("../types/ty.zig");
const items = @import("../items/mod.zig");
const solving = @import("../types/mod.zig");
const ids = @import("../ids.zig");
const code = @import("../code/lower.zig");
const g = @import("../flow/graph.zig");
const T = ty.Term;
const Worker = items.CrateDatabase.Worker;
const Solver = solving.solve.Solver(*Worker);
const intrinsics = @import("intrinsics.zig");
const Interface = @import("../code/virtual.zig").Interface;
const callable = @import("callable.zig");
const Symbol = struct { name: ids.Symbol, kind: enum { hook, internal, exported } };

/// `def` is none when the program defines the symbol twice.
const Provider = struct { def: Def, weak: bool };

const items_data = @import("../items/data.zig");
const has = items_data.hasAttribute;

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
    return if (exported(q, d)) |name| .{ .name = name, .kind = .exported } else null;
}

/// The symbol that `#[export_name]` gives a definition, or `#[no_mangle]` leaves it.
pub fn exported(q: *Worker, d: Def) ?ids.Symbol {
    return q.db.crates[d.crate].metadata.items[d.index].export_name orelse if (has(q, d, "no_mangle")) q.name(d) else null;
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
pub fn definitionSite(q: *Worker, d: Def) code.constants.Site {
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
    hooks: IdMap(Def, ids.Symbol) = .empty,
    indexed: bool = false,

    /// The library's own definition of a runtime symbol that the program does not define.
    fn fallback(queue: anytype, wanted: Symbol) !Symbol {
        const name = queue.q.text(wanted.name);
        const start = "__rust_";
        if (wanted.kind != .internal or !std.mem.startsWith(u8, name, start)) return wanted;
        return .{ .name = try queue.q.symbol(try std.mem.concat(queue.scratch, u8, &.{ "__rdl_", name[start.len..] })), .kind = .internal };
    }

    /// Std links one runtime for each thing a panic can do, and both define the same symbols.
    /// The runtime itself says which it is, in the feature that its users must name.
    fn panicRuntime(q: *Worker, crate: anytype, panic: anytype) !enum { none, chosen, other } {
        const root = crate.rootModule() orelse return .none;
        if (!has(q, root, "panic_runtime")) return .none;
        const feature = items_data.feature(q, root, "unstable") orelse return error.GapPanicRuntime;
        return if (std.mem.eql(u8, feature, switch (panic) {
            .abort => "panic_abort",
            .unwind => "panic_unwind",
        })) .chosen else .other;
    }

    fn index(self: *Dispatch, queue: anytype) !void {
        if (self.indexed) return;
        const q = queue.q;
        for (q.db.crates) |crate| {
            const runtime = try panicRuntime(q, crate, queue.panic);
            for (crate.langItems()) |item| {
                const parent = crate.row(item.def).parent;
                if (parent != Def.none and crate.row(parent).kind == .foreign_mod) try self.hooks.put(queue.a, item.def, item.name);
            }
            for (crate.rows.items(.kind), 0..) |kind, i| {
                if (kind != .fn_ and kind != .static) continue;
                const d = try Def.init(crate.options.id, @intCast(i));
                switch (q.node(d)) {
                    .item_fn => |x| if (x.body == .none) continue,
                    .item_static => |x| if (x.value == .none) continue,
                    else => continue,
                }
                const found = try defined(q, d) orelse continue;
                if (runtime == .other) continue;
                const weak = linkage(q, d) == .weak;
                const slot = try self.providers.getOrPut(queue.a, found);
                if (!slot.found_existing or (slot.value_ptr.weak and !weak)) {
                    slot.value_ptr.* = .{ .def = d, .weak = weak };
                } else if (!weak) slot.value_ptr.def = Def.none;
            }
        }
        self.indexed = true;
    }

    /// The function that defines a runtime routine for code that names it by symbol alone.
    pub fn routine(self: *Dispatch, queue: anytype, name: []const u8) !?Def {
        try self.index(queue);
        const found = self.providers.get(.{ .name = try queue.q.symbol(name), .kind = .exported }) orelse return null;
        if (found.def == Def.none) return error.DuplicateInternalSymbol;
        return if (queue.q.kind(found.def) == .fn_) found.def else error.GapInternalSymbolAbi;
    }

    /// The program's own static behind a foreign declaration of it.
    pub fn static(self: *Dispatch, queue: anytype, d: Def) !?Def {
        try self.index(queue);
        const q = queue.q;
        const found = self.providers.get(.{
            .name = try q.symbol(try linkName(q, d)),
            .kind = if (has(q, d, "rustc_std_internal_symbol")) .internal else .exported,
        }) orelse return null;
        if (found.def == Def.none) return error.DuplicateInternalSymbol;
        return if (q.kind(found.def) == .static) found.def else error.GapInternalSymbolAbi;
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
        try self.index(queue);
        const wanted: Symbol = replaceable orelse if (self.hooks.get(f.def)) |item| .{ .name = item, .kind = .hook } else .{
            .name = if (has(q, f.def, "link_name")) try q.symbol(try linkName(q, f.def)) else q.name(f.def),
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
        if (q.kind(d) != .fn_) return error.GapInternalSymbolAbi;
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
        if (ts.tag(key) != .fn_def or queue.made.contains(key)) return key;
        const f = ts.get(key).fn_def;
        if (self.resolved.get(key)) |t| return t;
        if (queue.q.langOf(f.def) == .drop_glue) {
            const dropped = ts.items(f.args)[0].term();
            if (ts.tag(dropped) == .dynamic) {
                _ = try self.interface(queue, dropped);
                return key;
            }
        }
        if (try callable.resumed(queue, key)) |own| {
            try self.resolved.put(queue.a, key, own);
            return own;
        }
        if (try callable.find(queue, key)) return key;
        if (queue.q.kind(f.def) != .assoc_fn) return self.internal(queue, key);
        const owner = queue.q.parent(f.def) orelse return error.MissingMethodOwner;
        if (queue.q.kind(owner) != .trait) return key;
        const params = ts.items(f.args);
        if (params.len != 0 and ts.tag(params[0].term()) == .dynamic) {
            _ = try self.interface(queue, params[0].term());
            // No impl may repeat what the object does itself, so `impl Display for dyn Error` is a plain call.
            if (self.vtables.methods.contains(key)) return key;
        }
        var infer = solving.infer.Table.codegen(queue.scratch, ts);
        defer infer.deinit();
        var solver = Solver.init(queue.q, &infer, &queue.solve_cache, T.no_args);
        const selected = try solving.select.resolveInstance(&solver, f.def, f.args);
        const args = try queue.concrete(selected.args, T.no_args);
        const t = try ts.make(.{ .fn_def = .{ .def = selected.def, .args = args } });
        try self.resolved.put(queue.a, key, t);
        return t;
    }

    fn interface(self: *Dispatch, queue: anytype, object: T) anyerror!Interface {
        const registry = &self.vtables;
        if (registry.interfaces.get(object)) |known| return known;
        const ts = queue.ts;
        var infer = solving.infer.Table.codegen(queue.scratch, ts);
        defer infer.deinit();
        var solver = Solver.init(queue.q, &infer, &queue.solve_cache, T.no_args);
        const found = try solving.select.vtable(&solver, queue.scratch, object);
        var methods: std.ArrayList(solving.select.Instance) = .empty;
        defer methods.deinit(queue.scratch);
        // The glue of an object is a method that runs the glue of the value behind it.
        if (queue.q.lang(.drop_glue)) |glue| try methods.append(queue.scratch, .{ .def = glue, .args = try ts.list(&.{.of(.ty, object)}) });
        const shared: u32 = @intCast(methods.items.len);
        const traits = try queue.scratch.alloc(T, found.shapes.len);
        for (found.shapes, traits) |shape, *trait| {
            const args = ts.items(try queue.concrete(shape.trait.args, T.no_args));
            trait.* = try ts.make(.{ .exists_trait = .{ .trait = shape.trait.def, .args = try ts.list(args[1..]) } });
        }
        if (found.shapes.len != 0) for (found.shapes[found.shapes.len - 1].methods) |m| try methods.append(queue.scratch, found.methods[m]);
        if (methods.items.len == 0) return error.GapEmptyVtable;
        const keys = try queue.a.alloc(T, methods.items.len);
        for (methods.items, keys, 0..) |method, *key, i| {
            const args = try queue.concrete(method.args, T.no_args);
            key.* = try ts.make(.{ .fn_def = .{ .def = method.def, .args = args } });
            const signature = try queue.represent((try queue.q.signature(method.def)).sig, args);
            const declared = ts.get(signature).sig;
            const owned = ts.items(declared.tys)[0].term() == object;
            const taken = if (owned) by: {
                const types = try queue.scratch.dupe(ty.Arg, ts.items(declared.tys));
                types[0] = .of(.ty, try ts.make(.{ .ptr = .{ .ty = object, .mutability = .mut } }));
                break :by try ts.make(.{ .sig = .{ .tys = try ts.list(types), .flags = declared.flags, .abi = declared.abi } });
            } else signature;
            try receiver(queue, ts.items(declared.tys)[0].term());
            try registry.methods.put(queue.a, key.*, .{ .interface = object, .index = @intCast(i), .signature = taken, .owned = owned, .location = has(queue.q, method.def, "track_caller") });
        }
        const shape: Interface = try .arrange(queue.a, keys, shared, found.shapes, traits);
        try registry.interfaces.put(queue.a, object, shape);
        return shape;
    }

    /// The layouts that lead from a method's receiver to the object or the value: `Rc<Self>` has a struct on each side of its pointer.
    fn receiver(queue: anytype, t: T) !void {
        if (!code.records_api.nominal(queue.ts, t)) return;
        try code.records_api.remember(&queue.records, queue.a, &queue.layout, t);
        const pointer = @import("../code/abi.zig").unwrapped(queue.ts, &queue.records, t) catch |err| switch (err) {
            // `self` by value.
            error.GapWrappedPointer => return,
            else => return err,
        };
        try code.records_api.remember(&queue.records, queue.a, &queue.layout, pointer);
    }

    /// A pointer to one object becomes a pointer to another, so what both tables look like must be known.
    pub fn recast(self: *Dispatch, queue: anytype, from: T, to: T) !void {
        if (from == to) return;
        for ([_]T{ from, to }) |object| _ = try self.interface(queue, object);
    }

    /// The table that a pointer to `from` carries once it points to `to`.
    pub fn vtable(self: *Dispatch, queue: anytype, from: T, to: T, depth: u32) anyerror!void {
        const ts = queue.ts;
        // A pointer inside a record says only how wide it is, not what its target holds.
        for ([_]T{ from, to }) |t| try code.records_api.remember(&queue.records, queue.a, &queue.layout, t);
        const ends = try code.records_api.unsized(ts, &queue.records, from, to);
        const source = ends.from;
        const object = ends.to;
        if (ts.tag(object) != .dynamic) return;
        if (ts.tag(source) == .dynamic) {
            return self.recast(queue, source, object);
        }
        if (self.vtables.tables.contains(.{ .interface = object, .source = source })) return;
        const shape = try self.interface(queue, object);
        const keys = shape.slots;
        const entries = try queue.a.alloc(T, keys.len);
        for (keys, entries) |key, *entry| {
            const f = ts.get(key).fn_def;
            const args = try queue.scratch.dupe(ty.Arg, ts.items(f.args));
            defer queue.scratch.free(args);
            if (args.len == 0 or args[0].term() != object) return error.InvalidObjectSelf;
            args[0] = .of(.ty, source);
            const item = try ts.make(.{ .fn_def = .{ .def = f.def, .args = try ts.list(args) } });
            const method = self.vtables.methods.get(key).?;
            if (method.owned and method.location) return error.GapOwnedCallerLocation;
            entry.* = if (method.owned) try @import("callable.zig").byValue(queue, item, source) else try self.resolve(queue, item);
            try receiver(queue, ts.items(ts.get(try queue.represent((try queue.q.signature(f.def)).sig, try ts.list(args))).sig.tys)[0].term());
            try queue.demand(entry.*, depth + 1);
            if (!method.location) try queue.addressed(entry.*, depth + 1);
        }
        const info = try queue.layout.get(source);
        const module = &queue.out.module;
        try module.functions.resize(queue.a, queue.jobs.items.len);
        try self.vtables.bind(queue.a, ts, module, &queue.ids, &queue.records, source, .{ .size = info.size, .alignment = info.alignment }, object, shape, entries);
    }
};

const ssa = @import("../../ir/ssa/mod.zig");
pub const Assertions = @import("../code/dispatch.zig").Assertions;

pub fn assertions(queue: anytype, b: g.Body, depth: u32) !?*Assertions {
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
            .resumed => |ended| switch (ended) {
                .task_returned => queue.q.lang(.panic_const_async_fn_resumed),
                .task_panicked => queue.q.lang(.panic_const_async_fn_resumed_panic),
                .gen_panicked => queue.q.lang(.panic_const_gen_fn_none_panic),
            },
        } orelse return error.GapPanicRuntime;
        const ts = queue.ts;
        var key = try ts.make(.{ .fn_def = .{ .def = hook, .args = T.no_args } });
        try queue.demand(key, depth + (if (message == .bounds) @as(u32, 2) else 1));
        const target = queue.ids.get(key).?;
        if (message == .bounds) {
            // The assertion ABI supplies length first. Rust expects index first.
            const id = try ids.Def.init(@fromBackingInt(@intCast(queue.q.db.crates.len)), 0);
            key = try ts.make(.{ .fn_def = .{ .def = id, .args = T.no_args } });
            if (!queue.ids.contains(key)) {
                const n = std.math.cast(u32, queue.jobs.items.len) orelse return error.TooManyInstances;
                try queue.ids.put(queue.a, key, .{ .id = n, .signature = target.signature, .location = target.location });
                try queue.jobs.append(queue.a, .{ .key = key, .depth = depth + 1, .bounds = target.id });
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

// Flow preserves unreachable continuations for diagnostics. Only a block that `unwinds` can reach
// may demand another instance or a constant.
pub fn reachable(a: std.mem.Allocator, b: g.Body, unwinds: bool) ![]bool {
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
    while (i < v.n) : (i += 1) {
        const terminator = b.blocks[@backingInt(todo[i])].terminator;
        if (unwinds) switch (code.unwind.edge(terminator)) {
            .cleanup => |to| try v.add(to),
            .resume_, .terminate, .unreachable_ => {},
        };
        switch (terminator) {
            .goto => |dest| try v.add(dest),
            .switch_int => |sw| {
                for (try code.range(g.Target, b.targets, sw.targets)) |t| try v.add(t.block);
                if (sw.otherwise) |dest| try v.add(dest);
            },
            .call => |c| if (c.target) |dest| try v.add(dest),
            inline .assert, .drop => |c| try v.add(c.target),
            .unreachable_, .return_, .tail_call => {},
            .unwind_terminate => {},
            .unwind_resume => if (!unwinds) return error.InvalidLoweredTerminator,
            .yield, .canceled, .false_edge, .false_unwind => return error.InvalidLoweredTerminator,
        }
    }
    return live;
}

// Empty and single-field environments retain closure identity only in function keys.

const A = std.mem.Allocator;
const Def = ids.Def;

/// Calls the function that defines a declared symbol. Both sides must use the same registers.
pub fn forward(a: std.mem.Allocator, ts: ty.Types, declared: ty.Sig, target: ?code.calls.Instance, opts: code.calls.Options) !ssa.Function {
    const outer = try registers(a, ts, declared, opts);
    var b = try ssa.SsaBuilder.define(a, "", outer);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const to = target orelse {
        if (outer.params.len != 0 or outer.result != .void) return error.GapInternalSymbolAbi;
        try b.ret(null);
        return b.finish();
    };
    const inner = try registers(a, ts, to.signature, opts);
    if (to.location or !std.mem.eql(ssa.IrType, outer.params, inner.params) or outer.result != inner.result) return error.GapInternalSymbolAbi;
    var args: [ssa.MAX_PARAMS]ssa.ValueId = undefined;
    for (args[0..outer.params.len], 0..) |*arg, i| arg.* = try b.param(@intCast(i));
    const value = try b.invoke(.{ .direct = to.id }, inner, args[0..outer.params.len]);
    const types = ts.items(ts.get(declared).sig.tys);
    if (types[types.len - 1].term() == T.never) try b.trap() else try b.ret(if (outer.result == .void) null else value);
    return b.finish();
}

fn registers(a: std.mem.Allocator, ts: ty.Types, signature: ty.Sig, opts: code.calls.Options) !ssa.Signature {
    const sig = ts.get(signature).sig;
    const types = ts.items(sig.tys);
    const foreign = try opts.follows(sig.abi);
    var plan = try abi.Plan.init(ts, types[types.len - 1].term(), foreign, opts);
    for (types[0 .. types.len - 1]) |t| {
        // The other signature may hold the bytes in a register, which has the same type as this address.
        if (try code.calls.inMemory(ts, t.term(), foreign != null, opts)) return error.GapInternalSymbolAbi;
        try plan.add(ts, t.term());
    }
    const result = plan.signature();
    // Words past the registers and a result in memory need a copy.
    if (plan.bytes() != 0 or result.result.isPair() or plan.count != result.params.len) return error.GapInternalSymbolAbi;
    return .{ .params = try a.dupe(ssa.IrType, result.params), .result = result.result, .convention = result.convention };
}

pub fn thunk(a: std.mem.Allocator, ts: ty.Types, signature: ty.Sig, symbol: u32, opts: code.calls.Options) !ssa.Function {
    if (ts.tag(signature) != .sig) return error.InvalidSignature;
    const sig = ts.get(signature).sig;
    const foreign = try opts.follows(sig.abi) orelse return error.GapAbi;
    if (sig.flags.variadic) return error.GapForeignVariadic;
    const types = ts.items(sig.tys);
    if (types.len == 0) return error.InvalidSignature;
    for (types) |arg| if (arg.sort != .ty) return error.InvalidSignature;
    const result = types[types.len - 1].term();
    var plan = try abi.Plan.init(ts, result, foreign, opts);
    for (types[0 .. types.len - 1]) |param| try plan.add(ts, param.term());
    const physical = plan.signature();
    var b = try ssa.SsaBuilder.define(a, "", physical);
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
        const in = try b.argumentArea(.incoming, size, physical.convention);
        const out = try b.argumentArea(.outgoing, size, physical.convention);
        var at: u32 = 0;
        while (at < size) : (at += 8) try b.store64(out, try b.load64(in, at), at);
    }
    const address = try b.externAddr(symbol);
    const value = try b.invoke(.{ .indirect = address }, physical, args[0 .. forwarded.len + @intFromBool(pair)]);
    if (result == ty.Ty.never) {
        try b.trap();
    } else {
        try b.ret(if (physical.result == .void) null else if (pair) args[0] else value);
    }
    return b.finish();
}

/// The import spelling of a foreign item: `library!name` when its block links one beside the platform's own.
pub fn importName(a: std.mem.Allocator, q: *items.CrateDatabase.Worker, block: ids.Def, d: ids.Def) ![]const u8 {
    const name = try linkName(q, d);
    if (std.mem.findScalar(u8, name, '!') != null) return error.GapForeignName;
    const library = try linkedLibrary(a, q, block) orelse return name;
    return std.fmt.allocPrint(a, "{s}!{s}", .{ library, name });
}

/// What `-l` finds in the macOS SDK, by the name that a loaded image has. Empty: a part of libSystem.
const apple = std.StaticStringMap([]const u8).initComptime(.{
    .{ "System", "" },                              .{ "c", "" },
    .{ "dl", "" },                                  .{ "info", "" },
    .{ "m", "" },                                   .{ "proc", "" },
    .{ "pthread", "" },                             .{ "archive", "/usr/lib/libarchive.2.dylib" },
    .{ "bsm", "/usr/lib/libbsm.0.dylib" },          .{ "bz2", "/usr/lib/libbz2.1.0.dylib" },
    .{ "c++", "/usr/lib/libc++.1.dylib" },          .{ "c++abi", "/usr/lib/libc++abi.dylib" },
    .{ "charset", "/usr/lib/libcharset.1.dylib" },  .{ "compression", "/usr/lib/libcompression.dylib" },
    .{ "cups", "/usr/lib/libcups.2.dylib" },        .{ "curl", "/usr/lib/libcurl.4.dylib" },
    .{ "curses", "/usr/lib/libncurses.5.4.dylib" }, .{ "edit", "/usr/lib/libedit.3.dylib" },
    .{ "expat", "/usr/lib/libexpat.1.dylib" },      .{ "ffi", "/usr/lib/libffi.dylib" },
    .{ "iconv", "/usr/lib/libiconv.2.dylib" },      .{ "ncurses", "/usr/lib/libncurses.5.4.dylib" },
    .{ "objc", "/usr/lib/libobjc.A.dylib" },        .{ "pam", "/usr/lib/libpam.2.dylib" },
    .{ "pcap", "/usr/lib/libpcap.A.dylib" },        .{ "readline", "/usr/lib/libedit.3.dylib" },
    .{ "resolv", "/usr/lib/libresolv.9.dylib" },    .{ "sandbox", "/usr/lib/libsandbox.1.dylib" },
    .{ "sqlite3", "/usr/lib/libsqlite3.dylib" },    .{ "util", "/usr/lib/libutil.dylib" },
    .{ "xml2", "/usr/lib/libxml2.2.dylib" },        .{ "xslt", "/usr/lib/libxslt.1.dylib" },
    .{ "z", "/usr/lib/libz.1.dylib" },
});
/// The libraries that the ELF writer itself spreads bare names over.
const linux = std.StaticStringMap(void).initComptime(.{ .{"c"}, .{"dl"}, .{"gcc_s"}, .{"m"}, .{"pthread"}, .{"rt"}, .{"util"} });

/// The library that a block names, null for the platform's own. One that a search path decides is refused.
fn linkedLibrary(a: std.mem.Allocator, q: *items.CrateDatabase.Worker, block: ids.Def) !?[]const u8 {
    var result: ?[]const u8 = null;
    var found = false;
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
        if (found or end - i < 2 or v.tokens.tags[i] != .l_paren or v.mate[i] + 1 != end) return error.GapLinkedLibrary;
        i += 1;
        var name: ?[]const u8 = null;
        var kind: enum { dylib, framework } = .dylib;
        while (i + 1 < end) : (i += 4) {
            if (i + 3 >= end or v.tokens.tags[i + 1] != .eq) return error.GapLinkedLibrary;
            const value = try @import("../names/builtin.zig").decode(a, v, i + 2);
            const key = v.word(i);
            if (std.mem.eql(u8, key, "name")) {
                name = value;
            } else if (std.mem.eql(u8, key, "kind")) {
                kind = std.meta.stringToEnum(@TypeOf(kind), value) orelse return error.GapLinkedLibrary;
            } else return error.GapLinkedLibrary;
            if (i + 4 < end and v.tokens.tags[i + 3] != .comma) return error.GapLinkedLibrary;
        }
        found = true;
        const wanted = name orelse return error.GapLinkedLibrary;
        if (wanted.len == 0 or std.mem.findAny(u8, wanted, "/!\x00") != null) return error.GapLinkedLibrary;
        const macos = home.options.cfg.holds("target_os", "macos");
        result = switch (kind) {
            .framework => if (macos) try std.fmt.allocPrint(a, "/System/Library/Frameworks/{0s}.framework/{0s}", .{wanted}) else return error.GapLinkedLibrary,
            .dylib => blk: {
                if (home.options.cfg.holds("target_os", "linux") and linux.has(wanted)) break :blk null;
                const path = if (macos) apple.get(wanted) else null;
                const at = path orelse return error.GapLinkedLibrary;
                break :blk if (at.len == 0) null else at;
            },
        };
    }
    return result;
}

pub fn linkName(q: *Worker, d: ids.Def) ![]const u8 {
    const name = q.db.crates[d.crate].metadata.items[d.index].link_name orelse {
        // An attribute without a string has no name to give.
        if (has(q, d, "link_name")) return error.GapForeignName;
        return q.text(q.name(d));
    };
    const text = q.text(name);
    if (text.len == 0 or text[0] == 1 or std.mem.findScalar(u8, text, 0) != null) return error.GapForeignName;
    return text;
}

/// The string of `#[key = "..."]`.
fn attributeText(a: std.mem.Allocator, q: *Worker, d: ids.Def, key: []const u8) !?[]const u8 {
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
