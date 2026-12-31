const abi = @import("../code/abi.zig");
const std = @import("std");
const reads = @import("../types/reads.zig");
const IdMap = @import("../map.zig").Map;
const ty = @import("../types/ty.zig");
const items = @import("../items/mod.zig");
const solving = @import("../types/mod.zig");
const ids = @import("../ids.zig");
const code = @import("../code/lower.zig");
const g = @import("../flow/graph.zig");
const T = ty.Term;
const Worker = items.CrateDatabase.Worker;
const virtual = @import("../code/virtual.zig");
const fmt = std.fmt;
const mem = std.mem;
const Solver = solving.solve.Solver(*Worker);
const intrinsics = @import("intrinsics.zig");
const Interface = virtual.Interface;
const callable = @import("callable.zig");
const linked = @import("linked.zig");
const IndexKey = @import("../items/index.zig").Key;
const Symbol = struct { name: ids.Symbol, kind: IndexKey.ProviderKind };

/// `def` is none when the program defines the symbol twice.
const Provider = struct { def: Def, weak: bool };

const items_data = @import("../items/data.zig");
const has = items_data.hasAttribute;

/// How `#[linkage]` places a definition. A weak one gives way to another definition of its symbol.
/// The program is one module that exports no names, so nothing outside can replace it.
pub const Linkage = enum { external, weak, extern_weak, other };

pub fn linkage(q: *Worker, d: Def) Linkage {
    if (!has(q, d, .linkage)) return .external;
    var space: [512]u8 = undefined;
    var fixed = std.heap.FixedBufferAllocator.init(&space);
    const text = (attributeText(fixed.allocator(), q, d, "linkage") catch null) orelse return .other;
    if (mem.eql(u8, text, "weak")) return .weak;
    if (mem.eql(u8, text, "extern_weak")) return .extern_weak;
    return if (mem.eql(u8, text, "external")) .external else .other;
}

/// The symbol that a function with a body defines for declarations elsewhere.
fn defined(q: *Worker, d: Def, target: ?ssa.convention.Target) !?Symbol {
    if (has(q, d, .panic_handler)) return .{ .name = try q.symbol("panic_impl"), .kind = .hook };
    if (has(q, d, .rustc_std_internal_symbol)) return .{ .name = q.name(d), .kind = .internal };
    const name = exported(q, d) orelse return null;
    const text = q.text(name);
    if (!validSymbol(text)) return error.GapForeignName;
    return .{ .name = try q.symbol(normalize(target, text)), .kind = .exported };
}

/// The symbol that `#[export_name]` gives a definition, or `#[no_mangle]` leaves it.
pub fn exported(q: *Worker, d: Def) ?ids.Symbol {
    return q.fact(d, .shell).metadata.items[d.index].export_name orelse if (has(q, d, .no_mangle)) q.name(d) else null;
}

/// `#[track_caller]`, on the function or on the trait method it implements.
pub fn tracked(q: *Worker, d: Def) !bool {
    if (has(q, d, .track_caller)) return true;
    const owner = q.parent(d) orelse return false;
    if (q.kind(d) != .assoc_fn or q.kind(owner) != .impl) return false;
    const implemented = (try q.impl(owner)).trait orelse return false;
    for ((try q.trait(implemented.def)).items) |item| {
        if (q.kind(item) == .assoc_fn and q.name(item) == q.name(d)) return has(q, item, .track_caller);
    }
    return false;
}

/// Where a function reports its caller when it is called through a pointer: its own first token after the attributes.
pub fn definitionSite(q: *Worker, d: Def) code.constants.Site {
    const place = q.column(d, .place);
    return .{ .crate = d.crate, .origin = .{ .place = place, .token = q.src(d, place).tree.token(place.node) } };
}

pub const Dispatch = struct {
    vtables: virtual.Registry = .{},
    /// Upcasts `from` (dyn Sub) -> `to` (dyn Super) observed in any reached body or static.
    upcasts: std.AutoArrayHashMapUnmanaged(virtual.Key, void) = .empty,
    /// Active constant/promoted evaluations record upcasts here so cached records replay them.
    const_upcast_depth: u32 = 0,
    const_upcast_log: std.ArrayList(virtual.Key) = .empty,
    resolved: IdMap(T, T) = .empty,

    intrinsics: @import("../code/intrinsics.zig").Table = .empty,
    rules: IdMap(Def, ?intrinsics.Rule) = .empty,
    marks: IdMap(Def, Marks) = .empty,
    trackers: IdMap(Def, bool) = .empty,
    providers: IdMap(Symbol, Provider) = .empty,
    /// Only the default implementations of the language's allocator hooks can be elided.
    system_allocate: Def = .none,
    system_release: Def = .none,
    /// Declarations whose provider has another signature, or needs no code (null).
    forwards: IdMap(T, ?T) = .empty,
    /// Foreign declarations of a language item, which another crate defines.
    hooks: IdMap(Def, ids.Symbol) = .empty,
    indexed: bool = false,
    origins: struct {
        resolved: reads.Origins(T) = .{},
        rules: reads.Origins(Def) = .{},
        marks: reads.Origins(Def) = .{},
        trackers: reads.Origins(Def) = .{},
        /// Of `vtables`.
        interfaces: reads.Origins(T) = .{},
        tables: reads.Origins(virtual.Key) = .{},
    } = .{},

    /// What attributes say about every instance of a function.
    pub const Marks = struct { linkage: Linkage, naked: bool };

    pub fn marksOf(self: *Dispatch, queue: anytype, d: Def) !Marks {
        const r = queue.q.reads;
        const slot = try self.marks.getOrPut(queue.a, d);
        if (slot.found_existing) {
            self.origins.marks.met(r, d);
            return slot.value_ptr.*;
        }
        if (r) |x| x.open();
        defer self.origins.marks.close(r, d);
        slot.value_ptr.* = .{
            .linkage = linkage(queue.q, d),
            .naked = queue.q.kind(d) != .closure and has(queue.q, d, .naked),
        };
        return slot.value_ptr.*;
    }

    pub fn tracks(self: *Dispatch, queue: anytype, d: Def) !bool {
        const r = queue.q.reads;
        if (self.trackers.get(d)) |known| {
            self.origins.trackers.met(r, d);
            return known;
        }
        if (r) |x| x.open();
        defer self.origins.trackers.close(r, d);
        const answer = try tracked(queue.q, d);
        try self.trackers.put(queue.a, d, answer);
        return answer;
    }

    /// The library's own definition of a runtime symbol that the program does not define.
    fn fallback(queue: anytype, wanted: Symbol) !Symbol {
        const name = queue.q.text(wanted.name);
        const start = "__rust_";
        if (wanted.kind != .internal or !mem.startsWith(u8, name, start)) return wanted;
        return .{
            .name = try queue.q.symbol(try mem.concat(queue.scratch, u8, &.{ "__rdl_", name[start.len..] })),
            .kind = .internal,
        };
    }

    /// Std links one runtime for each thing a panic can do, and both define the same symbols.
    /// The runtime itself says which it is, in the feature that its users must name.
    fn panicRuntime(q: *Worker, crate: anytype, panic: anytype) !enum { none, chosen, other } {
        const root = crate.rootModule() orelse return .none;
        if (!has(q, root, .panic_runtime)) return .none;
        const feature = items_data.feature(q, root, .unstable) orelse return error.GapPanicRuntime;
        return if (mem.eql(u8, feature, switch (panic) {
            .abort => "panic_abort",
            .unwind => "panic_unwind",
        })) .chosen else .other;
    }

    fn noteProvider(queue: anytype, sym: Symbol) void {
        if (queue.q.reads) |r| r.bucket(IndexKey.provider(sym.kind, sym.name));
    }

    fn index(self: *Dispatch, queue: anytype) !void {
        if (self.indexed) return;
        const q = queue.q;
        // Lane-wide provider indexing scans every crate; individual lookups record their own symbol bucket
        // (`noteProvider`), while foreign lang hooks and panic runtime selection are covered by `Reuse.worldKey`.
        const saved_reads = q.reads;
        q.reads = null;
        defer q.reads = saved_reads;
        // Of several weak definitions the first counts, and a linker meets the program's own code before the library's.
        var n = q.db.offsets.len;
        while (n != 0) {
            n -= 1;
            const crate = q.db.crates.unkept[n];
            if (!queue.holds(crate)) continue;
            const runtime = try panicRuntime(q, crate, queue.panic);
            for (crate.langItems()) |item| {
                const parent = crate.column(item.def, .parent);
                if (parent != Def.none and crate.column(parent, .kind) == .foreign_mod) {
                    try self.hooks.put(queue.a, item.def, item.name);
                }
            }
            for (crate.rows.items(.kind), 0..) |kind, i| {
                if (kind != .fn_ and kind != .static) continue;
                const d = try Def.init(crate.options.id, @intCast(i));
                switch (q.node(d)) {
                    .item_fn => |x| if (x.body == .none) continue,
                    .item_static => |x| if (x.value == .none) continue,
                    else => continue,
                }
                const found = try defined(q, d, queue.out.target) orelse continue;
                if (runtime == .other) continue;
                const weak = linkage(q, d) == .weak;
                const slot = try self.providers.getOrPut(queue.a, found);
                // The program says what a panic does. What a library says is for programs that do not.
                if (slot.found_existing and
                    found.kind == .hook and
                    queue.root != null and
                    slot.value_ptr.def != Def.none and
                    slot.value_ptr.def.crate == @backingInt(queue.root.?.options.id)) continue;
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
        const wanted: Symbol = .{
            .name = try queue.q.symbol(normalize(queue.out.target, name)),
            .kind = .exported,
        };
        noteProvider(queue, wanted);
        const found = self.providers.get(wanted) orelse return null;
        if (found.def == Def.none) return error.DuplicateInternalSymbol;
        return if (queue.q.kind(found.def) == .fn_) found.def else error.GapInternalSymbolAbi;
    }

    /// The program's own static behind a foreign declaration of it.
    pub fn static(self: *Dispatch, queue: anytype, d: Def) !?Def {
        try self.index(queue);
        const q = queue.q;
        const internal_ = has(q, d, .rustc_std_internal_symbol);
        const raw = try linkName(q, d);
        const wanted: Symbol = .{
            .name = try q.symbol(if (internal_) raw else normalize(queue.out.target, raw)),
            .kind = if (internal_) .internal else .exported,
        };
        noteProvider(queue, wanted);
        const found = self.providers.get(wanted) orelse return null;
        // The crate can belong to another program.
        if (queue.root == null) queue.outside = true;
        if (found.def == Def.none) return error.DuplicateInternalSymbol;
        return if (q.kind(found.def) == .static) found.def else error.GapInternalSymbolAbi;
    }

    /// Of a crate alone the call stays one of a symbol, because the program that uses it brings the other side.
    fn open(queue: anytype, key: T) ?T {
        if (!queue.open) return null;
        // Another crate of the session can be a program that does have it.
        queue.outside = true;
        return key;
    }

    fn internal(self: *Dispatch, queue: anytype, key: T) anyerror!T {
        const q = queue.q;
        const f = queue.ts.get(key).fn_def;
        if (q.kind(f.def) != .fn_ or q.node(f.def) != .item_fn) return key;
        const replaceable: ?Symbol = if (q.node(f.def).item_fn.body == .none) null else blk: {
            if ((try self.marksOf(queue, f.def)).linkage != .weak) return key;
            break :blk try defined(q, f.def, queue.out.target) orelse return key;
        };
        if (replaceable == null) {
            const owner = q.parent(f.def) orelse return key;
            if (q.kind(owner) != .foreign_mod or has(q, owner, .link) or has(q, f.def, .link_ordinal)) return key;
        }
        try self.index(queue);
        const wanted: Symbol = replaceable orelse
            if (self.hooks.get(f.def)) |item| .{ .name = item, .kind = .hook } else blk: {
                const internal_ = has(q, f.def, .rustc_std_internal_symbol);
                const name = if (has(q, f.def, .link_name)) name: {
                    const raw = try linkName(q, f.def);
                    break :name try q.symbol(if (internal_) raw else normalize(queue.out.target, raw));
                } else q.name(f.def);
                break :blk .{ .name = name, .kind = if (internal_) .internal else .exported };
            };
        noteProvider(queue, wanted);
        const fb = try fallback(queue, wanted);
        if (fb.name != wanted.name) noteProvider(queue, fb);
        errdefer queue.outside = true;
        if (queue.out.loads != null and
            wanted.kind != .exported and
            @import("module.zig").isGiven(q.text(wanted.name)))
        {
            const library = if (self.providers.get(wanted)) |own|
                own.def != Def.none and for ([_]?Def{ q.lang(.global_alloc_ty), q.lang(.start) }) |known| {
                    if (known != null and known.?.crate == own.def.crate) break true;
                } else false
            else
                true;
            if (!library) {
                queue.out.fault = try fmt.allocPrint(
                    queue.a,
                    "a module allocates and panics as the program does, so it cannot define `{s}` itself",
                    .{q.text(wanted.name)},
                );
                return error.ModuleRuntime;
            }
            queue.outside = true;
            return key;
        }
        const direct = self.providers.get(wanted);
        const provider = direct orelse
            self.providers.get(fb) orelse
            return switch (wanted.kind) {
                .hook => open(queue, key) orelse error.GapRuntimeHook,
                .internal => if (mem.eql(u8, q.text(wanted.name), "__rust_no_alloc_shim_is_unstable_v2")) {
                    // The library calls it to show that the compiler supplies the allocator symbols.
                    try self.forwards.put(queue.a, key, null);
                    return key;
                } else open(queue, key) orelse error.GapInternalSymbol,
                .exported => key,
            };
        const d = provider.def;
        if (d == Def.none) return error.DuplicateInternalSymbol;
        if (q.kind(d) != .fn_) return error.GapInternalSymbolAbi;
        if (d == f.def) return key;
        if (direct == null and wanted.kind == .internal and !queue.open) {
            if (q.lang(.start)) |start| {
                if (d.crate == start.crate) {
                    if (has(q, f.def, .rustc_allocator)) self.system_allocate = d;
                    if (has(q, f.def, .rustc_deallocator)) self.system_release = d;
                }
            }
        }
        if (f.args != T.no_args or (try q.generics(d)).count() != 0) return error.GapGenericInternalSymbol;
        const decl = try queue.concrete((try q.signature(f.def)).sig, T.no_args);
        const impl = try queue.concrete((try q.signature(d)).sig, T.no_args);
        const a = queue.ts.get(decl).sig;
        const b = queue.ts.get(impl).sig;
        if (a.flags.variadic != b.flags.variadic) return error.GapInternalSymbolAbi;
        const result = try queue.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } });
        if (a.tys != b.tys or a.abi != b.abi) {
            // A forwarding thunk cannot replay an unknown tail.
            if (a.flags.variadic) return error.GapInternalSymbolAbi;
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
        if (d.isMade()) return null;
        const found = try self.ruled(queue, d) orelse return null;
        if ((found == .heap or found == .float) and queue.program == null) return null;
        if (found == .square_root) {
            const float = queue.ts.items(queue.ts.get(callee.constant.ty).fn_def.args)[0].term();
            if (float != T.prim(.f32) and float != T.prim(.f64)) return null;
        }
        return found;
    }

    fn ruled(self: *Dispatch, queue: anytype, d: Def) !?intrinsics.Rule {
        const r = queue.q.reads;
        const slot = try self.rules.getOrPut(queue.a, d);
        if (slot.found_existing) {
            self.origins.rules.met(r, d);
            return slot.value_ptr.*;
        }
        if (r) |x| x.open();
        defer self.origins.rules.close(r, d);
        errdefer _ = self.rules.remove(d);
        slot.value_ptr.* = intrinsics.find(queue.q, d) catch |err| {
            if (err == error.GapIntrinsic) {
                queue.out.fault = try fmt.allocPrint(queue.a, "GapIntrinsic {s}", .{queue.q.text(queue.q.name(d))});
            }
            return err;
        };
        return slot.value_ptr.*;
    }

    pub fn intrinsic(self: *Dispatch, queue: anytype, key: T) !bool {
        const found = try self.rule(queue, .{ .constant = .{ .ty = key, .value = .zero_sized } }) orelse return false;
        if (found == .symbol) return false;
        if (try intrinsics.machine(queue, found, key, null)) |op| try self.intrinsics.bind(queue.a, key, op);
        return true;
    }

    /// The C library function that implements this item.
    pub fn symbol(self: *Dispatch, queue: anytype, d: Def) !?[]const u8 {
        const found = try self.ruled(queue, d) orelse return null;
        return if (found == .symbol) found.symbol else null;
    }

    pub fn resolve(self: *Dispatch, queue: anytype, key: T) !T {
        const ts = queue.ts;
        if (ts.tag(key) != .fn_def or queue.madeOf(key) != null) return key;
        const f = ts.get(key).fn_def;
        const r = queue.q.reads;
        if (self.resolved.get(key)) |known| {
            self.origins.resolved.met(r, key);
            return known;
        }
        if (r) |x| x.open();
        defer self.origins.resolved.close(r, key);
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
        const selected = try implementing(queue, &solver, f.def, f.args);
        const args = try queue.concrete(selected.args, T.no_args);
        const t = try ts.make(.{ .fn_def = .{ .def = selected.def, .args = args } });
        try self.resolved.put(queue.a, key, t);
        return t;
    }

    fn interface(self: *Dispatch, queue: anytype, object: T) anyerror!Interface {
        const registry = &self.vtables;
        const r = queue.q.reads;
        if (registry.interfaces.get(object)) |known| {
            self.origins.interfaces.met(r, object);
            return known;
        }
        if (r) |x| x.open();
        defer self.origins.interfaces.close(r, object);
        const ts = queue.ts;
        var infer = solving.infer.Table.codegen(queue.scratch, ts);
        defer infer.deinit();
        var solver = Solver.init(queue.q, &infer, &queue.solve_cache, T.no_args);
        const found = try solving.select.vtable(&solver, queue.scratch, object);
        var methods: std.ArrayList(solving.select.Instance) = .empty;
        defer methods.deinit(queue.scratch);
        // The glue of an object is a method that runs the glue of the value behind it.
        if (queue.q.lang(.drop_glue)) |glue| {
            try methods.append(queue.scratch, .{ .def = glue, .args = try ts.list(&.{.of(.ty, object)}) });
        }
        const shared: u32 = @intCast(methods.items.len);
        const traits = try queue.scratch.alloc(T, found.shapes.len);
        for (found.shapes, traits) |shape, *trait| {
            const args = ts.items(try queue.concrete(shape.trait.args, T.no_args));
            trait.* = try ts.make(.{ .exists_trait = .{ .trait = shape.trait.def, .args = try ts.list(args[1..]) } });
        }
        if (found.shapes.len != 0) {
            for (found.shapes[found.shapes.len - 1].methods) |m| try methods.append(queue.scratch, found.methods[m]);
        }
        if (methods.items.len == 0) return error.GapEmptyVtable;
        const keys = try queue.a.alloc(T, methods.items.len);
        for (methods.items, keys, 0..) |method, *key, i| {
            const args = try queue.concrete(method.args, T.no_args);
            key.* = try ts.make(.{ .fn_def = .{ .def = method.def, .args = args } });
            const signature = try queue.fnShape((try queue.q.signature(method.def)).sig, args);
            const declared = signature.get(ts);
            const owned = ts.items(declared.tys)[0].term() == object;
            const taken = if (owned) by: {
                const types = try queue.scratch.dupe(ty.Arg, ts.items(declared.tys));
                types[0] = .of(.ty, try ts.make(.{ .ptr = .{ .ty = object, .mutability = .mut } }));
                break :by try ty.FnShape.of(ts, .{
                    .tys = try ts.list(types),
                    .flags = declared.flags,
                    .abi = declared.abi,
                });
            } else signature;
            try receiver(queue, ts.items(declared.tys)[0].term());
            try registry.methods.put(queue.a, key.*, .{
                .interface = object,
                .index = @intCast(i),
                .signature = taken,
                .owned = owned,
                .location = has(queue.q, method.def, .track_caller),
            });
        }
        const shape: Interface = try .arrange(queue.a, keys, shared, found.shapes, traits);
        try registry.interfaces.put(queue.a, object, shape);
        return shape;
    }

    /// The layouts that lead from a method's receiver to the object or the value: `Rc<Self>` has a struct on each side
    /// of its pointer.
    fn receiver(queue: anytype, t: T) !void {
        if (!code.records_api.nominal(queue.ts, t)) return;
        try code.records_api.remember(&queue.records, queue.a, &queue.layout, t);
        const pointer = abi.unwrapped(queue.ts, &queue.records, t) catch |err| switch (err) {
            // `self` by value.
            error.GapWrappedPointer => return,
            else => return err,
        };
        try code.records_api.remember(&queue.records, queue.a, &queue.layout, pointer);
    }

    /// A pointer to one object becomes a pointer to another, so what both tables look like must be known.
    pub fn recast(self: *Dispatch, queue: anytype, from: T, to: T) !void {
        if (from == to) return;
        const edge: virtual.Key = .{ .source = from, .interface = to };
        if (queue.asks) |asks| try asks.add(.{ .recast = .{ .source = from, .interface = to } });
        if (self.const_upcast_depth != 0) try self.const_upcast_log.append(queue.a, edge);
        try self.upcasts.put(queue.a, edge, {});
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
        if (queue.asks) |asks| try asks.add(.{ .table = .{ .source = source, .interface = object } });
        const r = queue.q.reads;
        const table: virtual.Key = .{ .interface = object, .source = source };
        if (self.vtables.tables.contains(table)) return self.origins.tables.met(r, table);
        if (r) |x| x.open();
        defer self.origins.tables.close(r, table);
        const asks = queue.mute();
        defer queue.asks = asks;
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
            entry.* = if (method.owned) try callable.byValue(queue, item, source) else try self.resolve(queue, item);
            try receiver(
                queue,
                (try queue.fnShape((try queue.q.signature(f.def)).sig, try ts.list(args))).items(ts)[0].term(),
            );
            try queue.demand(entry.*, depth + 1);
            if (!method.location) try queue.addressed(entry.*, depth + 1);
        }
        const info = try queue.layout.get(source);
        try self.vtables.bind(
            queue.a,
            ts,
            &queue.out.module,
            queue.jobs.items.len,
            &queue.ids,
            &queue.records,
            source,
            .{ .size = info.size, .alignment = info.alignment },
            object,
            shape,
            entries,
        );
    }
};

const ssa = @import("../../ir/ssa/mod.zig");
pub const Assertions = @import("../code/dispatch.zig").Assertions;

const LangItem = @import("../types/query.zig").LangItem;

/// The function that a failed assertion calls.
pub fn failed(q: *Worker, message: @FieldType(@FieldType(g.Terminator, "assert"), "message")) !Def {
    return switch (message) {
        .bounds => q.lang(.panic_bounds_check),
        .misaligned => q.lang(.panic_misaligned_pointer_dereference),
        .null_pointer => q.lang(.panic_null_pointer_dereference),
        .div_by_zero => q.lang(.panic_const_div_by_zero),
        .rem_by_zero => q.lang(.panic_const_rem_by_zero),
        .overflow_neg => q.lang(.panic_const_neg_overflow),
        .overflow => |op| switch (op) {
            inline .add, .sub, .mul, .div, .rem, .shl, .shr => |known| q.lang(@field(
                LangItem,
                "panic_const_" ++ @tagName(known) ++ "_overflow",
            )),
            .bit_xor,
            .bit_and,
            .bit_or,
            .eq,
            .lt,
            .le,
            .ne,
            .ge,
            .gt,
            .cmp,
            .offset,
            => return error.InvalidOverflowCheck,
        },
        .invalid_enum => return error.GapInvalidValuePanic,
        .resumed => |ended| switch (ended) {
            .task_returned => q.lang(.panic_const_async_fn_resumed),
            .task_panicked => q.lang(.panic_const_async_fn_resumed_panic),
            .gen_panicked => q.lang(.panic_const_gen_fn_none_panic),
        },
    } orelse error.GapPanicRuntime;
}

pub fn assertions(queue: anytype, b: g.Body, depth: u32) !?*Assertions {
    var result: ?*Assertions = null;
    for (b.blocks, 0..) |block, idx| {
        if (block.terminator != .assert) continue;
        const message = block.terminator.assert.message;
        const hook = try failed(queue.q, message);
        const key = if (message == .bounds) try boundsCheck(queue, depth) else key: {
            const item = try queue.ts.make(.{ .fn_def = .{ .def = hook, .args = T.no_args } });
            try queue.demand(item, depth + 1);
            break :key item;
        };
        if (result == null) {
            result = try queue.scratch.create(Assertions);
            result.?.* = .empty;
        }
        try result.?.put(queue.scratch, @fromBackingInt(@intCast(idx)), key);
    }
    return result;
}

/// The item of the function that a failed bounds check calls.
pub fn boundsKey(queue: anytype) !T {
    return queue.ts.make(.{ .fn_def = .{ .def = try ids.Def.init(.made, 0), .args = T.no_args } });
}

/// The assertion ABI supplies length first. Rust expects index first.
pub fn boundsCheck(queue: anytype, depth: u32) !T {
    if (queue.asks) |asks| try asks.add(.bounds);
    const asks = queue.mute();
    defer queue.asks = asks;
    const hook = queue.q.lang(.panic_bounds_check) orelse return error.GapPanicRuntime;
    const item = try queue.ts.make(.{ .fn_def = .{ .def = hook, .args = T.no_args } });
    try queue.demand(item, depth + 2);
    const key = try boundsKey(queue);
    if (queue.ids.contains(key)) return key;
    const target = queue.ids.get(item).?;
    const n = std.math.cast(u32, queue.jobs.items.len) orelse return error.TooManyInstances;
    try queue.ids.put(queue.a, key, .{ .id = n, .signature = target.signature, .how = .located(target.location()) });
    try queue.append(.{ .key = key, .depth = depth + 1, .made = try queue.ownOf(.{ .bounds = target.id }) });
    return key;
}

pub fn bounds(a: A, target: ssa.FnId, location: bool) !ssa.Function {
    const n = 2 + @as(usize, @intFromBool(location));
    var b = try ssa.SsaBuilder.init(a, "", (&[_]ssa.IrType{ .u64, .u64, .u64 })[0..n], .void);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const words = [_]ssa.ValueId{ try b.param(1), try b.param(0), if (location) try b.param(2) else ssa.NONE };
    _ = try b.call(target, .void, words[0..n]);
    try b.trap();
    return b.finish();
}

// Empty and single-field environments retain closure identity only in function keys.

const A = std.mem.Allocator;
const Def = ids.Def;

/// Calls the function that defines a declared symbol. Both sides must use the same registers.
pub fn forward(
    a: A,
    ts: ty.Types,
    declared: ty.FnShape,
    target: ?code.calls.Instance,
    opts: code.calls.Options,
) !ssa.Function {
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
    if (to.location() or !mem.eql(ssa.IrType, outer.params, inner.params) or outer.result != inner.result) {
        return error.GapInternalSymbolAbi;
    }
    var args: [ssa.MAX_PARAMS]ssa.ValueId = undefined;
    for (args[0..outer.params.len], 0..) |*arg, i| arg.* = try b.param(@intCast(i));
    const value = try b.invoke(.{ .direct = to.id }, inner, args[0..outer.params.len]);
    const types = declared.items(ts);
    if (types[types.len - 1].term() == T.never) try b.trap() else try b.ret(if (outer.result == .void) null else value);
    return b.finish();
}

fn registers(a: A, ts: ty.Types, signature: ty.FnShape, opts: code.calls.Options) !ssa.Signature {
    const sig = signature.get(ts);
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
    if (plan.bytes() != 0 or result.result.isPair() or plan.count != result.params.len) {
        return error.GapInternalSymbolAbi;
    }
    return .{
        .params = try a.dupe(ssa.IrType, result.params),
        .result = result.result,
        .convention = result.convention,
    };
}

/// The body that a trait's method has for `args`.
pub fn implementing(queue: anytype, solver: anytype, method: ids.Def, args: T) !solving.select.Instance {
    return solving.select.resolveInstance(solver, method, args) catch |err| {
        return if (err == error.NoImplementingItem) unwritten(queue, method, args, error.NoImplementingItem) else err;
    };
}

/// The error for a trait's method that has no body for `args`.
pub fn unwritten(queue: anytype, method: ids.Def, args: T, comptime err: anytype) anyerror {
    const ts = queue.ts;
    const tr = queue.q.parent(method) orelse return err;
    const goal = ts.traitGoal(
        tr,
        @import("../types/query.zig").front(queue.q, ts, tr, args) catch |e| return e,
    ) catch |e| return e;
    return missing(queue, goal, ts.make(.{ .fn_def = .{ .def = method, .args = args } }) catch |e| return e, err);
}

/// The error for `what`, which needs an impl of `goal` that nothing here has. Where a macro that did not
/// run may have made that impl, the instance waits for it.
pub fn missing(queue: anytype, goal: T, what: T, comptime err: anytype) anyerror {
    const waits = @import("../items/wf.zig").unexpanded(queue.q, queue.ts, goal) catch |e| return e;
    const name = if (waits) "GapUnexpandedMacro" else @errorName(err);
    queue.out.fault = fmt.allocPrint(queue.a, "{s} {s}", .{
        name,
        intrinsics.typeName(queue, what) catch |e| return e,
    }) catch |e| return e;
    if (!waits) return err;
    queue.out.step = .items;
    return error.GapUnexpandedMacro;
}

pub fn thunk(a: A, ts: ty.Types, signature: ty.FnShape, symbol: u32, opts: code.calls.Options) !ssa.Function {
    const sig = signature.get(ts);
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
    if (pair) args[0] = try b.stackAlloc(plan.slot(), 16);
    const forwarded = args[@intFromBool(pair)..][0..physical.params.len];
    for (forwarded, 0..) |*arg, i| arg.* = try b.param(@intCast(i));
    // The callee owns its argument area, so it gets a copy and not the caller's.
    if (plan.bytes() != 0) {
        const size = mem.alignForward(u32, plan.bytes(), 8);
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

/// The validated, target-normalized link name of `d`, deferring to `GapUnexpandedMacro` when a macro attribute awaits
/// expansion.
pub fn resolveLinkName(queue: anytype, d: ids.Def) ![]const u8 {
    const q = queue.q;
    const raw = linkName(q, d) catch |err| {
        // `#[link_name = env!("X")]`, where X comes from a build script.
        if (err != error.GapForeignName or
            q.fact(d, .shell).metadata.items[d.index].link_name != null or
            !@import("../items/wf.zig").waits(q, d))
        {
            return err;
        }
        queue.out.step = .items;
        return error.GapUnexpandedMacro;
    };
    return normalize(queue.out.target, raw);
}

/// Encodes `name` (optionally qualified by `library`) into `ssa.Import` spelling, escaping `!` and rejecting trailing `?`.
pub fn encodeImport(a: A, library: ?[]const u8, name: []const u8) ![]const u8 {
    if (name.len == 0 or name[name.len - 1] == '?') return error.GapForeignName;
    const lib = library orelse
        return if (mem.findScalar(u8, name, '!') == null) name else mem.concat(a, u8, &.{ "!", name });
    return fmt.allocPrint(a, "{s}!{s}", .{ lib, name });
}

/// The import spelling of a foreign item: `library!name` when its block links a library.
pub fn importName(queue: anytype, block: ids.Def, d: ids.Def) ![]const u8 {
    const name = try resolveLinkName(queue, d);
    const library = try linked.library(queue.a, queue.q, block, queue.out.target);
    return encodeImport(queue.a, library, name);
}

/// Whether `text` is a valid foreign or exported symbol name: optional leading `\x01`
/// (literal-symbol prefix), non-empty body, and no NUL or ASCII control bytes.
pub fn validSymbol(text: []const u8) bool {
    const body = mem.cutPrefix(u8, text, "\x01") orelse text;
    if (body.len == 0) return false;
    for (body) |b| if (b < 0x20 or b == 0x7f) return false;
    return true;
}

/// Canonicalizes a validated symbol name for whether the target prepends `_` to normal C symbols:
/// - Non-underscored targets (ELF, COFF, Wasm): `\x01foo` becomes `foo`.
/// - Underscored targets (Mach-O): `\x01_foo` becomes `foo`, while `\x01foo` keeps `\x01`
///   (distinct from normal `foo`, which the linker prefixes to `_foo`).
pub fn normalizeFor(underscored: bool, text: []const u8) []const u8 {
    const lit = mem.cutPrefix(u8, text, "\x01") orelse return text;
    if (lit.len == 0) return text;
    if (underscored) return if (lit.len > 1 and lit[0] == '_') lit[1..] else text;
    return lit;
}

/// Canonicalizes a validated symbol name for `target`, leaving it unchanged when `target` is null.
pub fn normalize(target: ?ssa.convention.Target, text: []const u8) []const u8 {
    const t = target orelse return text;
    return normalizeFor(@import("assembly.zig").underscored(t), text);
}

/// Whether the crate owning `d` targets an underscored ABI (Darwin/Mach-O).
pub fn crateUnderscored(q: *Worker, d: ids.Def) bool {
    if (q.fact(d, .shell).options.os) |os| return mem.eql(u8, os, "macos");
    return @import("builtin").os.tag.isDarwin();
}

/// As the source has it.
pub fn symbolName(q: *Worker, d: ids.Def) []const u8 {
    return q.text(q.fact(d, .shell).metadata.items[d.index].link_name orelse q.name(d));
}

pub fn linkName(q: *Worker, d: ids.Def) ![]const u8 {
    // An attribute without a string has no name to give.
    if (q.fact(d, .shell).metadata.items[d.index].link_name == null and has(q, d, .link_name)) {
        return error.GapForeignName;
    }
    const text = symbolName(q, d);
    if (!validSymbol(text)) return error.GapForeignName;
    return text;
}

/// The string of `#[key = "..."]`.
fn attributeText(a: A, q: *Worker, d: ids.Def, key: []const u8) !?[]const u8 {
    var result: ?[]const u8 = null;
    for (q.attrs(d)) |place| {
        const home = q.fact(d, .shell);
        const tree = &q.src(d, place).tree;
        if (tree.tag(place.node) != .attr) continue;
        const attr = tree.as(.attr, place.node);
        const segments = tree.list(tree.as(.path, attr.path).segments);
        if (segments.len != 1) continue;
        const v = home.view(place.buffer);
        if (!mem.eql(u8, v.word(@backingInt(tree.token(segments[0]))), key)) continue;
        const i = @backingInt(attr.args.start);
        if (result != null or @backingInt(attr.args.end) - i != 2 or v.tokens.tags[i] != .eq) {
            return error.GapForeignName;
        }
        const name = try @import("../names/builtin.zig").decode(a, v, i + 1);
        if (name.len == 0 or name[0] == 1 or mem.indexOfScalar(u8, name, 0) != null) return error.GapForeignName;
        result = name;
    }
    return result;
}
