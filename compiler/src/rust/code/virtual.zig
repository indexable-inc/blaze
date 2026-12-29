//! The native module stores the size and alignment of the object, then signed 32-bit
//! displacements from the slots of its drop glue and methods. A supertrait whose slots come first reads
//! this same table. Every other one has a whole table at a fixed distance before this one, so an
//! upcast is a subtraction and loads nothing.
//! The evaluator keeps vtable provenance separate from integer metadata.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const lower = @import("lower.zig");
const calls = lower.calls;
const eval = @import("eval.zig");
const mem = @import("memory.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const places = @import("places.zig");
const slices = @import("slices.zig");
const records = @import("records.zig");
const abi = @import("abi.zig");
const Shape = @import("../types/select.zig").Shape;
const A = std.mem.Allocator;
const testing = std.testing;
const ArrayList = std.ArrayList;
pub const Key = struct { source: ty.Ty, interface: ty.Ty };
pub const Method = struct {
    interface: ty.Ty,
    index: u32,
    signature: ty.FnShape,
    /// The declaration is `#[track_caller]`, so every implementation is `Instance.location` and its slot takes the
    /// argument.
    location: bool = false,
    /// `self` is the object itself, as in `FnOnce::call_once`. `signature` and every entry take a pointer
    /// to it instead, and the entry moves the value out.
    owned: bool = false,
};
pub const size_at = 0;
pub const alignment_at = 8;
pub const entries_at = 12;
/// About the object behind the pointer.
pub const Info = struct { size: u64, alignment: u32 };
/// `before` is the bytes of supertraits' tables in front of `offset`.
pub const Table = struct {
    offset: u32,
    before: u32,
    entries: []const ty.Ty,
    key: Key,
    info: Info,

    pub const Bytes = struct { offset: u32, len: u32 };

    /// All bytes of it, with the supertraits' tables.
    pub fn span(t: Table) Bytes {
        return .{ .offset = t.offset - t.before, .len = t.before + size(t.entries.len) };
    }
};

/// A supertrait's table, seen from the table of an object.
pub const Super = struct {
    trait: ty.Ty,
    /// The distance back from the object's table. Zero when both share it.
    before: u32,
    /// Its slots, as positions among the object's slots.
    slots: []const u32,
};
/// What every table of one object type looks like.
pub const Interface = struct {
    slots: []const ty.Ty,
    /// The principal, as `exists_trait` with its arguments normalized. Null when only auto traits are listed.
    trait: ?ty.Ty = null,
    supers: []const Super = &.{},
    /// The bytes of supertraits' tables before this one, a multiple of eight.
    before: u32 = 0,

    /// `slots` starts with `shared` slots of no trait, which start every supertrait's table too.
    /// The principal's own follow in its order. `traits` runs beside `shapes`.
    pub fn arrange(a: A, slots: []const ty.Ty, shared: u32, shapes: []const Shape, traits: []const ty.Ty) !Interface {
        if (shapes.len == 0) return .{ .slots = slots };
        // A shape names methods in the order of their discovery.
        const order = shapes[shapes.len - 1].methods;
        const position = try a.alloc(u32, order.len);
        for (order, shared..) |m, at| position[m] = @intCast(at);
        const placed = try a.alloc(Super, shapes.len);
        const inner = try a.alloc([]const Super, shapes.len);
        for (shapes, traits, placed, inner) |shape, trait, *own, *below| {
            const mine = try a.alloc(u32, shared + shape.methods.len);
            for (mine[0..shared], 0..) |*to, i| to.* = @intCast(i);
            for (shape.methods, mine[shared..]) |m, *to| to.* = position[m];
            var supers: ArrayList(Super) = .empty;
            var before: u32 = 0;
            for (shape.supers) |id| {
                const super = placed[id];
                if (find(supers.items, super.trait, null) != null) continue;
                // Sharing a table shares what lies before it too, so only one supertrait can bring any.
                const shares = std.mem.startsWith(u32, mine, super.slots) and (before == 0 or super.before == 0);
                const at = if (shares) 0 else before + std.mem.alignForward(u32, size(super.slots.len), 8);
                before = @max(before, at + super.before);
                // Diamonds can double the bytes at every level.
                if (before > 1 << 20) return error.VtableOverflow;
                try supers.append(a, .{ .trait = super.trait, .before = at, .slots = super.slots });
                for (inner[id]) |s| {
                    if (find(supers.items, s.trait, at + s.before) == null) {
                        try supers.append(a, .{ .trait = s.trait, .before = at + s.before, .slots = s.slots });
                    }
                }
            }
            // Until a subtrait places it, `before` holds the bytes that come with it.
            own.* = .{ .trait = trait, .before = before, .slots = mine };
            below.* = supers.items;
        }
        const last = shapes.len - 1;
        return .{ .slots = slots, .trait = traits[last], .supers = inner[last], .before = placed[last].before };
    }

    /// The slot that `wanted` calls `index` in the table `before` bytes back, as a position among these slots.
    fn slot(self: Interface, before: u32, wanted: Interface, index: u32) !u32 {
        if (index >= wanted.slots.len) return error.InvalidVtableSlot;
        // Without a trait there is only the glue, at the start of every table.
        const trait = wanted.trait orelse return index;
        if (before == 0 and self.trait == trait) return index;
        const super = find(self.supers, trait, before) orelse return error.InvalidVtableSlot;
        return if (index < super.slots.len) super.slots[index] else error.InvalidVtableSlot;
    }
};

fn find(supers: []const Super, trait: ty.Ty, before: ?u32) ?Super {
    return for (supers) |s| {
        if (s.trait == trait and (before == null or before.? == s.before)) break s;
    } else null;
}

pub fn size(slots: usize) u32 {
    return @intCast(entries_at + slots * 4);
}

pub const Registry = struct {
    methods: IdMap(ty.Ty, Method) = .empty,
    interfaces: IdMap(ty.Ty, Interface) = .empty,
    tables: IdMap(Key, Table) = .empty,
    /// Distinct virtual method items called in this program (`site_id`, stored in `load32.aux`).
    sites: IdMap(ty.Ty, u32) = .empty,
    site_methods: ArrayList(ty.Ty) = .empty,

    pub fn deinit(self: *Registry, a: A) void {
        self.methods.deinit(a);
        self.interfaces.deinit(a);
        self.tables.deinit(a);
        self.sites.deinit(a);
        self.site_methods.deinit(a);
    }

    pub fn siteOf(self: *const Registry, item: ty.Ty) ?u32 {
        return self.sites.get(item);
    }

    pub fn registerSite(self: *Registry, a: A, item: ty.Ty) !u32 {
        const entry = try self.sites.getOrPut(a, item);
        if (!entry.found_existing) {
            const id: u32 = @intCast(self.site_methods.items.len);
            errdefer _ = self.sites.remove(item);
            try self.site_methods.append(a, item);
            entry.value_ptr.* = id;
        }
        return entry.value_ptr.*;
    }

    /// How far before a table of `from` its table of `to` is. Zero for a list that differs only in auto
    /// traits and for a supertrait that shares the table.
    pub fn distance(self: *const Registry, from: ty.Ty, to: ty.Ty) !u32 {
        if (from == to) return 0;
        const have = self.interfaces.get(from) orelse return error.GapVtable;
        const want = self.interfaces.get(to) orelse return error.GapVtable;
        const trait = want.trait orelse return 0;
        if (have.trait == trait) return 0;
        return (find(have.supers, trait, null) orelse return error.GapObjectUpcast).before;
    }

    pub fn bind(
        self: *Registry,
        a: A,
        ts: ty.Types,
        module: *ssa.Module,
        functions: usize,
        instances: *const calls.Instances,
        known: ?*const records.Table,
        concrete: ty.Ty,
        info: Info,
        interface: ty.Ty,
        shape: Interface,
        entries: []const ty.Ty,
    ) !void {
        const slots = shape.slots;
        if (ts.tag(interface) != .dynamic or
            entries.len == 0 or
            entries.len != slots.len or
            entries.len > std.math.maxInt(u29))
        {
            return error.InvalidVtable;
        }
        const key: Key = .{ .source = concrete, .interface = interface };
        if (self.tables.contains(key)) return error.DuplicateVtable;
        if (self.interfaces.get(interface)) |previous| {
            if (!std.mem.eql(ty.Ty, previous.slots, slots)) return error.InvalidVtableSlot;
        }
        const ids = try a.alloc(ssa.FnId, entries.len);
        defer a.free(ids);
        for (entries, slots, ids) |item, slot, *id| {
            const instance = instances.get(item) orelse return error.GapInstance;
            if (instance.symbol() != null or instance.id >= functions or ts.tag(item) != .fn_def) {
                return error.InvalidVtable;
            }
            const sig = instance.signature.get(ts);
            const types = ts.items(sig.tys);
            for (types) |arg| if (arg.sort != .ty) return error.InvalidVtableSignature;
            if (sig.flags.variadic or sig.abi != .empty or types.len < 2) return error.InvalidVtableSignature;
            const m = self.methods.get(slot) orelse return error.GapVtableMethod;
            if (m.location and !instance.location()) return error.InvalidVtable;
            id.* = if (m.location) instance.id else try instance.pointer();
        }
        for (slots, 0..) |name, index| {
            const m = self.methods.get(name) orelse return error.GapVtableMethod;
            if (m.interface != interface or m.index != index) return error.InvalidVtableSlot;
            if (m.index >= entries.len) return error.InvalidVtableSlot;
            const declaration = m.signature.get(ts);
            const signature = instances.get(entries[m.index]).?.signature;
            const actual = signature.items(ts);
            const expected = ts.items(declaration.tys);
            for (expected) |arg| if (arg.sort != .ty) return error.InvalidVtableSignature;
            if (declaration.flags.variadic or declaration.abi != .empty or actual.len != expected.len) {
                return error.InvalidVtableSignature;
            }
            const ends = try behind(ts, known, actual[0].term(), expected[0].term());
            if (ends.from != concrete or ends.to != interface) return error.InvalidVtableSignature;
            for (actual[1..], expected[1..]) |x, y| if (!std.meta.eql(x, y)) return error.InvalidVtableSignature;
        }
        try self.tables.ensureUnusedCapacity(a, 1);
        try self.interfaces.ensureUnusedCapacity(a, 1);
        var header: [entries_at]u8 = undefined;
        std.mem.writeInt(u64, header[size_at..][0..8], info.size, .little);
        std.mem.writeInt(u32, header[alignment_at..][0..4], info.alignment, .little);
        const callees = try a.alloc(ssa.FnId, ids.len);
        defer a.free(callees);
        var back = shape.before;
        var first: ?u32 = null;
        const offset = while (true) {
            // Of the traits that share a table, the one with the most slots describes it.
            var n: usize = if (back == 0) ids.len else 0;
            if (back == 0) @memcpy(callees, ids);
            var nearer: u32 = 0;
            for (shape.supers) |super| {
                if (super.before < back) nearer = @max(nearer, super.before);
                if (super.before != back or super.slots.len <= n) continue;
                n = super.slots.len;
                for (super.slots, callees[0..n]) |at, *id| id.* = ids[at];
            }
            const at = try module.addVtable(a, &header, callees[0..n]);
            if (first == null) first = at;
            if (at != first.? + (shape.before - back)) return error.InvalidVtable;
            if (back == 0) {
                // An upcast goes from one of them to another.
                try module.pieces.append(a, .{
                    .at = first.?,
                    .len = @intCast(module.rodata.items.len - first.?),
                    .alignment = 8,
                    .global = false,
                });
                break at;
            }
            back = nearer;
        };
        self.interfaces.putAssumeCapacity(interface, shape);
        self.tables.putAssumeCapacity(key, .{
            .key = key,
            .offset = offset,
            .before = shape.before,
            .entries = entries,
            .info = info,
        });
    }
};

/// A table, seen from `before` bytes in front of it.
pub const View = struct {
    table: Table,
    before: u32,

    pub fn offset(v: View) u32 {
        return v.table.offset - v.before;
    }

    /// Every byte that code can read from here. Upcasts go further back.
    pub fn span(v: View) Table.Bytes {
        return v.table.span();
    }
};

/// The address of a table. Upcasts read the bytes in front of it, so the reference covers them.
pub fn address(b: *ssa.SsaBuilder, v: View) !ssa.ValueId {
    const all = v.span();
    const start = try b.reinterpret(try b.strPtr(all.offset, all.len), .u64);
    return if (v.offset() == all.offset) start else b.add(start, try b.constU64(v.offset() - all.offset));
}

pub fn table(reg: ?*const Registry, source: ty.Ty, interface: ty.Ty) !Table {
    const r = reg orelse return error.GapVtable;
    return r.tables.get(.{ .source = source, .interface = interface }) orelse error.GapVtable;
}

pub fn method(reg: ?*const Registry, item: ty.Ty) !?Method {
    const r = reg orelse return null;
    const m = r.methods.get(item) orelse return null;
    const slots = (r.interfaces.get(m.interface) orelse return error.GapVtable).slots;
    if (m.index >= slots.len or slots[m.index] != item) return error.InvalidVtableSlot;
    return m;
}

pub fn target(c: *lower.Context, item: ty.Ty, m: Method, args: []const g.Operand) !ssa.ValueId {
    if (args.len == 0 or m.index > std.math.maxInt(u29)) return error.InvalidVtableSlot;
    const b = c.b;
    const entry = try b.add((try receiver(c, m, args[0])).hi, try b.constU64(entries_at + m.index * 4));
    const offset = try b.load32(entry, 0);
    if (c.vtables) |reg| {
        if (reg.siteOf(item)) |site| {
            b.insts.items(.aux)[offset] = site;
        }
    }
    const delta = try (lower.Integer{ .bits = 32, .signed = true }).extend(b, offset);
    return b.add(entry, delta);
}

/// The address of the object and its vtable.
pub fn receiver(c: *lower.Context, m: Method, op: g.Operand) !lower.Pair {
    if (m.owned) {
        if (op == .constant) return error.InvalidVtableReceiver;
        const s = try c.slot(if (op == .copy) op.copy else op.move);
        if (s.t != m.interface) return error.InvalidVtableReceiver;
        return .{ .lo = try s.address(c), .hi = try s.length(c) };
    }
    const t = try c.operandType(op);
    const pointer = try abi.unwrapped(c.ts, c.records, t);
    if (try records.tail(c.ts, c.records, try places.pointee(c.ts, pointer)) != m.interface) {
        return error.InvalidVtableReceiver;
    }
    if (pointer == t) return slices.pair(c, op);
    return switch (try calls.carried(c, op, t, pointer)) {
        .pair => |p| p,
        .none, .word, .memory => error.InvalidVtableReceiver,
    };
}

/// The value and the object behind the receivers `actual` and `declared`: `Pin<&mut T>` and `Pin<&mut dyn Trait>`,
/// or `Rc<T>` and `Rc<dyn Trait>`, whose pointers lead to a struct that ends in it. Such a receiver is its
/// pointer in every call, so a virtual call passes the address alone.
pub fn behind(ts: ty.Types, known: ?*const records.Table, actual: ty.Ty, declared: ty.Ty) !records.Unsized {
    var ends: [2]ty.Ty = undefined;
    for ([_]ty.Ty{ actual, declared }, &ends) |t, *end| end.* = try places.pointee(ts, try abi.unwrapped(ts, known, t));
    return records.unsized(ts, known, ends[0], ends[1]);
}

pub const Loaded = struct {
    registry: ?*const Registry,
    addresses: IdMap(u32, mem.Pointer) = .empty,
    tables: IdMap(u32, View) = .empty,
    /// `declared` is the receiver's type in the trait.
    const Entry = struct { item: ty.Ty, receiver: eval.Slot, declared: ty.Ty };

    pub fn deinit(self: *Loaded, a: A) void {
        self.addresses.deinit(a);
        self.tables.deinit(a);
    }

    pub fn metadata(self: *Loaded, frame: *eval.Frame, source: ty.Ty, interface: ty.Ty) !mem.Pointer {
        return self.view(frame, .{ .table = try table(self.registry, source, interface), .before = 0 });
    }

    /// The table `by` bytes before the one at `meta`.
    pub fn raise(self: *Loaded, frame: *eval.Frame, meta: mem.Pointer, by: u32) !mem.Pointer {
        if (by == 0) return meta;
        const v = try self.of(meta);
        if (by > v.table.before - v.before) return error.InvalidVtable;
        return self.view(frame, .{ .table = v.table, .before = v.before + by });
    }

    pub fn view(self: *Loaded, frame: *eval.Frame, v: View) !mem.Pointer {
        const entry = try self.addresses.getOrPut(frame.a, v.offset());
        if (!entry.found_existing) {
            const ptr = try frame.mem.alloc(frame.a, 0, 4);
            try frame.mem.freeze(ptr);
            try self.tables.put(frame.a, ptr.id, v);
            entry.value_ptr.* = ptr;
        }
        return entry.value_ptr.*;
    }

    pub fn resolve(self: *Loaded, frame: *eval.Frame, m: Method, args: []const g.Operand) !Entry {
        if (args.len == 0) return error.InvalidVtableReceiver;
        if (m.owned) {
            if (args[0] == .constant) return error.InvalidVtableReceiver;
            const object = try frame.place(if (args[0] == .copy) args[0].copy else args[0].move);
            if (object.t != m.interface) return error.InvalidVtableReceiver;
            return self.select(frame.ts, m, object.address, object.vtable orelse return error.InvalidVtable);
        }
        const src = try frame.slotOperand(args[0]);
        const pointer = try abi.unwrapped(frame.ts, frame.table, src.t);
        if (try records.tail(frame.ts, frame.table, try places.pointee(frame.ts, pointer)) != m.interface) {
            return error.InvalidVtableReceiver;
        }
        const ptr = try frame.mem.readPointer(src.address, src.by(frame.mem.word));
        const meta = try frame.mem.readPointer(
            try frame.mem.offset(src.address, frame.mem.word),
            src.by(frame.mem.word),
        );
        const found = try self.select(frame.ts, m, ptr, meta);
        try frame.consume(args[0], src);
        return found;
    }

    pub fn of(self: *const Loaded, meta: mem.Pointer) !View {
        if (meta.offset != 0) return error.NotAVtable;
        return self.tables.get(meta.id) orelse error.NotAVtable;
    }

    fn select(self: *Loaded, ts: ty.Types, m: Method, ptr: mem.Pointer, meta: mem.Pointer) !Entry {
        const v = try self.of(meta);
        const t = v.table;
        const registry = self.registry orelse return error.GapVtable;
        const have = registry.interfaces.get(t.key.interface) orelse return error.GapVtable;
        const at = try have.slot(v.before, registry.interfaces.get(m.interface) orelse return error.GapVtable, m.index);
        if (at >= t.entries.len) return error.InvalidVtableSlot;
        return .{
            .item = t.entries[at],
            .receiver = .{ .address = ptr, .t = t.key.source },
            .declared = m.signature.items(ts)[0].term(),
        };
    }
};

test "rust.code virtual methods select signed relative entries and preserve receiver identity" {
    const native = @import("native_test.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const word = ty.Ty.prim(.u64);
    const interface = try ts.make(.{ .dynamic = .{ .regions = 0, .preds = .no_args, .region = .re_erased } });
    const ptr = try ts.make(.{ .ref = .{ .ty = word, .region = .re_erased, .mutability = .not } });
    const object = try ts.make(.{ .ref = .{ .ty = interface, .region = .re_erased, .mutability = .not } });
    // The receiver is the pointer, then a struct around it.
    for ([_]bool{ false, true }) |wrapped| {
        var known: records.Table = .{};
        var receivers = [2]ty.Ty{ ptr, object };
        const wrapper = @import("../ids.zig").Def.fromRaw(9);
        if (wrapped) {
            for (&receivers, [_]u64{ 8, 16 }) |*t, bytes| {
                const inner = t.*;
                t.* = try ts.make(.{ .adt = .{ .def = wrapper, .args = try ts.list(&.{.of(.ty, inner)}) } });
                try known.put(a, t.*, .{
                    .fields = try a.dupe(ty.Ty, &.{inner}),
                    .info = try @import("../layout/mod.zig").held(a, .{
                        .size = bytes,
                        .alignment = 8,
                        .offsets = &.{0},
                    }),
                    .c = false,
                });
            }
        }
        const concrete_sig: ty.FnShape = .{ .term = try ts.list(&.{
            .of(.ty, receivers[0]),
            .of(.ty, word),
            .of(.ty, word),
        }) };
        const abstract_sig: ty.FnShape = .{ .term = try ts.list(&.{
            .of(.ty, receivers[1]),
            .of(.ty, word),
            .of(.ty, word),
        }) };
        var registry: Registry = .{};
        var module: ssa.Module = .{};
        var instances: calls.Instances = .{};
        var bodies: eval.Bodies = .{};
        var methods: [2]ty.Ty = undefined;
        var impls: [2]ty.Ty = undefined;
        var functions: [2]g.Body = undefined;
        for (0..2) |i| {
            methods[i] = try ts.make(.{ .fn_def = .{ .def = .fromRaw(@intCast(i + 1)), .args = .no_args } });
            impls[i] = try ts.make(.{ .fn_def = .{ .def = .fromRaw(@intCast(i + 3)), .args = .no_args } });
            try registry.methods.put(a, methods[i], .{
                .interface = interface,
                .index = @intCast(i),
                .signature = abstract_sig,
            });
            const f = &functions[i];
            f.* = try native.parse(a, if (i == 0) "2 u64 u64 u64; 0 sub 1 2; ret" else "2 u64 u64 u64; 0 add 1 2; ret");
            const args = try a.dupe(g.LocalInfo, f.locals);
            f.locals = args;
            args[1].ty = receivers[0];
            const stmt = try a.dupe(g.Statement, f.statements);
            f.statements = stmt;
            stmt[0].assign.value.binary.lhs.copy.path.len = if (wrapped) 2 else 1;
            f.projections = if (wrapped)
                try a.dupe(g.Projection, &.{ .{ .field = .{ .index = 0, .ty = ptr } }, .deref })
            else
                &.{.deref};
            const id = try module.addFunction(a, try lower.lowerWith(a, ts, f, .{ .records = &known }));
            try instances.put(a, impls[i], .{ .id = id, .signature = concrete_sig });
            try bodies.put(a, impls[i], f);
        }
        try registry.bind(
            a,
            ts,
            &module,
            module.functions.items.len,
            &instances,
            &known,
            word,
            .{ .size = 8, .alignment = 8 },
            interface,
            .{ .slots = &methods },
            &impls,
        );
        var caller = try native.parse(a, "2 u64 u64 u64 u64 u64 u64; 3 copy 1; 4 copy 3; 5 copy 4; goto 1; ret");
        const locals = try a.dupe(g.LocalInfo, caller.locals);
        caller.locals = locals;
        locals[3].ty = ptr;
        locals[4].ty = object;
        locals[5].ty = receivers[1];
        const stmts = try a.dupe(g.Statement, caller.statements);
        caller.statements = stmts;
        stmts[0].assign.value = .{ .ref = .{ .kind = .shared, .region = .erased, .place = .of(@fromBackingInt(1)) } };
        stmts[1].assign.value = .{ .cast = .{
            .kind = .unsize,
            .value = .{ .copy = .of(@fromBackingInt(3)) },
            .ty = object,
        } };
        caller.projections = &.{.deref};
        stmts[2].assign.value = if (wrapped)
            .{ .aggregate = .{
                .kind = .{ .adt = .{ .def = wrapper, .variant = 0, .args = ts.get(receivers[1]).adt.args } },
                .fields = .{ .start = 2, .len = 1 },
            } }
        else
            .{ .ref = .{
                .kind = .shared,
                .region = .erased,
                .place = .{ .local = @fromBackingInt(4), .path = .{ .len = 1 } },
            } };
        const blocks = try a.dupe(g.BlockInfo, caller.blocks);
        caller.blocks = blocks;
        caller.operands = &.{
            .{ .copy = .of(@fromBackingInt(5)) }, .{ .copy = .of(@fromBackingInt(2)) },
            .{ .copy = .of(@fromBackingInt(4)) },
        };
        var random = std.Random.DefaultPrng.init(199);
        const rng = random.random();
        var scratch = std.heap.ArenaAllocator.init(testing.allocator);
        defer scratch.deinit();
        for (methods, 0..) |m, i| {
            blocks[0].terminator = .{ .call = .{
                .callee = .{ .constant = .{ .ty = m, .value = .zero_sized } },
                .dest = .of(.ret),
                .args = .{ .len = 2 },
                .target = @fromBackingInt(1),
                .unwind = .unreachable_,
            } };
            const id = try module.addFunction(
                a,
                try lower.lowerWith(a, ts, &caller, .{ .vtables = &registry, .records = &known }),
            );
            var code = try calling.publish(a, &module);
            defer code.deinit();
            const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, id);
            for (0..2048) |_| {
                defer _ = scratch.reset(.retain_capacity);
                const x = rng.int(u64);
                const y = rng.int(u64);
                const expected = try eval.program(scratch.allocator(), ts, &caller, &.{ x, y }, &bodies, 100, .{
                    .vtables = &registry,
                    .table = &known,
                });
                try testing.expectEqual(@as(u128, if (i == 0) x -% y else x +% y), expected);
                try testing.expectEqual(expected, @as(u128, run(x, y)));
            }
        }
    }
}

test "rust.code virtual every supertrait's table is whole at the distance its subtrait says" {
    const t = testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Terms are only compared. Each trait has one method, found supertraits first:
    // R; A: R; B: R; C: A + B; D: B + C.
    const none: @FieldType(Shape, "trait") = .{ .def = .fromRaw(1), .args = .no_args };
    const shapes = [_]Shape{
        .{ .trait = none, .methods = &.{0}, .supers = &.{} },
        .{ .trait = none, .methods = &.{ 0, 1 }, .supers = &.{0} },
        .{ .trait = none, .methods = &.{ 0, 2 }, .supers = &.{0} },
        .{ .trait = none, .methods = &.{ 0, 1, 2, 3 }, .supers = &.{ 1, 2 } },
        .{ .trait = none, .methods = &.{ 0, 2, 1, 3, 4 }, .supers = &.{ 2, 3 } },
    };
    var traits: [shapes.len]ty.Ty = undefined;
    for (&traits, 1..) |*trait, i| trait.* = @fromBackingInt(@intCast(i));
    var all: [shapes.len]Interface = undefined;
    for (&all, 0..) |*out, i| {
        // Slot k of the object calls method k - 1. Slot 0 is the glue.
        const slots = try a.alloc(ty.Ty, shapes[i].methods.len + 1);
        @memset(slots, .unit);
        // A shape alone numbers its methods as it finds them.
        const alone = try a.dupe(Shape, shapes[0 .. i + 1]);
        for (alone) |*s| {
            const methods = try a.dupe(u32, s.methods);
            for (methods) |*m| {
                m.* = @intCast(std.mem.indexOfScalar(u32, shapes[i].methods, m.*) orelse shapes[i].methods.len);
            }
            s.methods = methods;
        }
        // Those that it does not inherit are absent from a real one.
        var kept: ArrayList(Shape) = .empty;
        var names: ArrayList(ty.Ty) = .empty;
        var ids: [shapes.len]u32 = undefined;
        for (alone, 0..) |s, k| {
            if (std.mem.indexOfScalar(u32, s.methods, @intCast(shapes[i].methods.len)) != null) continue;
            const supers = try a.dupe(u32, s.supers);
            for (supers) |*id| id.* = ids[id.*];
            ids[k] = @intCast(kept.items.len);
            try kept.append(a, .{ .trait = none, .methods = s.methods, .supers = supers });
            try names.append(a, traits[k]);
        }
        out.* = try .arrange(a, slots, 1, kept.items, names.items);
    }
    try t.expectEqual(0, find(all[1].supers, traits[0], null).?.before);
    try t.expectEqual(0, find(all[3].supers, traits[1], null).?.before);
    // B in C: a header of 12 bytes and three slots.
    try t.expectEqual(24, find(all[3].supers, traits[2], null).?.before);
    try t.expectEqual(24, all[3].before);
    // C in D has a table of its own, with that of B before it.
    try t.expectEqual(32, find(all[4].supers, traits[3], null).?.before);
    try t.expectEqual(56, all[4].before);
    for (all) |object| {
        for (object.supers) |super| {
            const own = all[std.mem.indexOfScalar(ty.Ty, &traits, super.trait).?];
            try t.expectEqual(own.slots.len, super.slots.len);
            try t.expect(super.before + own.before <= object.before);
            // Each cast from the supertrait lands on a table of the object with the same slots.
            for (own.supers) |next| {
                const far = find(object.supers, next.trait, super.before + next.before) orelse
                    return error.MissingTable;
                for (next.slots, far.slots) |inside, slot| try t.expectEqual(slot, super.slots[inside]);
            }
        }
    }
}
