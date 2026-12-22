//! The native module stores the size and alignment of the object, then signed 32-bit
//! displacements from the slots of its drop glue and methods.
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
const A = std.mem.Allocator;
const Key = struct { source: ty.Ty, interface: ty.Ty };
pub const Method = struct {
    interface: ty.Ty,
    index: u32,
    signature: ty.Sig,
    /// The declaration is `#[track_caller]`, so every implementation is `Instance.location` and its slot takes the argument.
    location: bool = false,
    /// `self` is the object itself, as in `FnOnce::call_once`. `signature` and every entry take a pointer
    /// to it instead, and the entry moves the value out.
    owned: bool = false,
};
pub const size_at = 0;
pub const alignment_at = 8;
const entries_at = 12;
/// About the object behind the pointer.
pub const Info = struct { size: u64, alignment: u32 };
pub const Table = struct { offset: u32, entries: []const ty.Ty, key: Key, info: Info };
pub const Registry = struct {
    methods: IdMap(ty.Ty, Method) = .empty,
    interfaces: IdMap(ty.Ty, []const ty.Ty) = .empty,
    tables: IdMap(Key, Table) = .empty,

    pub fn deinit(self: *Registry, a: A) void {
        self.methods.deinit(a);
        self.interfaces.deinit(a);
        self.tables.deinit(a);
    }

    /// Whether a table for `from` starts with every slot that a table for `to` has: the first supertrait's
    /// does, and one that differs only in auto traits.
    pub fn covers(self: *const Registry, ts: ty.Types, from: ty.Ty, to: ty.Ty) !bool {
        if (from == to) return true;
        const held = self.interfaces.get(from) orelse return error.GapVtable;
        const read = self.interfaces.get(to) orelse return error.GapVtable;
        if (read.len > held.len) return false;
        for (held[0..read.len], read) |a, b| {
            const x = ts.get(a).fn_def;
            const y = ts.get(b).fn_def;
            const left = ts.items(x.args);
            const right = ts.items(y.args);
            // The first argument is the object itself.
            if (x.def != y.def or left.len != right.len or left.len == 0) return false;
            for (left[1..], right[1..]) |l, r| if (!std.meta.eql(l, r)) return false;
        }
        return true;
    }

    pub fn bind(self: *Registry, a: A, ts: ty.Types, module: *ssa.Module, instances: *const calls.Instances, concrete: ty.Ty, info: Info, interface: ty.Ty, slots: []const ty.Ty, entries: []const ty.Ty) !void {
        if (ts.tag(interface) != .dynamic or entries.len == 0 or entries.len != slots.len or entries.len > std.math.maxInt(u29)) return error.InvalidVtable;
        const key: Key = .{ .source = concrete, .interface = interface };
        if (self.tables.contains(key)) return error.DuplicateVtable;
        if (self.interfaces.get(interface)) |previous| {
            if (!std.mem.eql(ty.Ty, previous, slots)) return error.InvalidVtableSlot;
        }
        const ids = try a.alloc(ssa.FnId, entries.len);
        defer a.free(ids);
        for (entries, slots, ids) |item, slot, *id| {
            const instance = instances.get(item) orelse return error.GapInstance;
            if (instance.symbol != null or instance.id >= module.functions.items.len or ts.tag(item) != .fn_def or ts.tag(instance.signature) != .sig) return error.InvalidVtable;
            const sig = ts.get(instance.signature).sig;
            const types = ts.items(sig.tys);
            for (types) |arg| if (arg.sort != .ty) return error.InvalidVtableSignature;
            if (sig.flags.variadic or sig.abi != .empty or types.len < 2 or try places.pointee(ts, types[0].term()) != concrete) return error.InvalidVtableSignature;
            const m = self.methods.get(slot) orelse return error.GapVtableMethod;
            if (m.location and !instance.location) return error.InvalidVtable;
            id.* = if (m.location) instance.id else try instance.pointer();
        }
        for (slots, 0..) |name, index| {
            const m = self.methods.get(name) orelse return error.GapVtableMethod;
            if (m.interface != interface or m.index != index) return error.InvalidVtableSlot;
            if (m.index >= entries.len or ts.tag(m.signature) != .sig) return error.InvalidVtableSlot;
            const declaration = ts.get(m.signature).sig;
            const signature = instances.get(entries[m.index]).?.signature;
            const actual = ts.items(ts.get(signature).sig.tys);
            const expected = ts.items(declaration.tys);
            for (expected) |arg| if (arg.sort != .ty) return error.InvalidVtableSignature;
            if (declaration.flags.variadic or declaration.abi != .empty or actual.len != expected.len or try places.pointee(ts, expected[0].term()) != interface) return error.InvalidVtableSignature;
            for (actual[1..], expected[1..]) |x, y| if (!std.meta.eql(x, y)) return error.InvalidVtableSignature;
        }
        try self.tables.ensureUnusedCapacity(a, 1);
        try self.interfaces.ensureUnusedCapacity(a, 1);
        var header: [entries_at]u8 = undefined;
        std.mem.writeInt(u64, header[size_at..][0..8], info.size, .little);
        std.mem.writeInt(u32, header[alignment_at..][0..4], info.alignment, .little);
        const offset = try module.addVtable(a, &header, ids);
        self.interfaces.putAssumeCapacity(interface, slots);
        self.tables.putAssumeCapacity(key, .{ .key = key, .offset = offset, .entries = entries, .info = info });
    }
};

/// The bytes of a whole table in the module.
pub fn bytes(t: Table) u32 {
    return @intCast(entries_at + t.entries.len * 4);
}
pub fn table(reg: ?*const Registry, source: ty.Ty, interface: ty.Ty) !Table {
    const r = reg orelse return error.GapVtable;
    return r.tables.get(.{ .source = source, .interface = interface }) orelse error.GapVtable;
}
pub fn method(reg: ?*const Registry, item: ty.Ty) !?Method {
    const r = reg orelse return null;
    const m = r.methods.get(item) orelse return null;
    const slots = r.interfaces.get(m.interface) orelse return error.GapVtable;
    if (m.index >= slots.len or slots[m.index] != item) return error.InvalidVtableSlot;
    return m;
}

pub fn target(c: *lower.Context, m: Method, args: []const g.Operand) !ssa.ValueId {
    if (args.len == 0 or m.index > std.math.maxInt(u29)) return error.InvalidVtableSlot;
    const b = c.b;
    const entry = try b.add((try receiver(c, m, args[0])).hi, try b.constU64(entries_at + m.index * 4));
    const offset = try b.load32(entry, 0);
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
    if (try places.pointee(c.ts, try c.operandType(op)) != m.interface) return error.InvalidVtableReceiver;
    return slices.pair(c, op);
}

pub const Loaded = struct {
    registry: ?*const Registry,
    addresses: IdMap(u32, mem.Pointer) = .empty,
    tables: IdMap(u32, Table) = .empty,
    const Entry = struct { item: ty.Ty, receiver: eval.Slot };
    pub fn deinit(self: *Loaded, a: A) void {
        self.addresses.deinit(a);
        self.tables.deinit(a);
    }
    pub fn metadata(self: *Loaded, frame: *eval.Frame, source: ty.Ty, interface: ty.Ty) !mem.Pointer {
        const t = try table(self.registry, source, interface);
        const entry = try self.addresses.getOrPut(frame.a, t.offset);
        if (!entry.found_existing) {
            const ptr = try frame.mem.alloc(frame.a, 0, 4);
            try frame.mem.freeze(ptr);
            try self.tables.put(frame.a, ptr.id, t);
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
        const src = try frame.pointerOperand(args[0]);
        if (try places.pointee(frame.ts, src.t) != m.interface) return error.InvalidVtableReceiver;
        const ptr = try frame.mem.readPointer(src.address, src.by(8));
        const meta = try frame.mem.readPointer(try frame.mem.offset(src.address, 8), src.by(8));
        const found = try self.select(frame.ts, m, ptr, meta);
        try frame.consume(args[0], src);
        return found;
    }
    pub fn of(self: *const Loaded, meta: mem.Pointer) !Table {
        if (meta.offset != 0) return error.InvalidVtable;
        return self.tables.get(meta.id) orelse error.InvalidVtable;
    }
    fn select(self: *Loaded, ts: ty.Types, m: Method, ptr: mem.Pointer, meta: mem.Pointer) !Entry {
        const t = try self.of(meta);
        const registry = self.registry orelse return error.GapVtable;
        if (m.index >= t.entries.len or !try registry.covers(ts, t.key.interface, m.interface)) return error.InvalidVtableSlot;
        return .{ .item = t.entries[m.index], .receiver = .{ .address = ptr, .t = t.key.source } };
    }
};

test "rust.code virtual methods select signed relative entries and preserve receiver identity" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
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
    const concrete_sig = try ts.make(.{ .sig = .{ .abi = .empty, .flags = .{}, .tys = try ts.list(&.{ .of(.ty, ptr), .of(.ty, word), .of(.ty, word) }) } });
    const abstract_sig = try ts.make(.{ .sig = .{ .abi = .empty, .flags = .{}, .tys = try ts.list(&.{ .of(.ty, object), .of(.ty, word), .of(.ty, word) }) } });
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
        try registry.methods.put(a, methods[i], .{ .interface = interface, .index = @intCast(i), .signature = abstract_sig });
        const f = &functions[i];
        f.* = try native.parse(a, if (i == 0) "2 u64 u64 u64; 0 sub 1 2; ret" else "2 u64 u64 u64; 0 add 1 2; ret");
        const args = try a.dupe(g.LocalInfo, f.locals);
        f.locals = args;
        args[1].ty = ptr;
        const stmt = try a.dupe(g.Statement, f.statements);
        f.statements = stmt;
        stmt[0].assign.value.binary.lhs.copy.path.len = 1;
        f.projections = &.{.deref};
        const id = try module.addFunction(a, try lower.lower(a, ts, f));
        try instances.put(a, impls[i], .{ .id = id, .signature = concrete_sig });
        try bodies.put(a, impls[i], f);
    }
    try registry.bind(a, ts, &module, &instances, word, .{ .size = 8, .alignment = 8 }, interface, &methods, &impls);
    var caller = try native.parse(a, "2 u64 u64 u64 u64 u64 u64; 3 copy 1; 4 copy 3; 5 copy 4; goto 1; ret");
    const locals = try a.dupe(g.LocalInfo, caller.locals);
    caller.locals = locals;
    locals[3].ty = ptr;
    locals[4].ty = object;
    locals[5].ty = object;
    const stmts = try a.dupe(g.Statement, caller.statements);
    caller.statements = stmts;
    stmts[0].assign.value = .{ .ref = .{ .kind = .shared, .region = .erased, .place = .of(@fromBackingInt(1)) } };
    stmts[1].assign.value = .{ .cast = .{ .kind = .unsize, .value = .{ .copy = .of(@fromBackingInt(3)) }, .ty = object } };
    caller.projections = &.{.deref};
    stmts[2].assign.value = .{ .ref = .{ .kind = .shared, .region = .erased, .place = .{ .local = @fromBackingInt(4), .path = .{ .len = 1 } } } };
    const blocks = try a.dupe(g.BlockInfo, caller.blocks);
    caller.blocks = blocks;
    caller.operands = &.{ .{ .copy = .of(@fromBackingInt(5)) }, .{ .copy = .of(@fromBackingInt(2)) } };
    var random = std.Random.DefaultPrng.init(199);
    const rng = random.random();
    var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer scratch.deinit();
    for (methods, 0..) |m, i| {
        blocks[0].terminator = .{ .call = .{ .callee = .{ .constant = .{ .ty = m, .value = .zero_sized } }, .dest = .of(.ret), .args = .{ .len = 2 }, .target = @fromBackingInt(1), .unwind = .unreachable_ } };
        const id = try module.addFunction(a, try lower.lowerWith(a, ts, &caller, .{ .vtables = &registry }));
        var code = try native.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, id);
        for (0..2048) |_| {
            defer _ = scratch.reset(.retain_capacity);
            const x = rng.int(u64);
            const y = rng.int(u64);
            const expected = try eval.program(scratch.allocator(), ts, &caller, &.{ x, y }, &bodies, 100, .{ .vtables = &registry });
            try std.testing.expectEqual(@as(u128, if (i == 0) x -% y else x +% y), expected);
            try std.testing.expectEqual(expected, @as(u128, run(x, y)));
        }
    }
}
