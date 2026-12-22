//! Interpreter for monomorphic, lowered bodies on little-endian 64-bit targets.
//! Only scalar bit patterns cross the public boundary. Pointers stay in Memory.
const slices = @import("slices.zig");
const enums = @import("enums.zig");
const virtual = @import("virtual.zig");
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const graph = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const layout = @import("../layout/mod.zig");
const arrays = @import("arrays.zig");
const memory = @import("memory.zig");
const Pointer = memory.Pointer;
const Float = @import("scalar_eval.zig").Float;
const A = std.mem.Allocator;

const Int = @import("scalar_eval.zig").Int;
const dispatch = @import("dispatch.zig");
const constants = @import("constants.zig");
const records = @import("records.zig");
fn range(comptime T: type, items: []const T, r: graph.Range) ![]const T {
    if (r.start > items.len or r.len > items.len - r.start) return error.InvalidGraphRange;
    return items[r.start..][0..r.len];
}

/// What a frame holds for one local.
pub const Local = union(enum) {
    dead,
    /// In memory.
    placed: Pointer,
    /// The memory of a local between two lifetimes.
    resting: Pointer,
    /// A scalar that no pointer can point to is no memory at all, only one of these.
    bits: u128,
    /// One without a value, and what a read of it says.
    none: error{ Uninitialized, PointerAsInteger },

    fn word(local: Local) !u128 {
        return switch (local) {
            .bits => |bits| bits,
            .none => |why| why,
            .dead, .placed, .resting => error.DeadLocal,
        };
    }
};

pub const Slot = struct {
    /// Of no allocation for a scalar that is not in memory: an access through it is refused.
    address: Pointer = .{},
    scalar: ?*Local = null,
    t: ty.Ty,
    len: ?u64 = null,
    vtable: ?Pointer = null,
    variant: ?u32 = null,
    /// The alignment that packed structs on the way here leave. A dereference starts anew.
    most: u32 = free,

    const free: u32 = 1 << 31;
    pub fn by(s: Slot, alignment: u32) u32 {
        return @min(s.most, alignment);
    }
    pub fn part(s: Slot, mem: *const memory.Memory, t: ty.Ty, offset: u64) !Slot {
        return .{ .t = t, .address = try mem.offset(s.address, @intCast(offset)), .most = s.most };
    }
};
pub const Value = struct { bits: u128, t: ty.Ty };

const Shape = struct { size: u64, alignment: u32, offsets: [2]i64 = .{ 0, 0 } };

/// Calls and jumps back that one evaluation may make. A block costs nothing by itself, since a run
/// without either ends. rustc counts blocks that call or jump back (`rustc_mir_transform/src/ctfe_limit.rs`), and its lint
/// `long_running_const_eval` denies a constant at the same count (`LINT_TERMINATOR_LIMIT` in
/// `rustc_const_eval/src/const_eval/machine.rs`). There a crate may allow the lint, and a dependency's
/// lints are capped, so rustc then goes on without end: the hard stop is our own choice, and so is the
/// price of moving bytes.
pub const limit: u64 = 2_000_000;

/// What every frame of one evaluation asks again and again.
const Known = struct {
    shapes: IdMap(ty.Ty, Shape) = .empty,
    bodies: std.AutoHashMapUnmanaged(*const graph.Body, *Locals) = .empty,

    fn deinit(self: *Known, a: A) void {
        self.shapes.deinit(a);
        var it = self.bodies.valueIterator();
        while (it.next()) |about| about.*.destroy(a);
        self.bodies.deinit(a);
    }

    fn localsOf(self: *Known, a: A, body: *const graph.Body) !*Locals {
        if (self.bodies.get(body)) |found| return found;
        const made = try Locals.create(a, body);
        errdefer made.destroy(a);
        try self.bodies.put(a, body, made);
        return made;
    }
};

/// The locals of one body, the same in each of its frames.
const Locals = struct {
    /// Those that no storage statement starts, which live as long as the frame.
    whole: std.DynamicBitSetUnmanaged,
    /// Those that a pointer may point to. Each of their lifetimes needs an identity of its own.
    exposed: std.DynamicBitSetUnmanaged,
    /// Those that never are in memory. They live as long as the frame: no pointer can see the difference.
    scalar: std.DynamicBitSetUnmanaged,
    /// The statements that do something, by block.
    steps: []const []const graph.Statement,
    kept: []const graph.Statement,
    /// What each block calls, once it is known to be the same at every call.
    calls: []Callee,
    /// Found where a local first lives: a type may have no layout and its local no life.
    shapes: []?Shape,

    fn create(a: A, body: *const graph.Body) !*Locals {
        const n = body.locals.len;
        const self = try a.create(Locals);
        errdefer a.destroy(self);
        self.whole = try .initFull(a, n);
        errdefer self.whole.deinit(a);
        self.exposed = try .initEmpty(a, n);
        errdefer self.exposed.deinit(a);
        self.scalar = try .initEmpty(a, n);
        errdefer self.scalar.deinit(a);
        self.shapes = try a.alloc(?Shape, n);
        errdefer a.free(self.shapes);
        @memset(self.shapes, null);
        for (body.statements) |stmt| switch (stmt) {
            .storage_live => |l| {
                const i = @backingInt(l);
                if (i >= n) return error.InvalidLocal;
                if (i > body.args) self.whole.unset(i);
            },
            .assign => |s| switch (s.value) {
                .ref => |r| try self.expose(body, r.place),
                .raw_ref => |r| try self.expose(body, r.place),
                .use, .repeat, .thread_local, .cast, .binary, .checked, .unchecked, .unary, .discriminant, .aggregate, .size_of, .align_of, .runtime_check => {},
            },
            .set_discriminant, .storage_dead, .assume, .copy_nonoverlapping, .fake_read, .ascribe, .mention => {},
        };
        for (body.blocks) |block| if (block.terminator == .drop) try self.expose(body, block.terminator.drop.place);
        for (body.locals, 0..) |local, i| if (!self.exposed.isSet(i) and Int.primitive(local.ty) != null) {
            self.scalar.set(i);
            self.whole.set(i);
        };
        const kept = try a.alloc(graph.Statement, body.statements.len);
        errdefer a.free(kept);
        const steps = try a.alloc([]const graph.Statement, body.blocks.len);
        errdefer a.free(steps);
        self.kept = kept;
        self.steps = steps;
        var n_kept: usize = 0;
        for (body.blocks, steps) |block, *out| {
            const from = n_kept;
            for (try range(graph.Statement, body.statements, block.statements)) |stmt| {
                switch (stmt) {
                    .storage_live, .storage_dead => |l| if (@backingInt(l) < n and self.scalar.isSet(@backingInt(l))) continue,
                    else => {},
                }
                if (n_kept == kept.len) return error.InvalidGraphRange;
                kept[n_kept] = stmt;
                n_kept += 1;
            }
            out.* = kept[from..n_kept];
        }
        self.calls = try a.alloc(Callee, body.blocks.len);
        @memset(self.calls, .unknown);
        return self;
    }
    fn destroy(self: *Locals, a: A) void {
        a.free(self.calls);
        a.free(self.steps);
        a.free(self.kept);
        a.free(self.shapes);
        self.scalar.deinit(a);
        self.exposed.deinit(a);
        self.whole.deinit(a);
        a.destroy(self);
    }
    fn expose(self: *Locals, body: *const graph.Body, p: graph.Place) !void {
        const i = @backingInt(p.local);
        if (i >= body.locals.len) return error.InvalidLocal;
        for (try range(graph.Projection, body.projections, p.path)) |step| if (step == .deref) return;
        self.exposed.set(i);
    }
};

const Callee = union(enum) {
    unknown,
    intrinsic: @import("intrinsics.zig").Binding,
    /// The types and the number of the arguments agree with the call.
    body: struct { body: *const graph.Body, about: *Locals, variadic: bool },
};

pub const Bodies = IdMap(ty.Ty, *const graph.Body);
/// Makes the body of a call when the call runs, so that a branch not taken needs none.
pub const Source = struct {
    context: *anyopaque,
    load: *const fn (*anyopaque, ty.Ty) anyerror!*const graph.Body,
};

pub const Frame = struct {
    a: A,
    ts: ty.Types,
    body: *const graph.Body,
    locals: []Local,
    about: *Locals,
    mem: *memory.Memory,
    table: ?*const records.Table,
    loaded: *constants.Loaded,
    vtables: *virtual.Loaded,
    drops: ?*const dispatch.Table,
    functions: *dispatch.Functions,
    instances: ?*const @import("abi.zig").Instances = null,
    varargs: ?[]const Value = null,
    intrinsics: ?*const @import("intrinsics.zig").Table = null,
    checks: ?@import("calls.zig").Checks,
    fuel: *u64,
    known: *Known,
    source: ?Source = null,
    elements: std.ArrayList(u128) = .empty,

    const Array = struct {
        elem: ty.Ty,
        len: u64,
        stride: u64,
        shape: Shape,

        fn at(arr: Array, mem: *memory.Memory, base: Slot, index: u64) !Slot {
            if (index >= arr.len) return error.OutOfBounds;
            return base.part(mem, arr.elem, index * arr.stride);
        }
    };

    pub fn array(self: *Frame, t: ty.Ty) !Array {
        if (self.ts.tag(t) != .array) return error.GapArrayType;
        const arr = self.ts.get(t).array;
        return self.elementsOf(arr.elem, try arrays.length(self.ts, arr.len));
    }
    fn elementsOf(self: *Frame, t: ty.Ty, len: u64) anyerror!Array {
        const elem = try self.shape(t);
        const info = try layout.array(.{ .size = elem.size, .alignment = elem.alignment }, len);
        return .{ .elem = t, .len = len, .stride = elem.size, .shape = .{ .size = info.size, .alignment = info.alignment } };
    }

    /// Work on many bytes at once counts as steps of 64 bytes each.
    pub fn charge(self: *Frame, bytes: u64) !void {
        return self.step(bytes / 64);
    }
    fn step(self: *Frame, n: u64) !void {
        if (n > self.fuel.*) return error.EvalLimit;
        self.fuel.* -= n;
    }

    fn checkedType(self: *Frame, t: ty.Ty) !ty.Ty {
        if (self.ts.tag(t) != .tuple) return error.GapCheckedTuple;
        const fields = self.ts.items(self.ts.get(t).tuple.elems);
        if (fields.len != 2 or fields[1].term() != ty.Ty.bool) return error.GapCheckedTuple;
        _ = try Int.of(self.ts, fields[0].term());
        return fields[0].term();
    }

    pub fn pointee(self: *Frame, t: ty.Ty) !ty.Ty {
        const elem = try @import("places.zig").pointee(self.ts, t);
        if (slices.fat(self.ts, self.table, t)) return elem;
        if ((self.ts.tag(elem) == .tuple and elem != ty.Ty.unit) or records.nominal(self.ts, elem)) {
            try @import("places.zig").thinWith(self.ts, t, self.table);
            return elem;
        }
        if (self.ts.tag(elem) == .ptr or self.ts.tag(elem) == .ref or self.ts.tag(elem) == .fn_def or self.ts.tag(elem) == .fn_ptr or elem == ty.Ty.unit) return elem;
        if (self.ts.tag(elem) == .array) {
            _ = try self.array(elem);
        } else _ = try Int.storage(self.ts, elem);
        return elem;
    }

    fn tuple(self: *Frame, t: ty.Ty) !?*const records.Record {
        const rec = (self.table orelse return null).getPtr(t) orelse return null;
        if (rec.fault) |err| return err;
        return rec;
    }

    pub fn shape(self: *Frame, whole: ty.Ty) !Shape {
        if (Int.primitive(whole)) |int| return .{ .size = int.bytes, .alignment = int.bytes };
        if (self.known.shapes.get(whole)) |known| return known;
        const s = try self.measure(whole);
        try self.known.shapes.put(self.a, whole, s);
        return s;
    }
    fn measure(self: *Frame, whole: ty.Ty) anyerror!Shape {
        const t = self.ts.bare(whole);
        if (records.nominal(self.ts, t)) {
            const rec = try records.find(self.table, t);
            if (rec.emptyRecord()) return .{ .size = 0, .alignment = rec.info.alignment };
            if (rec.enumeration) |e| return .{ .size = e.info.size, .alignment = e.info.alignment };
            if (rec.info.metadata != .none) return error.GapMetadata;
            return .{ .size = rec.info.size, .alignment = rec.info.alignment };
        }
        if (self.ts.tag(t) == .fn_ptr) return .{ .size = 8, .alignment = 8 };
        if (slices.fat(self.ts, self.table, t)) return .{ .size = 16, .alignment = 8 };
        if (self.ts.tag(t) == .array) return (try self.array(t)).shape;
        if (t == ty.Ty.unit or t == ty.Ty.never or self.ts.tag(t) == .fn_def) return .{ .size = 0, .alignment = 1 };
        if (self.ts.tag(t) == .ptr or self.ts.tag(t) == .ref) {
            _ = try self.pointee(t);
            return .{ .size = 8, .alignment = 8 };
        }
        if (self.ts.tag(t) == .tuple) {
            const fields = self.ts.items(self.ts.get(t).tuple.elems);
            if (try self.tuple(t)) |rec| return .{ .size = rec.info.size, .alignment = rec.info.alignment, .offsets = if (fields.len == 2) .{ @intCast(rec.info.offsets[0]), @intCast(rec.info.offsets[1]) } else .{ 0, 0 } };
            if (fields.len != 2) return error.GapTupleLayout;
            var info: [2]layout.Layout = undefined;
            for (fields, 0..) |f, i| {
                _ = try Int.storage(self.ts, f.term());
                info[i] = try layout.widths.scalar(self.ts, f.term());
            }
            var scratch: [64]u8 align(8) = undefined;
            var stack = std.heap.FixedBufferAllocator.init(&scratch);
            const pair = try layout.record(stack.allocator(), &info, .{});
            return .{ .size = pair.size, .alignment = pair.alignment, .offsets = .{ @intCast(pair.offsets[0]), @intCast(pair.offsets[1]) } };
        }
        _ = try Int.storage(self.ts, t);
        const info = try layout.widths.scalar(self.ts, t);
        return .{ .size = info.size, .alignment = info.alignment };
    }

    fn live(self: *Frame, i: usize) !void {
        if (i >= self.locals.len) return error.InvalidLocal;
        const local = &self.locals[i];
        if (self.about.scalar.isSet(i)) {
            local.* = .{ .none = error.Uninitialized };
            return;
        }
        try self.dead(i);
        const s = self.about.shapes[i] orelse made: {
            const s = try self.shape(self.body.locals[i].ty);
            self.about.shapes[i] = s;
            break :made s;
        };
        try self.charge(s.size);
        const p = if (local.* == .resting) local.resting else try self.mem.alloc(self.a, s.size, s.alignment);
        if (local.* == .resting) self.mem.wake(p);
        local.* = .{ .placed = p };
    }
    fn dead(self: *Frame, i: usize) !void {
        if (i >= self.locals.len) return error.InvalidLocal;
        const local = &self.locals[i];
        switch (local.*) {
            .dead, .resting, .bits, .none => {},
            .placed => |p| if (self.about.exposed.isSet(i)) {
                try self.mem.free(p);
                local.* = .dead;
            } else {
                try self.mem.rest(p);
                local.* = .{ .resting = p };
            },
        }
    }

    fn sequence(self: *Frame, s: Slot) !Array {
        if (self.ts.tag(s.t) == .slice) {
            const len = s.len orelse return error.InvalidSlice;
            return self.elementsOf(self.ts.get(s.t).slice.elem, len);
        }
        return self.array(s.t);
    }
    pub fn place(self: *Frame, p: graph.Place) !Slot {
        const i = @backingInt(p.local);
        if (i >= self.locals.len) return error.InvalidLocal;
        const local = &self.locals[i];
        var slot: Slot = .{ .t = self.body.locals[i].ty };
        switch (local.*) {
            .dead, .resting => return error.DeadLocal,
            .placed => |at| slot.address = at,
            .bits, .none => {
                if (p.path.len != 0) return error.InvalidLocal;
                slot.scalar = local;
                return slot;
            },
        }
        for (try range(graph.Projection, self.body.projections, p.path)) |proj| switch (proj) {
            .deref => {
                slot.len = null;
                if (try slices.meta(self.ts, self.table, slot.t) == .vtable) {
                    slot.vtable = try self.mem.readPointer(try self.mem.offset(slot.address, 8), slot.by(8));
                } else if (slices.fat(self.ts, self.table, slot.t)) slot.len = @intCast(try self.mem.read(try self.mem.offset(slot.address, 8), 8, slot.by(8)));
                slot.t = try self.pointee(slot.t);
                slot.address = try self.mem.readPointer(slot.address, slot.by(8));
                slot.most = Slot.free;
            },
            .field => |f| {
                if (records.nominal(self.ts, slot.t)) {
                    const rec = try records.find(self.table, slot.t);
                    if (rec.enumeration) |*e| {
                        slot.address = try self.mem.offset(slot.address, @intCast(try e.fieldOffset(slot.variant, f)));
                        slot.t = f.ty;
                        slot.variant = null;
                        continue;
                    }
                    const begin = try rec.offset(f);
                    const at = if (begin.dynamic) try @import("measure.zig").evaluateTail(self, rec.*, begin.at, slot.vtable orelse return error.InvalidVtable) else begin.at;
                    slot.address = try self.mem.offset(slot.address, @intCast(at));
                    if (rec.pack) |most| slot.most = slot.by(most);
                    slot.t = f.ty;
                    continue;
                }
                if (self.ts.tag(slot.t) != .tuple) return error.InvalidField;
                const fields = self.ts.items(self.ts.get(slot.t).tuple.elems);
                if (f.index >= fields.len or f.ty != fields[f.index].term()) return error.InvalidField;
                const off = if (try self.tuple(slot.t)) |rec| @as(i64, @intCast(rec.info.offsets[f.index])) else (try self.shape(slot.t)).offsets[f.index];
                slot.address = try self.mem.offset(slot.address, off);
                slot.t = f.ty;
            },
            .index => |by| {
                const id = @backingInt(by);
                if (id >= self.locals.len) return error.InvalidLocal;
                if (self.body.locals[id].ty != ty.Ty.prim(.usize)) return error.InvalidIndexType;
                const n = try self.read(try self.place(.of(by)));
                slot = try (try self.sequence(slot)).at(self.mem, slot, @intCast(n));
            },
            .constant_index => |ci| {
                const arr = try self.sequence(slot);
                if (ci.min_len > arr.len or ci.offset > arr.len) return error.OutOfBounds;
                slot = try arr.at(self.mem, slot, if (ci.from_end) arr.len - ci.offset else ci.offset);
            },
            .subslice => |sub| {
                const arr = try self.sequence(slot);
                if (slot.len == null and self.ts.tag(slot.t) != .array) return error.GapSubslice;
                if (sub.to > arr.len) return error.OutOfBounds;
                const end = if (sub.from_end) arr.len - sub.to else sub.to;
                if (sub.from > end) return error.OutOfBounds;
                slot.address = try self.mem.offset(slot.address, @as(i64, sub.from) * @as(i64, @intCast(arr.stride)));
                if (slot.len != null) slot.len = end - sub.from;
                slot.t = try graph.stepType(self.ts, slot.t, proj);
            },
            .downcast => |index| {
                const e = try enums.get(self.table, slot.t);
                if (slot.variant != null or index >= e.count) return error.InvalidVariant;
                slot.variant = index;
            },
        };
        return slot;
    }

    fn read(self: *Frame, slot: Slot) !u128 {
        const int = try Int.storage(self.ts, slot.t);
        const bits = if (slot.scalar) |local| try local.word() else try self.mem.read(slot.address, int.bytes, slot.by(int.bytes));
        try validate(slot.t, bits);
        if (int.word(bits) != bits) return error.InvalidInteger;
        return bits;
    }

    pub fn write(self: *Frame, slot: Slot, bits: u128) !void {
        const int = try Int.storage(self.ts, slot.t);
        const value = int.word(bits);
        try validate(slot.t, value);
        if (slot.scalar) |local| {
            local.* = .{ .bits = value };
        } else try self.mem.write(slot.address, int.bytes, slot.by(int.bytes), value);
    }

    /// The bytes may have no value, or be part of a pointer. rustc refuses to copy such a scalar; here the
    /// copies that only our own bodies have look the same, so the first use of it is what fails.
    pub fn copy(self: *Frame, dst: Slot, src: Slot, size: u64, alignment: u32) !void {
        if (dst.scalar) |to| {
            to.* = if (src.scalar) |from| from.* else if (self.mem.read(src.address, @intCast(size), alignment)) |bits| .{ .bits = bits } else |err| switch (err) {
                error.Uninitialized, error.PointerAsInteger => |why| .{ .none = why },
                else => return err,
            };
        } else if (src.scalar) |from| {
            try self.mem.write(dst.address, @intCast(size), alignment, try from.word());
        } else try self.mem.copy(dst.address, src.address, size, alignment, false);
    }

    fn validate(t: ty.Ty, value: u128) !void {
        if (t == ty.Ty.bool and value > 1) return error.InvalidBool;
        if (t == ty.Ty.prim(.char) and (value > 0x10ffff or (value >= 0xd800 and value <= 0xdfff))) return error.InvalidChar;
    }

    pub fn operand(self: *Frame, op: graph.Operand) !Value {
        switch (op) {
            .copy, .move => |p| {
                const src = try self.place(p);
                const bits = try self.read(src);
                try self.consume(op, src);
                return .{ .bits = bits, .t = src.t };
            },
            .constant => |c| {
                const bits = try constants.bits(self.ts, self.loaded.pool, c);
                const truncated = (try Int.storage(self.ts, c.ty)).word(bits);
                try validate(c.ty, truncated);
                return .{ .bits = truncated, .t = c.ty };
            },
        }
    }

    pub fn pointerOperand(self: *Frame, op: graph.Operand) anyerror!Slot {
        const s = try self.slotOperand(op);
        _ = try self.pointee(s.t);
        return s;
    }
    /// Where the operand is, which for a constant is a new place.
    pub fn slotOperand(self: *Frame, op: graph.Operand) anyerror!Slot {
        return switch (op) {
            .copy, .move => |p| try self.place(p),
            .constant => |c| held: {
                const s = try self.shape(c.ty);
                const held: Slot = .{ .address = try self.mem.alloc(self.a, s.size, s.alignment), .t = c.ty };
                try self.assign(held, .{ .use = op });
                break :held held;
            },
        };
    }
    pub fn consume(self: *Frame, op: graph.Operand, s: Slot) !void {
        if (op != .move) return;
        if (s.scalar) |local| {
            local.* = .{ .none = error.Uninitialized };
        } else try self.mem.uninit(s.address, (try self.shape(s.t)).size);
    }
    pub fn assign(self: *Frame, dst: Slot, rv: graph.Rvalue) anyerror!void {
        switch (rv) {
            .use => |op| switch (op) {
                .copy, .move => |p| {
                    const src = try self.place(p);
                    if (dst.t != src.t) return error.InvalidAssignment;
                    const s = try self.shape(dst.t);
                    try self.charge(s.size);
                    try self.copy(dst, src, s.size, dst.by(src.by(s.alignment)));
                    if (src.scalar != dst.scalar or !std.meta.eql(src.address, dst.address)) try self.consume(op, src);
                },
                .constant => |c| {
                    if (c.value == .static or c.value == .bytes) return self.loaded.assign(self, dst, c);
                    if (self.ts.tag(dst.t) != .prim and try constants.find(self.loaded.pool, c) != null) return self.loaded.assign(self, dst, c);
                    if (records.nominal(self.ts, dst.t) and (try records.find(self.table, dst.t)).emptyRecord()) {
                        if (c.ty != dst.t or c.value != .zero_sized) return error.InvalidRecord;
                        return;
                    }
                    if (self.ts.tag(dst.t) == .fn_def) {
                        if (c.ty != dst.t or c.value != .zero_sized) return error.InvalidFunctionItem;
                        return;
                    }
                    if (c.value == .zero_sized and dst.t == ty.Ty.unit) return;
                    try self.write(dst, (try self.operand(op)).bits);
                },
            },
            inline .binary, .unchecked, .checked => |b, kind| {
                if (b.op == .offset and kind != .checked) return arrays.evalOffset(self, dst, b.lhs, b.rhs, kind == .unchecked);
                const x = try self.operand(b.lhs);
                const y = try self.operand(b.rhs);
                if (Float.of(x.t)) |float| {
                    if (kind != .binary or x.t != y.t) return error.InvalidFloatOperation;
                    return self.write(dst, try float.binary(b.op, x.bits, y.bits, dst.t));
                }
                if (Float.of(y.t) != null or Float.of(dst.t) != null) return error.InvalidFloatType;
                const int = try Int.of(self.ts, x.t);
                // An amount is unsigned at the width of its own type.
                const right = if (b.op == .shl or b.op == .shr) (try Int.of(self.ts, y.t)).low(y.bits) else y.bits;
                const result = try int.binary(b.op, x.bits, right);
                if (kind == .unchecked and result.overflow) return error.UncheckedOverflow;
                if (kind == .checked) {
                    if (try self.checkedType(dst.t) != x.t) return error.InvalidCheckedType;
                    const pair = try self.shape(dst.t);
                    try self.write(try dst.part(self.mem, x.t, @intCast(pair.offsets[0])), result.bits);
                    try self.mem.write(try self.mem.offset(dst.address, pair.offsets[1]), 1, 1, @intFromBool(result.overflow));
                } else try self.write(dst, result.bits);
            },
            .unary => |u| {
                if (u.op == .ptr_metadata) return slices.evalMetadata(self, dst, u.value);
                const v = try self.operand(u.value);
                if (Float.of(v.t)) |float| {
                    if (u.op != .neg or dst.t != v.t) return error.InvalidFloatOperation;
                    return self.write(dst, float.negate(v.bits));
                }
                try self.write(dst, switch (u.op) {
                    .neg => 0 -% v.bits,
                    .not => if (v.t == ty.Ty.bool) v.bits ^ 1 else ~v.bits,
                    .ptr_metadata => return error.GapPointerMetadata,
                });
            },
            .cast => |c| {
                if (dst.t != c.ty) return error.InvalidCastTarget;
                if (c.kind == .reify_fn) return self.functions.reify(self, dst, c.value);
                if (c.kind == .unsize or c.kind == .ptr_to_ptr) return slices.evalCast(self, dst, c);
                if (c.kind == .transmute or c.kind == .witness) if (try self.reinterpret(dst, c.value)) return;
                if (c.kind == .unsafe_fn or c.kind == .fn_ptr_to_ptr) {
                    const src = try self.slotOperand(c.value);
                    if (self.ts.tag(src.t) != .fn_ptr) return error.InvalidFunctionItem;
                    try self.mem.writePointer(dst.address, dst.by(8), try self.mem.readPointer(src.address, src.by(8)));
                    return self.consume(c.value, src);
                }
                if (c.kind == .expose_address) {
                    const src = try self.pointerOperand(c.value);
                    const p = try self.mem.readPointer(src.address, src.by(8));
                    try self.consume(c.value, src);
                    // An allocation has no address yet.
                    if (p.id != 0) return error.GapExposedAddress;
                    return self.write(dst, p.offset);
                }
                const v = try self.operand(c.value);
                if (c.kind == .transmute and self.ts.tag(self.ts.bare(dst.t)) != .prim) {
                    const n = (try Int.storage(self.ts, v.t)).bytes;
                    if ((try self.shape(dst.t)).size != n) return error.InvalidTransmuteSize;
                    return self.mem.write(dst.address, n, 1, v.bits);
                }
                if (c.kind == .with_exposed_provenance) return self.mem.writePointer(dst.address, dst.by(8), .{ .offset = @truncate((try Int.of(self.ts, v.t)).extend(v.bits)) });
                const bits = switch (c.kind) {
                    .int_to_int => blk: {
                        _ = try Int.of(self.ts, dst.t);
                        break :blk (try Int.of(self.ts, v.t)).extend(v.bits);
                    },
                    .float_to_int => blk: {
                        const from = Float.of(v.t) orelse return error.InvalidFloatType;
                        const to = try Int.of(self.ts, dst.t);
                        if (dst.t == ty.Ty.bool or dst.t == ty.Ty.prim(.char)) return error.InvalidCastTarget;
                        break :blk to.clamp(try from.toInt(v.bits, to.bytes, to.signed));
                    },
                    .int_to_float => blk: {
                        const from = try Int.of(self.ts, v.t);
                        const to = Float.of(dst.t) orelse return error.InvalidFloatType;
                        break :blk to.fromInt(from.extend(v.bits), from.signed);
                    },
                    .float_to_float => blk: {
                        const from = Float.of(v.t) orelse return error.InvalidFloatType;
                        const to = Float.of(dst.t) orelse return error.InvalidFloatType;
                        break :blk from.convert(v.bits, to);
                    },
                    .transmute => blk: {
                        if ((try Int.storage(self.ts, v.t)).bytes != (try Int.storage(self.ts, dst.t)).bytes) return error.InvalidTransmuteSize;
                        break :blk v.bits;
                    },
                    .ptr_to_ptr, .fn_ptr_to_ptr, .expose_address, .with_exposed_provenance, .reify_fn, .unsafe_fn, .closure_fn, .unsize, .dyn_star, .witness => return error.GapNonIntegerCast,
                };
                try self.write(dst, bits);
            },
            inline .ref, .raw_ref => |r| {
                const src = try self.place(r.place);
                if (try self.pointee(dst.t) != src.t) return error.InvalidReference;
                try self.mem.writePointer(dst.address, dst.by(8), src.address);
                // A thin field inside a wide place takes no metadata with it.
                switch (try slices.meta(self.ts, self.table, dst.t)) {
                    .none, .foreign => {},
                    .length => try self.mem.write(try self.mem.offset(dst.address, 8), 8, dst.by(8), src.len orelse return error.InvalidSlice),
                    .vtable => try self.mem.writePointer(try self.mem.offset(dst.address, 8), dst.by(8), src.vtable orelse return error.InvalidVtable),
                }
            },
            .size_of => |t| try self.write(dst, (try self.shape(t)).size),
            .align_of => |t| try self.write(dst, (try self.shape(t)).alignment),
            .repeat => |rep| {
                const arr = try self.array(dst.t);
                if (try arrays.length(self.ts, rep.len) != arr.len) return error.InvalidArrayLength;
                try self.charge(arr.shape.size);
                if (arr.len == 0) return;
                const first = try arr.at(self.mem, dst, 0);
                if (rep.value == .constant and rep.value.constant.ty != first.t) return error.InvalidArrayElement;
                try self.assign(first, .{ .use = rep.value });
                var done = arr.stride;
                while (done < arr.shape.size) {
                    const n = @min(done, arr.shape.size - done);
                    try self.mem.copy(try self.mem.offset(first.address, @intCast(done)), first.address, n, 1, true);
                    done += n;
                }
            },
            .thread_local => |def| try self.loaded.threadAddressEval(self, dst, def),
            .discriminant => |src| try self.write(dst, try enums.evalDiscriminant(self, try self.place(src))),
            .aggregate => |ag| {
                if (ag.kind == .tuple) return records.evalTuple(self, dst, ag.fields);
                if (ag.kind == .adt or ag.kind == .closure or ag.kind == .coroutine) return records.evalAggregate(self, dst, ag);
                if (ag.kind == .raw_ptr) return slices.evalRaw(self, dst, ag);
                if (ag.kind != .array) return error.GapAggregate;
                const arr = try self.array(dst.t);
                if (ag.kind.array != arr.elem) return error.InvalidArrayElement;
                const fields = try range(graph.Operand, self.body.operands, ag.fields);
                if (fields.len != arr.len) return error.InvalidArrayLength;
                try self.charge(arr.shape.size);
                if (self.ts.tag(arr.elem) != .prim) {
                    const types = try self.a.alloc(ty.Ty, fields.len);
                    defer self.a.free(types);
                    const offsets = try self.a.alloc(u64, fields.len);
                    defer self.a.free(offsets);
                    for (types, offsets, 0..) |*t, *off, i| {
                        t.* = arr.elem;
                        off.* = i * arr.stride;
                    }
                    return records.evalFields(self, dst, ag.fields, types, offsets);
                }
                // A later operand may read the first destination element.
                try self.elements.resize(self.a, fields.len);
                for (fields, self.elements.items) |op, *bits| {
                    const val = try self.operand(op);
                    if (val.t != arr.elem) return error.InvalidArrayElement;
                    bits.* = val.bits;
                }
                for (self.elements.items, 0..) |bits, i| try self.write(try arr.at(self.mem, dst, i), bits);
            },
            .runtime_check => |kind| {
                if (dst.t != ty.Ty.bool) return error.InvalidCheckType;
                try self.write(dst, @intFromBool((self.checks orelse return error.GapRuntimeCheck).enabled(kind)));
            },
        }
    }

    /// Bytes keep their provenance, so a pointer may pass through any layout.
    /// False leaves two scalars to the checked path.
    fn reinterpret(self: *Frame, dst: Slot, op: graph.Operand) !bool {
        const p = switch (op) {
            .copy, .move => |p| p,
            .constant => return false,
        };
        const src = try self.place(p);
        if (self.ts.tag(src.t) == .prim and self.ts.tag(dst.t) == .prim) return false;
        const from = try self.shape(src.t);
        const to = try self.shape(dst.t);
        if (from.size != to.size) return error.InvalidTransmuteSize;
        try self.copy(dst, src, to.size, 1);
        try self.consume(op, src);
        return true;
    }

    fn execute(self: *Frame, stmt: *const graph.Statement) !void {
        switch (stmt.*) {
            .assign => |s| try self.assign(try self.place(s.place), s.value),
            .storage_live => |l| try self.live(@backingInt(l)),
            .storage_dead => |l| try self.dead(@backingInt(l)),
            .assume => |op| if ((try self.operand(op)).bits != 1) return error.AssumptionViolated,
            .set_discriminant => |d| try enums.evalSet(self, try self.place(d.place), d.variant),
            .copy_nonoverlapping => |op| try arrays.evalCopy(self, op),
            .fake_read, .ascribe, .mention => return error.NotLowered,
        }
    }

    fn variadicDefinition(self: *Frame, item: ty.Ty, callee: *const graph.Body) !bool {
        const instances = self.instances orelse return false;
        const instance = instances.get(item) orelse return false;
        if (self.ts.tag(instance.signature) != .sig) return error.InvalidSignature;
        const sig = self.ts.get(instance.signature).sig;
        if (!sig.flags.variadic) return false;
        if (sig.abi == .empty) return error.GapVariadicAbi;
        const types = self.ts.items(sig.tys);
        if (types.len != @as(usize, callee.args) + 1) return error.CallArity;
        for (types, 0..) |t, i| {
            if (t.sort != .ty or t.term() != callee.locals[if (i == callee.args) 0 else i + 1].ty) return error.InvalidSignature;
        }
        return true;
    }

    fn bodyOf(self: *Frame, bodies: *const Bodies, item: ty.Ty) !*const graph.Body {
        if (bodies.get(item)) |found| return found;
        const source = self.source orelse return error.GapInstance;
        return source.load(source.context, item);
    }

    fn invoke(self: *Frame, call: @FieldType(graph.Terminator, "call"), known: *Callee, bodies: *const Bodies, fuel: *u64, depth: u8) anyerror!graph.Block {
        switch (known.*) {
            .unknown => {},
            .intrinsic => |op| {
                try @import("intrinsics.zig").evaluate(self, op, try self.place(call.dest), try range(graph.Operand, self.body.operands, call.args));
                return call.target orelse error.InvalidDivergingCall;
            },
            .body => |callee| {
                const dest = try self.place(call.dest);
                try self.callBody(callee.body, callee.about, try range(graph.Operand, self.body.operands, call.args), dest, null, callee.variadic, bodies, fuel, depth);
                return if (dest.t == ty.Ty.never) error.UnreachableExecuted else call.target.?;
            },
        }
        if (call.unwind != .unreachable_) return error.GapCallUnwind;
        const item = try self.functions.callee(self, call.callee);
        if (self.ts.tag(item) != .fn_def) return error.GapCallee;
        const operands = try range(graph.Operand, self.body.operands, call.args);
        if (self.intrinsics) |table| if (table.get(item)) |op| {
            if (call.callee == .constant) known.* = .{ .intrinsic = op };
            try @import("intrinsics.zig").evaluate(self, op, try self.place(call.dest), operands);
            return call.target orelse error.InvalidDivergingCall;
        };
        const resolved = if (try virtual.method(self.vtables.registry, item)) |m| try self.vtables.resolve(self, m, operands) else null;
        const callee = try self.bodyOf(bodies, if (resolved) |v| v.item else item);
        if (operands.len < callee.args or callee.args >= callee.locals.len) return error.CallArity;
        const variadic = if (resolved == null) try self.variadicDefinition(item, callee) else false;
        if (!variadic and operands.len != callee.args) return error.CallArity;
        const dest = try self.place(call.dest);
        if (call.target == null and dest.t != ty.Ty.never) return error.InvalidDivergingCall;
        if (dest.t != callee.locals[0].ty) return error.CallResultType;
        const about = try self.known.localsOf(self.a, callee);
        if (resolved) |v| {
            if ((try virtual.behind(self.ts, self.table, callee.locals[1].ty, v.declared)).from != v.receiver.t) return error.InvalidVtableReceiver;
            try self.callBody(callee, about, operands[1..], dest, v.receiver, false, bodies, fuel, depth);
        } else {
            if (call.callee == .constant) known.* = .{ .body = .{ .body = callee, .about = about, .variadic = variadic } };
            try self.callBody(callee, about, operands, dest, null, variadic, bodies, fuel, depth);
        }
        return if (dest.t == ty.Ty.never) error.UnreachableExecuted else call.target.?;
    }

    fn drop(self: *Frame, d: @FieldType(graph.Terminator, "drop"), bodies: *const Bodies, fuel: *u64, depth: u8) anyerror!graph.Block {
        const place_to_drop = try self.place(d.place);
        const glue = try dispatch.resolve(self.drops, place_to_drop.t, d);
        if (glue == .item) {
            if (d.unwind != .unreachable_) return error.GapDropUnwind;
            const callee = try self.bodyOf(bodies, glue.item);
            if (callee.args != 1 or callee.locals.len < 2 or callee.locals[0].ty != ty.Ty.unit) return error.InvalidDropSignature;
            try dispatch.checkReceiver(self.ts, place_to_drop.t, callee.locals[1].ty);
            try self.callBody(callee, try self.known.localsOf(self.a, callee), &.{}, null, place_to_drop, false, bodies, fuel, depth);
        }
        return d.target;
    }

    fn callBody(self: *Frame, callee: *const graph.Body, about: *Locals, operands: []const graph.Operand, dest: ?Slot, receiver: ?Slot, variadic: bool, bodies: *const Bodies, fuel: *u64, depth: u8) anyerror!void {
        if (depth >= 63) return error.EvalDepthLimit;
        try self.step(1);
        if (callee.phase != .lowered) return error.NotLowered;
        if (callee.spread) return error.GapSpreadArguments;
        const locals = try self.a.alloc(Local, callee.locals.len);
        defer self.a.free(locals);
        @memset(locals, .dead);
        var child: Frame = .{ .a = self.a, .ts = self.ts, .body = callee, .locals = locals, .about = about, .mem = self.mem, .table = self.table, .loaded = self.loaded, .vtables = self.vtables, .drops = self.drops, .instances = self.instances, .intrinsics = self.intrinsics, .checks = self.checks, .functions = self.functions, .fuel = fuel, .known = self.known, .source = self.source };
        defer child.elements.deinit(self.a);
        var whole = about.whole.iterator(.{});
        while (whole.next()) |i| try child.live(i);
        // Copy provenance with the argument bytes. Allocation identities stay
        // valid across the call, and expire when the owning frame returns.
        const fixed = operands[0..if (variadic) callee.args else operands.len];
        for (fixed, (if (receiver == null) @as(usize, 1) else 2)..) |op, i| {
            const dst = try child.place(.of(@fromBackingInt(@as(u32, @intCast(i)))));
            if (op == .constant and op.constant.ty != dst.t) return error.CallArgumentType;
            try self.assign(dst, .{ .use = op });
        }
        if (receiver) |src| try self.mem.writePointer((try child.place(.of(@fromBackingInt(@as(u32, 1))))).address, 8, src.address);
        const tail = operands[fixed.len..];
        const values = try self.a.alloc(Value, tail.len);
        defer self.a.free(values);
        if (variadic) {
            for (tail, values) |op, *value| {
                value.* = try self.operand(op);
                _ = try @import("intrinsics.zig").variadicSize(value.t);
            }
            child.varargs = values;
        }
        try child.run(fuel, bodies, depth + 1);
        if (dest) |dst| if (dst.t != ty.Ty.unit) try child.assign(dst, .{ .use = .{ .move = .of(.ret) } });
        var n = locals.len;
        while (n != 0) {
            n -= 1;
            switch (locals[n]) {
                .placed => |p| try self.mem.free(p),
                .resting => |p| self.mem.release(p),
                .dead, .bits, .none => {},
            }
        }
    }

    fn run(self: *Frame, fuel: *u64, bodies: *const Bodies, depth: u8) !void {
        var current: graph.Block = .entry;
        while (true) {
            if (@backingInt(current) >= self.body.blocks.len) return error.InvalidBlock;
            const block = self.body.blocks[@backingInt(current)];
            for (self.about.steps[@backingInt(current)]) |*stmt| try self.execute(stmt);
            const next: graph.Block = switch (block.terminator) {
                .goto => |target| target,
                .return_ => return if (self.body.locals[0].ty == ty.Ty.never) error.UnreachableExecuted,
                .switch_int => |s| blk: {
                    const v = try self.operand(s.value);
                    const int = try Int.of(self.ts, s.ty);
                    const names: ?enums.Enum = if (s.names == .variants) try enums.get(self.table, (try self.place(try enums.subject(self.body, block, s.value))).t) else null;
                    for (try range(graph.Target, self.body.targets, s.targets)) |target| {
                        const value = if (names) |e| try e.value(target.value) else target.value;
                        if (v.bits == int.word(value)) break :blk target.block;
                    }
                    break :blk s.otherwise orelse return error.UnreachableExecuted;
                },
                .assert => |check| blk: {
                    if ((try self.operand(check.cond)).bits != @intFromBool(check.expected)) return error.AssertionFailed;
                    break :blk check.target;
                },
                .unreachable_ => return error.UnreachableExecuted,
                .call => |call| try self.invoke(call, &self.about.calls[@backingInt(current)], bodies, fuel, depth),
                .tail_call => return error.GapTailCall,
                .drop => |d| try self.drop(d, bodies, fuel, depth),
                .unwind_terminate => return error.ConstantAborted,
                .unwind_resume => return error.GapUnwind,
                .yield, .canceled, .false_edge, .false_unwind => return error.NotLowered,
            };
            if (@backingInt(next) <= @backingInt(current)) try self.step(1);
            current = next;
        }
    }
};

pub fn eval(a: A, ts: ty.Types, body: *const graph.Body, args: []const u128) !u128 {
    return evalWithFuel(a, ts, body, args, limit);
}

pub fn evalWithFuel(a: A, ts: ty.Types, body: *const graph.Body, args: []const u128, fuel: u64) !u128 {
    return evalProgram(a, ts, body, args, &.{}, fuel);
}

pub fn evalProgram(a: A, ts: ty.Types, body: *const graph.Body, args: []const u128, bodies: *const Bodies, fuel: u64) !u128 {
    return program(a, ts, body, args, bodies, fuel, .{});
}

pub const Options = struct { source: ?Source = null, instances: ?*const @import("abi.zig").Instances = null, varargs: ?[]const Value = null, intrinsics: ?*const @import("intrinsics.zig").Table = null, checks: ?@import("calls.zig").Checks = null, vtables: ?*const virtual.Registry = null, table: ?*const records.Table = null, pool: ?*const constants.Pool = null, drops: ?*const dispatch.Table = null };
/// Call a function whose arguments and result are scalars.
pub fn program(a: A, ts: ty.Types, body: *const graph.Body, args: []const u128, bodies: *const Bodies, fuel: u64, opts: Options) !u128 {
    return (try start(a, ts, body, args, bodies, fuel, opts, null)).bits;
}
/// Evaluate the body of a constant or static, and keep its memory in `pool`.
pub fn image(a: A, ts: ty.Types, body: *const graph.Body, bodies: *const Bodies, fuel: u64, opts: Options, pool: *constants.Pool) !constants.ImageId {
    return (try start(a, ts, body, &.{}, bodies, fuel, opts, pool)).image;
}
/// The value that a type spells out: numbers at the leaves, and an enum starts with its variant.
/// A reference has one part, what it points to.
pub fn tree(a: A, ts: ty.Types, pool: *const constants.Pool, table: *const records.Table, value: constants.Value) !ty.Term {
    var mem: memory.Memory = .{};
    defer mem.deinit(a);
    var vtables: virtual.Loaded = .{ .registry = null };
    var functions: dispatch.Functions = .{};
    var loaded: constants.Loaded = .{ .pool = pool };
    defer loaded.deinit(a);
    var fuel: u64 = std.math.maxInt(u64);
    var known: Known = .{};
    defer known.deinit(a);
    var frame: Frame = .{ .a = a, .ts = ts, .body = undefined, .locals = &.{}, .about = undefined, .fuel = &fuel, .known = &known, .mem = &mem, .table = table, .loaded = &loaded, .vtables = &vtables, .drops = null, .checks = null, .functions = &functions };
    return leaf(&frame, .{ .address = try loaded.load(&frame, value.image), .t = value.t });
}
fn number(ts: ty.Types, t: ty.Ty, bits: u128) !ty.Term {
    return ts.make(.{ .ct_int = .{ .ty = t, .w0 = @truncate(bits), .w1 = @truncate(bits >> 32), .w2 = @truncate(bits >> 64), .w3 = @truncate(bits >> 96) } });
}
fn leaf(frame: *Frame, s: Slot) anyerror!ty.Term {
    const ts = frame.ts;
    var out: std.ArrayList(ty.Arg) = .empty;
    defer out.deinit(frame.a);
    switch (ts.get(ts.bare(s.t))) {
        .prim => return number(ts, s.t, try frame.read(s)),
        // As in rustc, an address that was made from a number is a value, and one of an object is not.
        .ptr => {
            switch (try slices.meta(ts, frame.table, s.t)) {
                .none, .foreign => {},
                .length, .vtable => return error.GapStructuralReference,
            }
            return number(ts, s.t, frame.mem.read(s.address, 8, s.by(8)) catch |err| return if (err == error.PointerAsInteger) error.GapStructuralReference else err);
        },
        .array, .slice => {
            const arr = try frame.sequence(s);
            for (0..std.math.cast(usize, arr.len) orelse return error.GapStructuralConstant) |i|
                try out.append(frame.a, .of(.const_, try leaf(frame, try arr.at(frame.mem, s, i))));
        },
        .tuple, .adt => if (s.t != ty.Ty.unit) {
            const rec = try records.lookup(frame.table, s.t);
            if (rec.overlay) return error.GapStructuralUnion;
            var fields = rec.fields;
            var offsets = rec.info.offsets;
            if (rec.enumeration) |e| {
                const variant = try e.variantOf(try @import("enums.zig").evalDiscriminant(frame, s));
                try out.append(frame.a, .of(.const_, try number(ts, ty.Ty.prim(.u32), variant)));
                fields = e.variants[variant];
                offsets = if (fields.len == 0) &.{} else e.info.variants[variant].offsets;
            }
            var whole = s;
            if (rec.pack) |most| whole.most = s.by(most);
            for (fields, offsets) |t, off| try out.append(frame.a, .of(.const_, try leaf(frame, try whole.part(frame.mem, t, off))));
        },
        // Equal contents are equal values, wherever they are.
        .ref => |r| {
            if (r.mutability == .mut or r.ty == ty.Ty.prim(.str) or ts.tag(r.ty) == .dynamic) return error.GapStructuralReference;
            const len: ?u64 = if (ts.tag(r.ty) == .slice) @intCast(try frame.mem.read(try frame.mem.offset(s.address, 8), 8, s.by(8))) else null;
            try out.append(frame.a, .of(.const_, try leaf(frame, .{ .t = r.ty, .address = try frame.mem.readPointer(s.address, s.by(8)), .len = len })));
        },
        else => return error.GapStructuralConstant,
    }
    return ts.make(.{ .ct_tree = .{ .ty = s.t, .fields = try ts.list(out.items) } });
}

const Result = union(enum) { bits: u128, image: constants.ImageId };
fn start(a: A, ts: ty.Types, body: *const graph.Body, args: []const u128, bodies: *const Bodies, fuel: u64, opts: Options, into: ?*constants.Pool) !Result {
    var vtables: virtual.Loaded = .{ .registry = opts.vtables };
    defer vtables.deinit(a);
    var functions: dispatch.Functions = .{};
    defer functions.deinit(a);
    var loaded: constants.Loaded = .{ .pool = opts.pool };
    defer loaded.deinit(a);
    var remaining = fuel;
    var known: Known = .{};
    defer known.deinit(a);
    var mem: memory.Memory = .{};
    defer mem.deinit(a);
    if (body.phase != .lowered) return error.NotLowered;
    if (body.spread) return error.GapSpreadArguments;
    if (args.len != body.args or args.len >= body.locals.len) return error.InvalidArguments;
    const locals = try a.alloc(Local, body.locals.len);
    defer a.free(locals);
    @memset(locals, .dead);
    const about = try known.localsOf(a, body);
    var frame: Frame = .{ .a = a, .ts = ts, .body = body, .locals = locals, .about = about, .fuel = &remaining, .known = &known, .mem = &mem, .table = opts.table, .loaded = &loaded, .vtables = &vtables, .drops = opts.drops, .instances = opts.instances, .varargs = opts.varargs, .intrinsics = opts.intrinsics, .checks = opts.checks, .functions = &functions, .source = opts.source };
    defer frame.elements.deinit(a);

    var whole = about.whole.iterator(.{});
    while (whole.next()) |i| try frame.live(i);
    for (args, 1..) |value, i| {
        const t = body.locals[i].ty;
        if ((try frame.shape(t)).size == 0) {
            if (value != 0) return error.InvalidZeroSizedArgument;
            continue;
        }
        try frame.write(try frame.place(.of(@fromBackingInt(@as(u32, @intCast(i))))), value);
    }
    try frame.run(&remaining, bodies, 0);
    const ret = try frame.place(.of(.ret));
    if (into) |pool| {
        if (ret.scalar == null) return .{ .image = try loaded.capture(&frame, pool, ret.address.id) };
        const s = try frame.shape(ret.t);
        const held: Slot = .{ .address = try mem.alloc(a, s.size, s.alignment), .t = ret.t };
        try frame.copy(held, ret, s.size, s.alignment);
        return .{ .image = try loaded.capture(&frame, pool, held.address.id) };
    }
    return .{ .bits = if ((try frame.shape(ret.t)).size == 0) 0 else try frame.read(ret) };
}
