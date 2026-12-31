//! Interpreter for monomorphic, lowered bodies on little-endian 64-bit targets.
//! Only scalar bit patterns cross the public boundary. Pointers stay in Memory.
const slices = @import("slices.zig");
const enums = @import("enums.zig");
const virtual = @import("virtual.zig");
const std = @import("std");
const interchangeable = @import("../types/relate.zig").interchangeable;
const integerTerm = @import("../types/numbers.zig").integerTerm;
const IdMap = @import("../map.zig").Map;
const graph = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const ids = @import("../ids.zig");
const layout = @import("../layout/mod.zig");
const arrays = @import("arrays.zig");
const numbers = @import("numbers.zig");
const memory = @import("memory.zig");
const Pointer = memory.Pointer;
const Float = @import("scalar_eval.zig").Float;
const A = std.mem.Allocator;

const Int = @import("scalar_eval.zig").Int;
const dispatch = @import("dispatch.zig");
const constants = @import("constants.zig");
const records = @import("records.zig");
const ArrayList = std.ArrayList;

fn range(comptime T: type, items: []const T, r: graph.Range) ![]const T {
    if (r.start > items.len or r.len > items.len - r.start) return error.InvalidGraphRange;
    return items[r.start..][0..r.len];
}

pub const Slot = struct {
    address: Pointer,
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

const Shape = struct {
    size: u64,
    alignment: u32,
    offsets: [2]i64 = .{ 0, 0 },
    /// The type has no value, so nothing reads one. Its place, and a reference to it, are fine.
    uninhabited: bool = false,

    pub fn readable(s: Shape) !void {
        if (s.uninhabited) return error.UninhabitedValue;
    }
};

/// Like rustc's long_running_const_eval lint we count calls and backwards jumps.
/// We must stop even when the lint would be capped. Charge each call-free jump and each
/// batch of eight calls sharing frame storage (e.g. two slice splits per byte
/// copied during integer conversions). Byte traffic has its own charge.
pub const limit: u64 = 2_000_000;

/// Approximate CPU time by calls and back edges, independent of host load. A
/// generated table can spend 1024 more per output byte (long division and byte
/// conversions for each limb). Cap the allowance so a huge declared result
/// cannot buy an arbitrary run. Keep the original bound on bulk memory traffic.
fn imageFuel(base: u64, bytes: u64) u64 {
    return base +| @min(bytes *| 1024, base *| 4);
}

/// What frames ask again and again. A program whose bodies stay has one for all its evaluations, so that each body
/// is decoded once: a constant in generic code is evaluated for every type, and calls the same functions each time.
pub const Known = struct {
    a: A,
    shapes: IdMap(ty.Ty, Shape) = .empty,
    /// What `Source.frozen` said.
    frozen: IdMap(ty.Ty, bool) = .empty,
    bodies: std.AutoHashMapUnmanaged(*const graph.Body, *Locals) = .empty,

    pub fn deinit(self: *Known) void {
        self.shapes.deinit(self.a);
        self.frozen.deinit(self.a);
        var it = self.bodies.valueIterator();
        while (it.next()) |about| about.*.destroy(self.a);
        self.bodies.deinit(self.a);
    }

    /// Of a body that another one calls.
    fn localsOf(self: *Known, ts: ty.Types, pool: ?*const constants.Pool, body: *const graph.Body) !*Locals {
        if (self.bodies.get(body)) |found| return found;
        const made = try Locals.create(self.a, ts, pool, body, .called);
        errdefer made.destroy(self.a);
        try self.bodies.put(self.a, body, made);
        return made;
    }
};

/// The locals of one body, the same in each of its frames.
const Locals = struct {
    /// Those with a place that no storage statement starts, which live as long as the frame.
    whole: []u32,
    /// The registers of a new frame.
    registers: []numbers.Register,
    /// Those that a pointer may point to. Each of their lifetimes needs an identity of its own.
    exposed: std.DynamicBitSetUnmanaged,
    /// Found where a local first lives: a type may have no layout and its local no life.
    shapes: []?Shape,
    numbers: numbers.Numbers,
    /// What each block calls, once it is known to be the same at every call.
    calls: []Callee,
    /// Of all `Callee.direct`.
    passes: std.heap.ArenaAllocator,

    fn create(
        a: A,
        ts: ty.Types,
        pool: ?*const constants.Pool,
        body: *const graph.Body,
        entry: numbers.Entry,
    ) !*Locals {
        const n = body.locals.len;
        const self = try a.create(Locals);
        errdefer a.destroy(self);
        self.passes = .init(a);
        var whole: std.DynamicBitSetUnmanaged = try .initFull(a, n);
        defer whole.deinit(a);
        self.exposed = try .initEmpty(a, n);
        errdefer self.exposed.deinit(a);
        self.shapes = try a.alloc(?Shape, n);
        errdefer a.free(self.shapes);
        @memset(self.shapes, null);
        self.numbers = try .create(a, ts, pool, body, entry);
        errdefer self.numbers.destroy(a);
        self.calls = try a.alloc(Callee, body.blocks.len);
        errdefer a.free(self.calls);
        @memset(self.calls, .unknown);
        for (body.statements) |stmt| switch (stmt) {
            .storage_live => |l| {
                const i = @backingInt(l);
                if (i >= n) return error.InvalidLocal;
                if (i > body.args) whole.unset(i);
            },
            .assign => |s| switch (s.value) {
                .ref => |r| try self.expose(body, r.place),
                .raw_ref => |r| try self.expose(body, r.place),
                .use,
                .repeat,
                .thread_local,
                .cast,
                .binary,
                .checked,
                .unchecked,
                .unary,
                .discriminant,
                .aggregate,
                .size_of,
                .align_of,
                .runtime_check,
                => {},
            },
            .set_discriminant, .storage_dead, .assume, .copy_nonoverlapping, .fake_read, .ascribe, .mention => {},
        };
        for (body.blocks) |block| if (block.terminator == .drop) try self.expose(body, block.terminator.drop.place);
        self.registers = try a.alloc(numbers.Register, self.numbers.count);
        errdefer a.free(self.registers);
        @memset(self.registers, .{});
        var places: ArrayList(u32) = .empty;
        errdefer places.deinit(a);
        var it = whole.iterator(.{});
        while (it.next()) |i| switch (self.numbers.home(@fromBackingInt(@as(u32, @intCast(i))))) {
            .nothing => {},
            .register => |r| self.registers[r].start(),
            .memory => try places.append(a, @intCast(i)),
        };
        self.whole = try places.toOwnedSlice(a);
        return self;
    }

    fn destroy(self: *Locals, a: A) void {
        self.passes.deinit();
        a.free(self.calls);
        self.numbers.destroy(a);
        a.free(self.shapes);
        self.exposed.deinit(a);
        a.free(self.whole);
        a.free(self.registers);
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
    body: struct { body: *const graph.Body, about: *Locals, variadic: bool, direct: enum { untried, no } = .untried },
    /// The same, where nothing but numbers goes over, whose types agree too.
    direct: struct {
        body: *const graph.Body,
        about: *Locals,
        args: []const Pass,
        from: ?u32,
        to: ?u32,
        target: graph.Block,
    },

    const Pass = struct { from: union(enum) { held: numbers.Held, bits: u128 }, to: u32 };
};

pub const Bodies = IdMap(ty.Ty, *const graph.Body);
/// Makes the body of a call when the call runs, so that a branch not taken needs none.
pub const Source = struct {
    reflect: ?*const fn (
        *anyopaque,
        *Frame,
        @import("intrinsics.zig").Reflection,
        Slot,
        []const graph.Operand,
    ) anyerror!void = null,
    /// Whether the body of a definition reports the place of its call as its own.
    tracked: *const fn (*anyopaque, ids.Def) anyerror!bool,
    /// The library's record of a place.
    located: *const fn (*anyopaque, constants.Site) anyerror!constants.ImageId,
    /// Whether a type has no interior mutability.
    frozen: *const fn (*anyopaque, ty.Ty) anyerror!bool,
    context: *anyopaque,
    load: *const fn (*anyopaque, ty.Ty, *Frame) anyerror!*const graph.Body,
    /// The first body is about to call the second for the first time.
    enters: *const fn (*anyopaque, *const graph.Body, *const graph.Body) anyerror!void,
};

/// Where a local of a frame is that is no number.
const Room = struct {
    at: Pointer = .{},
    /// `resting`: between two lifetimes, for the next one.
    state: enum { none, live, resting } = .none,
};
/// Where a result goes.
const Dest = struct { t: ty.Ty, to: union(enum) { nothing, register: u32, slot: Slot } };

pub const Frame = struct {
    a: A,
    ts: ty.Types,
    body: *const graph.Body,
    /// `about.numbers` says which local has which of the two.
    rooms: []Room,
    registers: []numbers.Register,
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
    traffic: ?*u64 = null,
    known: *Known,
    source: ?Source = null,
    caller: ?*const Frame = null,
    /// The block that runs.
    at: graph.Block = .entry,
    elements: ArrayList(u128) = .empty,
    // Siblings cannot overlap. Reuse the storage, never the allocation identities.
    next_rooms: ArrayList(Room) = .empty,
    next_registers: ArrayList(numbers.Register) = .empty,
    calls: u3 = 0,
    called_since_jump: bool = false,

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
        const info = try layout.array(
            .{ .size = elem.size, .alignment = elem.alignment, .uninhabited = elem.uninhabited },
            len,
        );
        return .{
            .elem = t,
            .len = len,
            .stride = elem.size,
            .shape = .{ .size = info.size, .alignment = info.alignment, .uninhabited = info.uninhabited },
        };
    }

    /// Work on many bytes at once counts as steps of 1024 bytes each, so that a table of 16 MB, which `new` makes and
    /// two more functions hand on, is far from the limit.
    pub fn charge(self: *Frame, bytes: u64) !void {
        const n = bytes / 1024;
        if (n == 0) return;
        if (self.traffic) |left| {
            if (n > left.*) return error.EvalLimit;
            left.* -= n;
        }
        try self.step(n);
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
        if (self.ts.tag(elem) == .ptr or
            self.ts.tag(elem) == .ref or
            self.ts.tag(elem) == .fn_def or
            self.ts.tag(elem) == .fn_ptr or
            elem == ty.Ty.unit)
        {
            return elem;
        }
        if (self.ts.tag(elem) == .array) {
            _ = try self.array(elem);
        } else _ = try Int.storage(self.ts, elem);
        return elem;
    }

    fn tuple(self: *Frame, t: ty.Ty) !?*const records.Record {
        const rec = (self.table orelse return null).get(t) orelse return null;
        if (rec.refused) |r| return r.err;
        return rec;
    }

    /// Without a source no type is known, and every pointer may write.
    fn frozen(self: *Frame, t: ty.Ty) !bool {
        const source = self.source orelse return false;
        if (self.ts.tag(t) == .prim) return true;
        if (self.known.frozen.get(t)) |known| return known;
        const answer = try source.frozen(source.context, t);
        try self.known.frozen.put(self.known.a, t, answer);
        return answer;
    }

    pub fn shape(self: *Frame, whole: ty.Ty) !Shape {
        if (Int.primitive(self.ts, whole)) |int| return .{ .size = int.bytes, .alignment = int.bytes };
        if (self.known.shapes.get(whole)) |known| return known;
        const s = try self.measure(whole);
        try self.known.shapes.put(self.known.a, whole, s);
        return s;
    }

    fn measure(self: *Frame, whole: ty.Ty) anyerror!Shape {
        const t = self.ts.bare(whole);
        if (records.nominal(self.ts, t)) {
            const rec = try records.lookup(self.table, t);
            if (rec.emptyRecord()) {
                return .{ .size = 0, .alignment = rec.info.alignment, .uninhabited = rec.info.uninhabited };
            }
            if (rec.enumeration) |e| {
                return .{ .size = e.info.size, .alignment = e.info.alignment, .uninhabited = e.info.uninhabited };
            }
            if (rec.info.metadata != .none) return error.GapMetadata;
            return .{ .size = rec.info.size, .alignment = rec.info.alignment, .uninhabited = rec.info.uninhabited };
        }
        if (self.ts.tag(t) == .fn_ptr) return .{ .size = self.ts.word(), .alignment = self.ts.word() };
        if (slices.fat(self.ts, self.table, t)) return .{ .size = 2 * self.ts.word(), .alignment = self.ts.word() };
        if (self.ts.tag(t) == .array) return (try self.array(t)).shape;
        if (t == ty.Ty.unit or t == ty.Ty.never or self.ts.tag(t) == .fn_def) {
            return .{ .size = 0, .alignment = 1, .uninhabited = t == ty.Ty.never };
        }
        if (self.ts.tag(t) == .ptr or self.ts.tag(t) == .ref) {
            _ = try self.pointee(t);
            return .{ .size = self.ts.word(), .alignment = self.ts.word() };
        }
        if (self.ts.tag(t) == .tuple) {
            const fields = self.ts.items(self.ts.get(t).tuple.elems);
            if (try self.tuple(t)) |rec| {
                return .{
                    .size = rec.info.size,
                    .alignment = rec.info.alignment,
                    .uninhabited = rec.info.uninhabited,
                    .offsets = if (fields.len == 2)
                        .{ @intCast(rec.info.offsets[0]), @intCast(rec.info.offsets[1]) }
                    else
                        .{ 0, 0 },
                };
            }
            if (fields.len != 2) return error.GapTupleLayout;
            var info: [2]layout.Layout = undefined;
            for (fields, 0..) |f, i| {
                _ = try Int.storage(self.ts, f.term());
                info[i] = try layout.widths.scalar(self.ts, f.term());
            }
            var scratch: [64]u8 align(8) = undefined;
            var stack = std.heap.FixedBufferAllocator.init(&scratch);
            const pair = try layout.unsizable(stack.allocator(), &info, .{});
            return .{
                .size = pair.size,
                .alignment = pair.alignment,
                .offsets = .{ @intCast(pair.offsets[0]), @intCast(pair.offsets[1]) },
            };
        }
        _ = try Int.storage(self.ts, t);
        const info = try layout.widths.scalar(self.ts, t);
        return .{ .size = info.size, .alignment = info.alignment };
    }

    fn live(self: *Frame, i: usize) !void {
        const own = switch (self.about.numbers.home(@fromBackingInt(@as(u32, @intCast(i))))) {
            .nothing => return,
            .register => |r| {
                self.registers[r].start();
                return;
            },
            .memory => |m| if (m < self.rooms.len) &self.rooms[m] else return error.InvalidLocal,
        };
        try self.dead(i);
        const s = self.about.shapes[i] orelse made: {
            const s = try self.shape(self.body.locals[i].ty);
            self.about.shapes[i] = s;
            break :made s;
        };
        try self.charge(s.size);
        if (own.state == .resting) self.mem.wake(own.at) else own.at = try self.mem.alloc(self.a, s.size, s.alignment);
        own.state = .live;
    }

    fn dead(self: *Frame, i: usize) !void {
        const own = switch (self.about.numbers.home(@fromBackingInt(@as(u32, @intCast(i))))) {
            .nothing, .register => return,
            .memory => |m| if (m < self.rooms.len) &self.rooms[m] else return error.InvalidLocal,
        };
        if (own.state != .live) return;
        if (self.about.exposed.isSet(i)) {
            try self.mem.free(own.at);
            own.state = .none;
        } else {
            try self.mem.rest(own.at);
            own.state = .resting;
        }
    }

    /// The place of a local that is no number.
    fn room(self: *const Frame, l: graph.Local) !Pointer {
        const m = switch (self.about.numbers.home(l)) {
            .nothing, .register => return error.DeadLocal,
            .memory => |m| m,
        };
        if (m >= self.rooms.len) return error.InvalidLocal;
        return if (self.rooms[m].state == .live) self.rooms[m].at else error.DeadLocal;
    }

    fn sequence(self: *Frame, s: Slot) !Array {
        if (self.ts.tag(s.t) == .slice) {
            const len = s.len orelse return error.InvalidSlice;
            return self.elementsOf(self.ts.get(s.t).slice.elem, len);
        }
        return self.array(s.t);
    }

    pub fn place(self: *Frame, p: graph.Place) !Slot {
        var slot: Slot = .{ .address = try self.room(p.local), .t = self.body.locals[@backingInt(p.local)].ty };
        for (try range(graph.Projection, self.body.projections, p.path)) |proj| switch (proj) {
            .deref => {
                slot.len = null;
                if (try slices.meta(self.ts, self.table, slot.t) == .vtable) {
                    slot.vtable = try self.mem.readPointer(
                        try self.mem.offset(slot.address, self.mem.word),
                        slot.by(self.mem.word),
                    );
                } else if (slices.fat(self.ts, self.table, slot.t)) {
                    slot.len = @intCast(try self.mem.read(
                        try self.mem.offset(slot.address, self.mem.word),
                        self.mem.word,
                        slot.by(self.mem.word),
                    ));
                }
                slot.t = try self.pointee(slot.t);
                slot.address = try self.mem.readPointer(slot.address, slot.by(self.mem.word));
                slot.most = Slot.free;
            },
            .field => |f| {
                if (records.nominal(self.ts, slot.t)) {
                    const rec = try records.lookup(self.table, slot.t);
                    if (rec.enumeration) |e| {
                        slot.address = try self.mem.offset(slot.address, @intCast(try e.fieldOffset(slot.variant, f)));
                        slot.t = f.ty;
                        slot.variant = null;
                        continue;
                    }
                    const begin = try rec.offset(f);
                    const at = if (begin.dynamic)
                        try @import("measure.zig").evaluateTail(
                            self,
                            rec,
                            begin.at,
                            slot.vtable orelse return error.InvalidVtable,
                        )
                    else
                        begin.at;
                    slot.address = try self.mem.offset(slot.address, @intCast(at));
                    if (rec.pack) |most| slot.most = slot.by(most);
                    slot.t = f.ty;
                    continue;
                }
                if (self.ts.tag(slot.t) != .tuple) return error.InvalidField;
                const fields = self.ts.items(self.ts.get(slot.t).tuple.elems);
                if (f.index >= fields.len or f.ty != fields[f.index].term()) return error.InvalidField;
                const off = if (try self.tuple(slot.t)) |rec|
                    @as(i64, @intCast(rec.info.offsets[f.index]))
                else
                    (try self.shape(slot.t)).offsets[f.index];
                slot.address = try self.mem.offset(slot.address, off);
                slot.t = f.ty;
            },
            .index => |local| {
                const id = @backingInt(local);
                if (id >= self.body.locals.len) return error.InvalidLocal;
                if (self.body.locals[id].ty != ty.Ty.prim(.usize)) return error.InvalidIndexType;
                const n = if (self.about.numbers.held(self.body, .{ .copy = .of(local) })) |held|
                    try held.take(self.registers)
                else
                    try self.read(.{ .address = try self.room(local), .t = .prim(.usize) });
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
        const bits = try self.mem.read(slot.address, int.bytes, slot.by(int.bytes));
        try validate(slot.t, bits);
        if (int.word(bits) != bits) return error.InvalidInteger;
        return bits;
    }

    pub fn write(self: *Frame, slot: Slot, bits: u128) !void {
        const int = try Int.storage(self.ts, slot.t);
        const value = int.word(bits);
        try validate(slot.t, value);
        try self.mem.write(slot.address, int.bytes, slot.by(int.bytes), value);
    }

    fn validate(t: ty.Ty, value: u128) !void {
        if (!numbers.valid(t, value)) return if (t == ty.Ty.bool) error.InvalidBool else error.InvalidChar;
    }

    pub fn operand(self: *Frame, op: graph.Operand) !Value {
        switch (op) {
            .copy, .move => |p| {
                if (self.about.numbers.held(self.body, op)) |held| {
                    const t = if (p.path.len == 0)
                        self.body.locals[@backingInt(p.local)].ty
                    else
                        self.body.projections[p.path.start].field.ty;
                    return .{ .bits = try held.take(self.registers), .t = t };
                }
                const src = try self.place(p);
                const bits = try self.read(src);
                if (op == .move) try self.mem.uninit(src.address, (try self.shape(src.t)).size);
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

    /// Where the operand is, which for a constant or a register is a place until the statement ends.
    pub fn slotOperand(self: *Frame, op: graph.Operand) anyerror!Slot {
        return switch (op) {
            .copy, .move => |p| if (self.about.numbers.held(self.body, op) == null)
                try self.place(p)
            else
                try self.placed(op, try graph.operandType(self.ts, self.body.locals, self.body.projections, op)),
            .constant => |c| try self.placed(op, c.ty),
        };
    }

    fn placed(self: *Frame, op: graph.Operand, t: ty.Ty) !Slot {
        const s = try self.shape(t);
        const out: Slot = .{ .address = try self.mem.temporary(self.a, s.size, s.alignment), .t = t };
        try self.assign(out, .{ .use = op });
        return out;
    }

    fn destination(self: *Frame, p: graph.Place) !Dest {
        if (p.path.len == 0) switch (self.about.numbers.home(p.local)) {
            .nothing => return .{ .t = ty.Ty.unit, .to = .nothing },
            .register => |r| return .{ .t = self.body.locals[@backingInt(p.local)].ty, .to = .{ .register = r } },
            .memory => {},
        };
        const s = try self.place(p);
        return .{ .t = s.t, .to = .{ .slot = s } };
    }

    /// For what can write only to memory. `settle` then takes the result where it belongs.
    fn open(self: *Frame, d: Dest) !Slot {
        return switch (d.to) {
            .slot => |s| s,
            .nothing, .register => .{ .t = d.t, .address = try self.mem.number(self.a) },
        };
    }

    fn settle(self: *Frame, d: Dest, from: Slot) !void {
        if (d.to == .register) try self.registers[d.to.register].put(self.read(from));
    }

    /// A copy of a number that has no value is no value either.
    fn store(self: *Frame, dst: Slot, found: anyerror!u128) !void {
        return self.write(
            dst,
            found catch |err|
                return if (err == error.Uninitialized)
                    self.mem.uninit(dst.address, (try self.shape(dst.t)).size)
                else
                    err,
        );
    }

    /// Whether a copy of `p` may be one that only our bodies have: of a local, or of a half of a checked result.
    /// Those may have no value. Every other read of a number is the program's. See `numbers.Register`.
    pub fn ours(self: *const Frame, p: graph.Place) bool {
        return p.path.len == 0 or
            (p.path.len == 1 and self.ts.tag(self.body.locals[@backingInt(p.local)].ty) == .tuple);
    }

    pub fn consume(self: *Frame, op: graph.Operand, s: Slot) !void {
        if (op == .move) try self.mem.uninit(s.address, (try self.shape(s.t)).size);
    }

    fn assignArray(self: *Frame, dst: Slot, elem: ty.Ty, operands: graph.Range) anyerror!void {
        const arr = try self.array(dst.t);
        if (!try interchangeable(self.ts, elem, arr.elem)) return error.InvalidArrayElement;
        const fields = try range(graph.Operand, self.body.operands, operands);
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
            return records.evalFields(self, dst, operands, types, offsets);
        }
        // A later operand may read the first destination element.
        try self.elements.resize(self.a, fields.len);
        for (fields, self.elements.items) |op, *bits| {
            const val = try self.operand(op);
            if (!try interchangeable(self.ts, val.t, arr.elem)) return error.InvalidArrayElement;
            bits.* = val.bits;
        }
        for (self.elements.items, 0..) |bits, i| try self.write(try arr.at(self.mem, dst, i), bits);
    }

    pub fn assign(self: *Frame, dst: Slot, rv: graph.Rvalue) anyerror!void {
        switch (rv) {
            .use => |op| switch (op) {
                .copy, .move => |p| {
                    if (self.about.numbers.held(self.body, op)) |held| {
                        if (!try interchangeable(
                            self.ts,
                            dst.t,
                            try graph.operandType(self.ts, self.body.locals, self.body.projections, op),
                        )) {
                            return error.InvalidAssignment;
                        }
                        return if (held.part != .nothing) self.store(dst, held.take(self.registers));
                    }
                    const src = try self.place(p);
                    if (!try interchangeable(self.ts, dst.t, src.t)) return error.InvalidAssignment;
                    const s = try self.shape(dst.t);
                    try s.readable();
                    try self.charge(s.size);
                    if (!self.ours(p) and self.ts.tag(dst.t) == .prim) {
                        try self.mem.numeric(src.address, s.size, src.by(s.alignment));
                    }
                    try self.mem.copy(dst.address, src.address, s.size, dst.by(src.by(s.alignment)), false);
                    if (op == .move and !std.meta.eql(src.address, dst.address)) {
                        try self.mem.uninit(src.address, s.size);
                    }
                },
                .constant => |c| {
                    if (c.value == .static or c.value == .bytes) return self.loaded.assign(self, dst, c);
                    if (self.ts.tag(dst.t) != .prim and try constants.find(self.loaded.pool, c) != null) {
                        return self.loaded.assign(self, dst, c);
                    }
                    if (records.nominal(self.ts, dst.t) and (try records.lookup(self.table, dst.t)).emptyRecord()) {
                        if (!try interchangeable(self.ts, c.ty, dst.t) or c.value != .zero_sized) {
                            return error.InvalidRecord;
                        }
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
                if (b.op == .offset and kind != .checked) {
                    return arrays.evalOffset(self, dst, b.lhs, b.rhs, kind == .unchecked);
                }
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
                    try self.mem.write(
                        try self.mem.offset(dst.address, pair.offsets[1]),
                        1,
                        1,
                        @intFromBool(result.overflow),
                    );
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
                if (c.kind == .transmute) if (try self.reinterpret(dst, c.value)) return;
                if (c.kind == .unsafe_fn or c.kind == .fn_ptr_to_ptr) {
                    const src = try self.slotOperand(c.value);
                    if (self.ts.tag(src.t) != .fn_ptr) return error.InvalidFunctionItem;
                    try self.mem.writePointer(
                        dst.address,
                        dst.by(self.mem.word),
                        try self.mem.readPointer(src.address, src.by(self.mem.word)),
                    );
                    return self.consume(c.value, src);
                }
                if (c.kind == .expose_address) {
                    const src = try self.pointerOperand(c.value);
                    const p = try self.mem.readPointer(src.address, src.by(self.mem.word));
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
                if (c.kind == .with_exposed_provenance) {
                    return self.mem.writePointer(dst.address, dst.by(self.mem.word), .{
                        .offset = @truncate((try Int.of(self.ts, v.t)).extend(v.bits)),
                    });
                }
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
                        if ((try Int.storage(self.ts, v.t)).bytes != (try Int.storage(self.ts, dst.t)).bytes) {
                            return error.InvalidTransmuteSize;
                        }
                        break :blk v.bits;
                    },
                    .ptr_to_ptr,
                    .fn_ptr_to_ptr,
                    .expose_address,
                    .with_exposed_provenance,
                    .reify_fn,
                    .unsafe_fn,
                    .closure_fn,
                    .unsize,
                    .dyn_star,
                    .member,
                    => return error.GapNonIntegerCast,
                };
                try self.write(dst, bits);
            },
            inline .ref, .raw_ref => |r, tag| {
                var src = try self.place(r.place);
                if (try self.pointee(dst.t) != src.t) return error.InvalidReference;
                if (tag == .ref and r.kind == .shared and self.mem.writable(src.address)) {
                    src.address.shared = try self.frozen(src.t);
                }
                try self.mem.writePointer(dst.address, dst.by(self.mem.word), src.address);
                // A thin field inside a wide place takes no metadata with it.
                switch (try slices.meta(self.ts, self.table, dst.t)) {
                    .none, .foreign => {},
                    .length => try self.mem.write(
                        try self.mem.offset(dst.address, self.mem.word),
                        self.mem.word,
                        dst.by(self.mem.word),
                        src.len orelse return error.InvalidSlice,
                    ),
                    .vtable => try self.mem.writePointer(
                        try self.mem.offset(dst.address, self.mem.word),
                        dst.by(self.mem.word),
                        src.vtable orelse return error.InvalidVtable,
                    ),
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
                if (rep.value == .constant and !try interchangeable(self.ts, rep.value.constant.ty, first.t)) {
                    return error.InvalidArrayElement;
                }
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
            .aggregate => |ag| switch (ag.kind) {
                .tuple => try records.evalTuple(self, dst, ag.fields),
                .adt, .closure, .coroutine => try records.evalAggregate(self, dst, ag),
                .raw_ptr => try slices.evalRaw(self, dst, ag),
                .array => |elem| try self.assignArray(dst, elem, ag.fields),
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
        // The bits of a primitive constant need no place.
        if (op == .constant and self.ts.tag(op.constant.ty) == .prim) return false;
        const src = try self.slotOperand(op);
        if (self.ts.tag(src.t) == .prim and self.ts.tag(dst.t) == .prim) return false;
        const from = try self.shape(src.t);
        const to = try self.shape(dst.t);
        if (from.size != to.size) return error.InvalidTransmuteSize;
        try to.readable();
        try self.mem.copy(dst.address, src.address, to.size, 1, false);
        try self.consume(op, src);
        return true;
    }

    /// What `Location::caller` is in this frame.
    pub fn callerLocation(self: *Frame, dest: Slot) !void {
        const source = self.source orelse return error.GapCallerLocation;
        var frame: *const Frame = self;
        while (try source.tracked(source.context, frame.body.owner)) {
            frame = frame.caller orelse return error.GapCallerLocation;
            const end = frame.body.blocks[@backingInt(frame.at)].terminator;
            // Behind a pointer the place is the callee's own definition.
            if (end != .call) return error.GapCallerLocation;
            const item = try graph.operandType(self.ts, frame.body.locals, frame.body.projections, end.call.callee);
            if (self.ts.tag(item) != .fn_def) return error.GapCallerLocation;
            if (try virtual.method(self.vtables.registry, item)) |method| {
                if (!method.location) return error.GapCallerLocation;
            }
        }
        const site: constants.Site = .{
            .crate = frame.body.owner.crate,
            .origin = frame.body.blocks[@backingInt(frame.at)].origin,
        };
        const to = try self.loaded.load(self, try source.located(source.context, site));
        try self.mem.writePointer(dest.address, dest.by(self.mem.word), to);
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
        const sig = instance.signature.get(self.ts);
        if (!sig.flags.variadic) return false;
        if (sig.abi == .empty) return error.GapVariadicAbi;
        const types = self.ts.items(sig.tys);
        if (types.len != @as(usize, callee.args) + 1) return error.CallArity;
        for (types, 0..) |t, i| {
            if (t.sort != .ty or t.term() != callee.locals[if (i == callee.args) 0 else i + 1].ty) {
                return error.InvalidSignature;
            }
        }
        return true;
    }

    fn bodyOf(self: *Frame, bodies: *const Bodies, item: ty.Ty) !*const graph.Body {
        const known = bodies.get(item);
        const source = self.source orelse return known orelse error.GapInstance;
        const found = known orelse try source.load(source.context, item, self);
        try source.enters(source.context, self.body, found);
        return found;
    }

    /// A constant panic carries a string directly, by reference (panic_display),
    /// or in the tagged string representation of fmt::Arguments::as_str.
    pub fn panicText(self: *Frame, arguments: ?ids.Def) !?[]const u8 {
        const end = self.body.blocks[@backingInt(self.at)].terminator;
        if (end != .call or end.call.args.len != 1) return null;
        const args = try range(graph.Operand, self.body.operands, end.call.args);
        const s = try self.slotOperand(args[0]);
        var address = s.address;
        var k = self.ts.get(s.t);
        if (k == .ref and self.ts.tag(k.ref.ty) == .ref) {
            address = try self.mem.readPointer(address, s.by(self.mem.word));
            k = self.ts.get(k.ref.ty);
        }
        const tagged = k == .adt and k.adt.def == arguments;
        if (!tagged and !(k == .ref and k.ref.ty == ty.Ty.prim(.str))) return null;
        const bits: u64 = @intCast(try self.mem.read(
            try self.mem.offset(address, self.mem.word),
            self.mem.word,
            s.by(self.mem.word),
        ));
        if (tagged and bits & 1 == 0) return error.GapConstantFormat;
        const len = if (tagged) bits >> 1 else bits;
        if (len == 0) return "";
        const data = try self.mem.readPointer(address, s.by(self.mem.word));
        try self.charge(len);
        return try self.mem.plainBytes(data, len, 1);
    }

    fn intrinsic(
        self: *Frame,
        op: @import("intrinsics.zig").Binding,
        to: graph.Place,
        args: []const graph.Operand,
    ) !void {
        const dest = try self.destination(to);
        const slot = try self.open(dest);
        try @import("intrinsics.zig").evaluate(self, op, slot, args);
        try self.settle(dest, slot);
    }

    fn invoke(
        self: *Frame,
        call: *const @FieldType(graph.Terminator, "call"),
        known: *Callee,
        bodies: *const Bodies,
        fuel: *u64,
        depth: u8,
    ) anyerror!graph.Block {
        switch (known.*) {
            .unknown => {},
            .intrinsic => |op| {
                try self.intrinsic(op, call.dest, try range(graph.Operand, self.body.operands, call.args));
                return call.target orelse error.UnreachableExecuted;
            },
            .body => |callee| {
                const dest = try self.destination(call.dest);
                try self.callBody(
                    callee.body,
                    callee.about,
                    try range(graph.Operand, self.body.operands, call.args),
                    dest,
                    null,
                    callee.variadic,
                    bodies,
                    fuel,
                    depth,
                );
                if (callee.direct == .untried) {
                    if (try self.direct(call, callee.body, callee.about, callee.variadic)) |found| {
                        known.* = found;
                    } else {
                        known.body.direct = .no;
                    }
                }
                return call.target orelse error.UnreachableExecuted;
            },
            .direct => |*c| {
                var child = try self.enter(c.body, c.about, fuel, depth);
                defer child.release();
                const registers = child.registers;
                for (c.args) |arg| switch (arg.from) {
                    .bits => |bits| try registers[arg.to].put(bits),
                    .held => |h| try registers[arg.to].put(h.take(self.registers)),
                };
                for (c.about.whole) |i| try child.live(i);
                try child.run(fuel, bodies, depth + 1);
                if (c.to) |to| {
                    try self.registers[to].put((numbers.Held{
                        .register = c.from.?,
                        .part = .bits,
                        .after = .moved,
                    }).take(registers));
                }
                try self.leave(child.rooms);
                return c.target;
            },
        }
        if (call.unwind != .unreachable_) return error.GapCallUnwind;
        const item = try self.functions.callee(self, call.callee);
        if (self.ts.tag(item) != .fn_def) return error.GapCallee;
        const operands = try range(graph.Operand, self.body.operands, call.args);
        if (self.intrinsics) |table| {
            if (table.get(item)) |op| {
                if (call.callee == .constant) known.* = .{ .intrinsic = op };
                try self.intrinsic(op, call.dest, operands);
                return call.target orelse error.UnreachableExecuted;
            }
        }
        const resolved = if (try virtual.method(self.vtables.registry, item)) |m|
            try self.vtables.resolve(self, m, operands)
        else
            null;
        const callee = try self.bodyOf(bodies, if (resolved) |v| v.item else item);
        if (operands.len < callee.args or callee.args >= callee.locals.len) return error.CallArity;
        const variadic = if (resolved == null) try self.variadicDefinition(item, callee) else false;
        if (!variadic and operands.len != callee.args) return error.CallArity;
        const dest = try self.destination(call.dest);
        if (!try interchangeable(self.ts, dest.t, callee.locals[0].ty)) return error.CallResultType;
        const about = try self.known.localsOf(self.ts, self.loaded.pool, callee);
        if (resolved) |v| {
            if ((try virtual.behind(self.ts, self.table, callee.locals[1].ty, v.declared)).from != v.receiver.t) {
                return error.InvalidVtableReceiver;
            }
            try self.callBody(callee, about, operands[1..], dest, v.receiver, false, bodies, fuel, depth);
        } else {
            if (call.callee == .constant) {
                known.* = .{ .body = .{ .body = callee, .about = about, .variadic = variadic } };
            }
            try self.callBody(callee, about, operands, dest, null, variadic, bodies, fuel, depth);
        }
        return call.target orelse error.UnreachableExecuted;
    }

    fn drop(
        self: *Frame,
        d: @FieldType(graph.Terminator, "drop"),
        bodies: *const Bodies,
        fuel: *u64,
        depth: u8,
    ) anyerror!graph.Block {
        const place_to_drop = try self.place(d.place);
        const glue = try dispatch.resolve(self.drops, place_to_drop.t, d);
        if (glue == .item) {
            if (d.unwind != .unreachable_) return error.GapDropUnwind;
            const callee = try self.bodyOf(bodies, glue.item);
            if (callee.args != 1 or callee.locals.len < 2 or callee.locals[0].ty != ty.Ty.unit) {
                return error.InvalidDropSignature;
            }
            try dispatch.checkReceiver(self.ts, place_to_drop.t, callee.locals[1].ty);
            try self.callBody(
                callee,
                try self.known.localsOf(self.ts, self.loaded.pool, callee),
                &.{},
                null,
                place_to_drop,
                false,
                bodies,
                fuel,
                depth,
            );
        }
        return d.target;
    }

    /// The call, if every argument and the result is a number in a register.
    fn direct(
        self: *Frame,
        call: *const @FieldType(graph.Terminator, "call"),
        body: *const graph.Body,
        about: *Locals,
        variadic: bool,
    ) !?Callee {
        const target = call.target orelse return null;
        const operands = try range(graph.Operand, self.body.operands, call.args);
        if (variadic or operands.len != body.args or call.dest.path.len != 0) return null;
        const locals = self.body.locals;
        const to: ?u32 = switch (self.about.numbers.home(call.dest.local)) {
            .memory => return null,
            .nothing => null,
            .register => |r| r,
        };
        const from: ?u32 = switch (about.numbers.home(.ret)) {
            .memory => return null,
            .nothing => null,
            .register => |r| r,
        };
        if (body.locals[0].ty != locals[@backingInt(call.dest.local)].ty) return null;
        const a = self.about.passes.allocator();
        const args = try a.alloc(Callee.Pass, operands.len);
        for (operands, args, 1..) |op, *arg, i| {
            const r = switch (about.numbers.home(@fromBackingInt(@as(u32, @intCast(i))))) {
                .memory, .nothing => return null,
                .register => |r| r,
            };
            if (try graph.operandType(self.ts, locals, self.body.projections, op) != body.locals[i].ty) return null;
            arg.* = .{
                .to = r,
                .from = if (op == .constant)
                    .{ .bits = (try self.operand(op)).bits }
                else
                    .{ .held = self.about.numbers.held(self.body, op) orelse return null },
            };
        }
        return .{ .direct = .{ .body = body, .about = about, .args = args, .from = from, .to = to, .target = target } };
    }

    fn enter(self: *Frame, callee: *const graph.Body, about: *Locals, fuel: *u64, depth: u8) !Frame {
        // The same as `recursion_limit` of rustc.
        if (depth >= 127) return error.EvalDepthLimit;
        if (self.calls == 0) try self.step(1);
        self.calls +%= 1;
        self.called_since_jump = true;
        if (callee.phase != .lowered) return error.NotLowered;
        if (callee.spread) return error.GapSpreadArguments;
        try self.next_rooms.resize(self.a, about.numbers.places);
        const rooms = self.next_rooms.items;
        @memset(rooms, .{});
        try self.next_registers.resize(self.a, about.registers.len);
        const registers = self.next_registers.items;
        @memcpy(registers, about.registers);
        return .{
            .a = self.a,
            .ts = self.ts,
            .body = callee,
            .rooms = rooms,
            .registers = registers,
            .about = about,
            .mem = self.mem,
            .table = self.table,
            .loaded = self.loaded,
            .vtables = self.vtables,
            .drops = self.drops,
            .instances = self.instances,
            .intrinsics = self.intrinsics,
            .checks = self.checks,
            .functions = self.functions,
            .fuel = fuel,
            .traffic = self.traffic,
            .known = self.known,
            .source = self.source,
            .caller = self,
        };
    }

    fn release(self: *Frame) void {
        self.elements.deinit(self.a);
        self.next_registers.deinit(self.a);
        self.next_rooms.deinit(self.a);
    }

    /// The end of a frame that this one called.
    fn leave(self: *Frame, rooms: []const Room) !void {
        var n = rooms.len;
        while (n != 0) {
            n -= 1;
            switch (rooms[n].state) {
                .none => {},
                .live => try self.mem.free(rooms[n].at),
                .resting => self.mem.release(rooms[n].at),
            }
        }
    }

    fn callBody(
        self: *Frame,
        callee: *const graph.Body,
        about: *Locals,
        operands: []const graph.Operand,
        dest: ?Dest,
        receiver: ?Slot,
        variadic: bool,
        bodies: *const Bodies,
        fuel: *u64,
        depth: u8,
    ) anyerror!void {
        var child = try self.enter(callee, about, fuel, depth);
        defer child.release();
        const registers = child.registers;
        for (about.whole) |i| try child.live(i);
        // Copy provenance with the argument bytes. Allocation identities stay
        // valid across the call, and expire when the owning frame returns.
        const fixed = operands[0..if (variadic) callee.args else operands.len];
        for (fixed, (if (receiver == null) @as(usize, 1) else 2)..) |op, i| {
            const l: graph.Local = @fromBackingInt(@as(u32, @intCast(i)));
            const t = callee.locals[i].ty;
            if (op == .constant and !try interchangeable(self.ts, op.constant.ty, t)) return error.CallArgumentType;
            switch (about.numbers.home(l)) {
                .nothing => if (try graph.operandType(self.ts, self.body.locals, self.body.projections, op) != t)
                    return error.InvalidAssignment,
                .register => |r| if (self.operand(op)) |v| {
                    if (!try interchangeable(self.ts, t, v.t)) return error.InvalidAssignment;
                    try registers[r].put(v.bits);
                } else |err| try registers[r].put(err),
                .memory => try self.assign(try child.place(.of(l)), .{ .use = op }),
            }
        }
        if (receiver) |src| try self.mem.writePointer(try child.room(@fromBackingInt(1)), self.mem.word, src.address);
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
        if (dest) |d| switch (about.numbers.home(.ret)) {
            .nothing => {},
            .register => |r| {
                const found = (numbers.Held{ .register = r, .part = .bits, .after = .moved }).take(registers);
                switch (d.to) {
                    .nothing => return error.CallResultType,
                    .register => |to| try self.registers[to].put(found),
                    .slot => |s| try self.store(s, found),
                }
            },
            .memory => switch (d.to) {
                .nothing => {},
                .register => |to| try self.registers[to].put(if (child.operand(.{ .move = .of(.ret) })) |v|
                    v.bits
                else |err|
                    err),
                .slot => |s| if (s.t != ty.Ty.unit) try child.assign(s, .{ .use = .{ .move = .of(.ret) } }),
            },
        };
        try self.leave(child.rooms);
    }

    fn run(self: *Frame, fuel: *u64, bodies: *const Bodies, depth: u8) !void {
        var current: graph.Block = .entry;
        while (true) {
            if (@backingInt(current) >= self.body.blocks.len) return error.InvalidBlock;
            const own = &(self.about.numbers.traces[@backingInt(current)] orelse return error.InvalidGraphRange);
            const block = &self.body.blocks[@backingInt(own.tail)];
            self.at = own.tail;
            for (self.about.numbers.steps[own.steps.start..][0..own.steps.len]) |*known| switch (known.*) {
                .quick => |*q| try q.run(self.registers),
                .compute => |*c| try numbers.run(self, c),
                .live => |r| self.registers[r].start(),
                .dead => |r| self.registers[r].state = .dead,
                .check => |*x| if (try x.of.take(self.registers) != @intFromBool(x.expected))
                    return error.AssertionFailed,
                .nothing => {},
                .put => |*put| {
                    const s = &self.body.statements[put.statement].assign;
                    const dest: Dest = .{
                        .t = self.body.locals[@backingInt(s.place.local)].ty,
                        .to = if (put.to == .register) .{ .register = put.to.register } else .nothing,
                    };
                    const slot = try self.open(dest);
                    try self.assign(slot, s.value);
                    try self.settle(dest, slot);
                    try self.mem.sweep();
                },
                .other => |i| {
                    try self.execute(&self.body.statements[i]);
                    try self.mem.sweep();
                },
            };
            const next: graph.Block = switch (own.end) {
                .goto => |target| target,
                .pick => |*s| blk: {
                    const bits = try s.of.take(self.registers);
                    for (s.targets) |x| if (x.value == bits) break :blk x.block;
                    break :blk s.otherwise orelse return error.UnreachableExecuted;
                },
                .check => |*x| if (try x.of.take(self.registers) == @intFromBool(x.expected))
                    x.target
                else
                    return error.AssertionFailed,
                .other => switch (block.terminator) {
                    .goto => unreachable,
                    .return_ => return if (self.body.locals[0].ty == ty.Ty.never) error.UnreachableExecuted,
                    .switch_int => |s| blk: {
                        const v = try self.operand(s.value);
                        const int = try Int.of(self.ts, s.ty);
                        const names: ?*const enums.Enum = if (s.names == .variants)
                            try enums.get(
                                self.table,
                                (try self.place(try enums.subject(self.body, block.*, s.value))).t,
                            )
                        else
                            null;
                        for (try range(graph.Target, self.body.targets, s.targets)) |target| {
                            const value = if (names) |e| try e.value(target.value) else target.value;
                            if (v.bits == int.word(value)) break :blk target.block;
                        }
                        break :blk s.otherwise orelse return error.UnreachableExecuted;
                    },
                    .assert => |check| blk: {
                        if ((try self.operand(check.cond)).bits != @intFromBool(check.expected)) {
                            return error.AssertionFailed;
                        }
                        break :blk check.target;
                    },
                    .unreachable_ => return error.UnreachableExecuted,
                    .call => |*call| try self.invoke(
                        call,
                        &self.about.calls[@backingInt(own.tail)],
                        bodies,
                        fuel,
                        depth,
                    ),
                    .tail_call => return error.GapTailCall,
                    .drop => |d| try self.drop(d, bodies, fuel, depth),
                    .unwind_terminate => return error.ConstantAborted,
                    .unwind_resume => return error.GapUnwind,
                    .yield, .canceled, .false_edge, .false_unwind => return error.NotLowered,
                },
            };
            try self.mem.sweep();
            if (@backingInt(next) <= @backingInt(own.tail)) {
                // Every cycle pays through either a call or the jump itself.
                if (!self.called_since_jump) try self.step(1);
                self.called_since_jump = false;
            }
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

pub fn evalProgram(
    a: A,
    ts: ty.Types,
    body: *const graph.Body,
    args: []const u128,
    bodies: *const Bodies,
    fuel: u64,
) !u128 {
    return program(a, ts, body, args, bodies, fuel, .{});
}

/// When the code runs, which decides what it may do with memory that the program can change: a constant does not even
/// read it, and the initial value of a static reads it as it is before the program starts.
pub const Stage = enum { running, static, constant };
pub const Options = struct {
    source: ?Source = null,
    instances: ?*const @import("abi.zig").Instances = null,
    varargs: ?[]const Value = null,
    intrinsics: ?*const @import("intrinsics.zig").Table = null,
    checks: ?@import("calls.zig").Checks = null,
    vtables: ?*const virtual.Registry = null,
    table: ?*const records.Table = null,
    pool: ?*const constants.Pool = null,
    stage: Stage = .running,
    drops: ?*const dispatch.Table = null,
    known: ?*Known = null,
};

/// Call a function whose arguments and result are scalars.
pub fn program(
    a: A,
    ts: ty.Types,
    body: *const graph.Body,
    args: []const u128,
    bodies: *const Bodies,
    fuel: u64,
    opts: Options,
) !u128 {
    return (try start(a, ts, body, args, bodies, fuel, opts, null)).bits;
}

/// Evaluate the body of a constant or static, and keep its memory in `pool`.
pub fn image(
    a: A,
    ts: ty.Types,
    body: *const graph.Body,
    bodies: *const Bodies,
    fuel: u64,
    opts: Options,
    pool: *constants.Pool,
) !constants.ImageId {
    return (try start(a, ts, body, &.{}, bodies, fuel, opts, pool)).image;
}

/// The value that a type spells out: numbers at the leaves, and an enum starts with its variant.
/// A reference has one part, what it points to.
pub fn tree(
    a: A,
    ts: ty.Types,
    pool: *const constants.Pool,
    table: *const records.Table,
    value: constants.Value,
) !ty.Term {
    var mem: memory.Memory = .{ .word = ts.word() };
    defer mem.deinit(a);
    var vtables: virtual.Loaded = .{ .registry = null };
    var functions: dispatch.Functions = .{};
    var loaded: constants.Loaded = .{ .pool = pool, .stage = .constant };
    defer loaded.deinit(a);
    var fuel: u64 = limit;
    var known: Known = .{ .a = a };
    defer known.deinit();
    var frame: Frame = .{
        .a = a,
        .ts = ts,
        .body = undefined,
        .rooms = &.{},
        .registers = &.{},
        .about = undefined,
        .fuel = &fuel,
        .known = &known,
        .mem = &mem,
        .table = table,
        .loaded = &loaded,
        .vtables = &vtables,
        .drops = null,
        .checks = null,
        .functions = &functions,
    };
    var stack: [ty.nesting_limit]Slot = undefined;
    return leaf(&frame, &stack, 0, .{ .address = try loaded.load(&frame, value.image), .t = value.t });
}

fn leaf(frame: *Frame, stack: *[ty.nesting_limit]Slot, depth: usize, s: Slot) anyerror!ty.Term {
    try frame.step(1);
    if (depth >= ty.nesting_limit) return error.EvalLimit;
    for (stack[0..depth]) |outer| {
        if (outer.t == s.t and
            outer.address.id == s.address.id and
            outer.address.offset == s.address.offset and
            outer.len == s.len)
        {
            return error.ConstantCycle;
        }
    }
    stack[depth] = s;
    const ts = frame.ts;
    var out: ArrayList(ty.Arg) = .empty;
    defer out.deinit(frame.a);
    const base = ts.bare(s.t);
    switch (ts.get(base)) {
        .prim, .arbitrary_int => if (base == ty.Ty.prim(.str)) {
            const len = std.math.cast(usize, s.len orelse return error.InvalidSlice) orelse
                return error.GapStructuralConstant;
            for (0..len) |i| {
                try out.append(
                    frame.a,
                    .of(
                        .const_,
                        try leaf(frame, stack, depth + 1, .{
                            .t = .prim(.u8),
                            .address = try frame.mem.offset(s.address, @intCast(i)),
                        }),
                    ),
                );
            }
        } else return integerTerm(ts, s.t, try frame.read(s)),
        // As in rustc, an address that was made from a number is a value, and one of an object is not.
        .ptr => {
            switch (try slices.meta(ts, frame.table, s.t)) {
                .none, .foreign => {},
                .length, .vtable => return error.GapStructuralReference,
            }
            return integerTerm(
                ts,
                s.t,
                frame.mem.read(s.address, frame.mem.word, s.by(frame.mem.word)) catch |err|
                    return if (err == error.PointerAsInteger) error.GapStructuralReference else err,
            );
        },
        .array, .slice => {
            const arr = try frame.sequence(s);
            for (0..std.math.cast(usize, arr.len) orelse return error.GapStructuralConstant) |i|
                try out.append(frame.a, .of(.const_, try leaf(frame, stack, depth + 1, try arr.at(frame.mem, s, i))));
        },
        .tuple, .adt => if (s.t != ty.Ty.unit) {
            const rec = try records.lookup(frame.table, s.t);
            if (rec.overlay) return error.GapStructuralUnion;
            var fields = rec.fields;
            var offsets = rec.info.offsets;
            if (rec.enumeration) |e| {
                const variant = try e.variantOf(try @import("enums.zig").evalDiscriminant(frame, s));
                try out.append(frame.a, .of(.const_, try integerTerm(ts, ty.Ty.prim(.u32), variant)));
                fields = e.variants[variant];
                offsets = if (fields.len == 0) &.{} else e.info.variants[variant].offsets;
            }
            var whole = s;
            if (rec.pack) |most| whole.most = s.by(most);
            for (fields, offsets) |t, off| {
                try out.append(
                    frame.a,
                    .of(.const_, try leaf(frame, stack, depth + 1, try whole.part(frame.mem, t, off))),
                );
            }
        },
        // Equal contents are equal values, wherever they are.
        .ref => |r| {
            if (r.mutability == .mut or ts.tag(r.ty) == .dynamic) return error.GapStructuralReference;
            const len: ?u64 = if (ts.tag(r.ty) == .slice or r.ty == ty.Ty.prim(.str))
                @intCast(try frame.mem.read(
                    try frame.mem.offset(s.address, frame.mem.word),
                    frame.mem.word,
                    s.by(frame.mem.word),
                ))
            else
                null;
            try out.append(
                frame.a,
                .of(
                    .const_,
                    try leaf(frame, stack, depth + 1, .{
                        .t = r.ty,
                        .address = try frame.mem.readPointer(s.address, s.by(frame.mem.word)),
                        .len = len,
                    }),
                ),
            );
        },
        else => return error.GapStructuralConstant,
    }
    return ts.make(.{ .ct_tree = .{ .ty = s.t, .fields = try ts.list(out.items) } });
}

const Result = union(enum) { bits: u128, image: constants.ImageId };

fn start(
    a: A,
    ts: ty.Types,
    body: *const graph.Body,
    args: []const u128,
    bodies: *const Bodies,
    fuel: u64,
    opts: Options,
    into: ?*constants.Pool,
) !Result {
    var vtables: virtual.Loaded = .{ .registry = opts.vtables };
    defer vtables.deinit(a);
    var functions: dispatch.Functions = .{};
    defer functions.deinit(a);
    var loaded: constants.Loaded = .{ .pool = opts.pool, .stage = opts.stage };
    defer loaded.deinit(a);
    var remaining = fuel;
    var own: Known = .{ .a = a };
    defer own.deinit();
    const known = opts.known orelse &own;
    var mem: memory.Memory = .{ .word = ts.word() };
    defer mem.deinit(a);
    _ = try mem.number(a);
    if (body.phase != .lowered) return error.NotLowered;
    if (body.spread) return error.GapSpreadArguments;
    if (args.len != body.args or args.len >= body.locals.len) return error.InvalidArguments;
    const about = try Locals.create(a, ts, opts.pool, body, .outermost);
    defer about.destroy(a);
    const rooms = try a.alloc(Room, about.numbers.places);
    defer a.free(rooms);
    @memset(rooms, .{});
    const registers = try a.dupe(numbers.Register, about.registers);
    defer a.free(registers);
    var frame: Frame = .{
        .a = a,
        .ts = ts,
        .body = body,
        .rooms = rooms,
        .registers = registers,
        .about = about,
        .fuel = &remaining,
        .known = known,
        .mem = &mem,
        .table = opts.table,
        .loaded = &loaded,
        .vtables = &vtables,
        .drops = opts.drops,
        .instances = opts.instances,
        .varargs = opts.varargs,
        .intrinsics = opts.intrinsics,
        .checks = opts.checks,
        .functions = &functions,
        .source = opts.source,
    };
    defer frame.release();

    var traffic = fuel;
    if (into != null) {
        remaining = imageFuel(fuel, (try frame.shape(body.locals[0].ty)).size);
        frame.traffic = &traffic;
    }
    for (about.whole) |i| try frame.live(i);
    for (args, 1..) |value, i| {
        const t = body.locals[i].ty;
        if ((try frame.shape(t)).size == 0) {
            if (value != 0) return error.InvalidZeroSizedArgument;
            continue;
        }
        try frame.write(.{ .address = try frame.room(@fromBackingInt(@as(u32, @intCast(i)))), .t = t }, value);
    }
    try frame.run(&remaining, bodies, 0);
    const ret = try frame.place(.of(.ret));
    if (into) |pool| return .{ .image = try loaded.capture(&frame, pool, ret.address.id) };
    return .{ .bits = if ((try frame.shape(ret.t)).size == 0) 0 else try frame.read(ret) };
}
