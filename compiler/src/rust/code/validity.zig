//! Whether the finished memory of a constant or static holds a value of its type. The evaluator checks what it reads,
//! so without this nobody looks at what a transmute or a union only wrote. The rules are those of rustc's E0080
//! "constructing invalid value".
const std = @import("std");
const reads = @import("../types/reads.zig");
const Map = @import("../map.zig").Map;
const ty = @import("../types/ty.zig");
const layouts = @import("../layout/mod.zig");
const constants = @import("constants.zig");
const virtual = @import("virtual.zig");
const A = std.mem.Allocator;
const Image = constants.Image;
const ImageId = constants.ImageId;
const mem = std.mem;

pub const Problem = enum {
    uninitialized,
    pointer_in_number,
    partial_pointer,
    out_of_range,
    no_such_variant,
    uninhabited_variant,
    uninhabited,
    null_pointer,
    unaligned,
    dangling,
    too_large,
    not_a_vtable,
    not_a_function,
    mutable_to_read_only,
    cell_in_read_only,

    pub fn text(p: Problem) []const u8 {
        return switch (p) {
            .uninitialized => "uninitialized memory",
            .pointer_in_number => "a pointer where a number is expected",
            .partial_pointer => "part of a pointer",
            .out_of_range => "a number that the type does not allow",
            .no_such_variant => "a tag that no variant has",
            .uninhabited_variant => "the tag of a variant that has no value",
            .uninhabited => "a value of a type that has none",
            .null_pointer => "a null reference",
            .unaligned => "a reference that is not aligned",
            .dangling => "a reference to memory that is not there",
            .too_large => "a slice larger than any object",
            .not_a_vtable => "no vtable beside a pointer to a trait object",
            .not_a_function => "a function pointer that points to no function",
            .mutable_to_read_only => "a mutable reference to read-only memory",
            .cell_in_read_only => "an `UnsafeCell` in read-only memory",
        };
    }
};
/// `t` is the innermost type that does not hold.
pub const Fault = struct { t: ty.Ty, problem: Problem };

/// What the memory belongs to. Behind a `static mut` all that its own evaluation made can be written to.
pub const Owner = enum { constant, static, static_mut };

const Field = struct { offset: u64, t: ty.Ty };
const Pointee = struct { to: ty.Ty, kind: enum { shared, mutable, box } };
/// What has to be checked in a value of one type.
const Plan = struct {
    layout: *const layouts.Layout,
    what: What,
    /// Bytes that all have a value, and are of no pointer, are always valid.
    free: bool = false,
    /// It has an `UnsafeCell` of its own, not behind a pointer.
    cells: bool = false,

    const What = union(enum) {
        /// Its layout has the range.
        number,
        raw: struct { to: ty.Ty, non_null: bool },
        function,
        safe: Pointee,
        /// The box's pointer is the first field, and the rest is its allocator.
        box: struct { pointee: Pointee, at: u64, rest: []const Field },
        fields: struct { list: []const Field, cell: bool = false, may_dangle: bool = false },
        array: struct { elem: ty.Ty, len: u64 },
        slice: ty.Ty,
        text,
        object,
        /// The declared numbers are empty when each is its index.
        variants: struct { numbers: []const i128, fields: []const []const Field },
        /// Nothing in it has to hold: a union, or a type from outside.
        open,
    };
};

/// Beside a pointer to something unsized.
const Meta = union(enum) { none, len: u64, table: virtual.View };
const Place = struct { image: ImageId, offset: u64, t: ty.Ty, len: u64, table: u32, read_only: bool, statics: bool };

/// What the checks of one queue share.
pub const Known = struct {
    plans: Map(ty.Ty, *const Plan) = .empty,
    /// What was found valid behind a reference.
    seen: Map(Place, void) = .empty,
    origins: struct { plans: reads.Origins(ty.Ty) = .{}, seen: reads.Origins(Place) = .{} } = .{},
};

pub fn check(
    a: A,
    known: *Known,
    cache: anytype,
    pool: *const constants.Pool,
    root: ImageId,
    t: ty.Ty,
    owner: Owner,
) anyerror!?Fault {
    var walk: Walk(@TypeOf(cache)) = .{
        .a = a,
        .known = known,
        .cache = cache,
        .pool = pool,
        .first = root,
        .owner = owner,
    };
    defer walk.waiting.deinit(a);
    walk.run(root, t) catch |err| {
        // Some of what is listed was not looked at.
        known.seen.clearRetainingCapacity();
        return if (err == error.InvalidValue) walk.fault.? else err;
    };
    return null;
}

const Waiting = struct { image: ImageId, offset: u64, t: ty.Ty, meta: Meta, read_only: bool };

fn Walk(comptime Cache: type) type {
    return struct {
        a: A,
        known: *Known,
        cache: Cache,
        pool: *const constants.Pool,
        /// The evaluation that made this image made all later ones that hold data, and none before.
        first: ImageId,
        owner: Owner,
        /// References in the value, so that a list a thousand long needs no thousand frames.
        waiting: std.ArrayList(Waiting) = .empty,
        may_dangle: bool = false,
        fault: ?Fault = null,

        const Self = @This();

        fn run(w: *Self, root: ImageId, t: ty.Ty) anyerror!void {
            try w.value(root, 0, t, .none, false);
            while (w.waiting.pop()) |x| try w.value(x.image, x.offset, x.t, x.meta, x.read_only);
        }

        fn wrong(w: *Self, t: ty.Ty, problem: Problem) error{InvalidValue} {
            w.fault = .{ .t = t, .problem = problem };
            return error.InvalidValue;
        }

        fn plan(w: *Self, t: ty.Ty) anyerror!*const Plan {
            const r = reads.from(w.cache.items);
            if (w.known.plans.get(t)) |p| {
                w.known.origins.plans.met(r, t);
                return p;
            }
            if (r) |x| x.open();
            defer w.known.origins.plans.close(r, t);
            const own = try w.cache.arena.create(Plan);
            own.* = try w.make(t);
            try w.known.plans.put(w.cache.arena, t, own);
            return own;
        }

        fn list(w: *Self, types: anytype, offsets: []const u64) ![]const Field {
            if (types.len != offsets.len) return error.InvalidRecord;
            const out = try w.cache.arena.alloc(Field, types.len);
            for (types, offsets, out) |t, offset, *to| {
                to.* = .{ .offset = offset, .t = if (@TypeOf(t) == ty.Arg) t.term() else t };
            }
            return out;
        }

        fn declared(w: *Self, ids: anytype, args: ty.List, offsets: []const u64) ![]const Field {
            const types = try w.a.alloc(ty.Ty, ids.len);
            defer w.a.free(types);
            for (ids, types) |id, *to| to.* = try w.cache.fieldType(id, args);
            return w.list(types, offsets);
        }

        fn record(w: *Self, l: *const layouts.Layout, fields: []const Field) anyerror!Plan {
            var out: Plan = .{ .layout = l, .what = .{ .fields = .{ .list = fields } }, .free = !l.uninhabited };
            for (fields) |f| {
                const inner = try w.plan(f.t);
                out.free = out.free and inner.free;
                out.cells = out.cells or inner.cells;
            }
            return out;
        }

        fn make(w: *Self, t: ty.Ty) anyerror!Plan {
            const ts: ty.Types = w.cache.types;
            const l = try w.cache.get(t);
            switch (ts.get(t)) {
                .prim => |p| return switch (p) {
                    .never => .{ .layout = l, .what = .{ .fields = .{ .list = &.{} } } },
                    .str => .{ .layout = l, .what = .text, .free = true },
                    else => .{ .layout = l, .what = .number, .free = l.niche.width == 0 },
                },
                .arbitrary_int => return .{ .layout = l, .what = .number, .free = l.niche.width == 0 },
                .pattern => |p| {
                    if (ts.tag(p.ty) == .ptr) {
                        return .{ .layout = l, .what = .{ .raw = .{ .to = ts.get(p.ty).ptr.ty, .non_null = true } } };
                    }
                    return .{ .layout = l, .what = .number };
                },
                .ptr => |x| return .{
                    .layout = l,
                    .what = .{ .raw = .{ .to = x.ty, .non_null = false } },
                    .free = l.class == .scalar,
                },
                .ref => |r| return .{
                    .layout = l,
                    .what = .{ .safe = .{ .to = r.ty, .kind = if (r.mutability == .mut) .mutable else .shared } },
                },
                .fn_ptr => return .{ .layout = l, .what = .function },
                .fn_def => return .{ .layout = l, .what = .open, .free = true },
                .foreign, .coroutine => return .{ .layout = l, .what = .open },
                .dynamic => return .{ .layout = l, .what = .object },
                .array => |x| {
                    const elem = try w.plan(x.elem);
                    return .{
                        .layout = l,
                        .what = .{ .array = .{
                            .elem = x.elem,
                            .len = try @import("../layout/query.zig").length(ts, x.len),
                        } },
                        .free = elem.free,
                        .cells = elem.cells,
                    };
                },
                .slice => |x| {
                    const elem = try w.plan(x.elem);
                    return .{ .layout = l, .what = .{ .slice = x.elem }, .free = elem.free, .cells = elem.cells };
                },
                .tuple => |x| return w.record(l, try w.list(ts.items(x.elems), l.offsets)),
                .closure, .coroutine_closure => return w.record(l, try w.list(try w.cache.captures(t), l.offsets)),
                .adt => |x| {
                    const def = try w.cache.items.adt(x.def);
                    if (def.kind == .enum_) return w.choice(l, def, x.args);
                    const fields = def.variants[0].fields;
                    if (def.kind == .union_) {
                        var out: Plan = .{ .layout = l, .what = .open };
                        for (fields) |f| out.cells = out.cells or (try w.plan(try w.cache.fieldType(f, x.args))).cells;
                        return out;
                    }
                    if (def.repr.simd) {
                        const lanes = try w.cache.fieldType(fields[0], x.args);
                        return .{ .layout = l, .what = (try w.plan(lanes)).what, .free = (try w.plan(lanes)).free };
                    }
                    const own = try w.declared(fields, x.args, l.offsets);
                    if (def.flags.owned_box) {
                        const to = ts.items(x.args)[0].term();
                        return .{
                            .layout = l,
                            .what = .{ .box = .{
                                .pointee = .{ .to = to, .kind = .box },
                                .at = own[0].offset,
                                .rest = own[1..],
                            } },
                        };
                    }
                    var out = try w.record(l, own);
                    out.what.fields.cell = def.flags.unsafe_cell;
                    out.what.fields.may_dangle = def.flags.maybe_dangling;
                    if (def.flags.unsafe_cell) out.cells = true;
                    return out;
                },
                else => return error.GapConstantValidity,
            }
        }

        fn choice(w: *Self, l: *const layouts.Layout, def: anytype, args: ty.List) anyerror!Plan {
            const variants = try w.cache.arena.alloc([]const Field, def.variants.len);
            var out: Plan = .{ .layout = l, .what = .open };
            var explicit = false;
            for (def.variants, variants, 0..) |v, *to, i| {
                if (v.discriminant == .explicit) explicit = true;
                to.* = if (v.fields.len == 0 or l.variants.len == 0)
                    &.{}
                else
                    try w.declared(v.fields, args, l.variants[i].offsets);
                for (to.*) |f| out.cells = out.cells or (try w.plan(f.t)).cells;
            }
            out.what = .{ .variants = .{
                .numbers = if (explicit) try w.cache.discriminants(w.cache.arena, def) else &.{},
                .fields = variants,
            } };
            return out;
        }

        const Extent = struct { size: u64, alignment: u32 };
        const largest = std.math.maxInt(i64);

        /// Null when it is larger than any object.
        fn extent(w: *Self, t: ty.Ty, meta: Meta) anyerror!?Extent {
            const p = try w.plan(t);
            if (p.layout.metadata == .none or p.layout.metadata == .foreign) {
                return .{ .size = p.layout.size, .alignment = p.layout.alignment };
            }
            switch (p.what) {
                .text => return if (meta.len > largest) null else .{ .size = meta.len, .alignment = 1 },
                .slice => |elem| {
                    const each = (try w.plan(elem)).layout;
                    const size = std.math.mul(u64, each.size, meta.len) catch return null;
                    return if (size > largest) null else .{ .size = size, .alignment = each.alignment };
                },
                .object => return .{ .size = meta.table.table.info.size, .alignment = meta.table.table.info.alignment },
                .fields => |f| {
                    const last = f.list[f.list.len - 1];
                    const tail = (try w.extent(last.t, meta)) orelse return null;
                    const alignment = @max(p.layout.alignment, tail.alignment);
                    const at = mem.alignForward(u64, last.offset, tail.alignment);
                    if (tail.size > largest - at) return null;
                    const size = mem.alignForward(u64, at + tail.size, alignment);
                    return if (size > largest) null else .{ .size = size, .alignment = alignment };
                },
                else => return error.GapConstantValidity,
            }
        }

        fn number(w: *Self, im: Image, at: u64, width: u8, t: ty.Ty) !u128 {
            if (at + width > im.bytes.len) return error.InvalidConstantImage;
            if (im.missing(at, width)) return w.wrong(t, .uninitialized);
            if (im.pointed(at, width)) return w.wrong(t, .pointer_in_number);
            var buffer: [16]u8 = @splat(0);
            @memcpy(buffer[0..width], im.bytes[@intCast(at)..][0..width]);
            return mem.readInt(u128, &buffer, .little);
        }

        /// The address in a pointer's first word, and what it is inside of.
        const Address = struct { target: ?ImageId, offset: u64 };

        fn address(w: *Self, im: Image, at: u64, t: ty.Ty) !Address {
            if (at + im.unit > im.bytes.len) return error.InvalidConstantImage;
            if (im.missing(at, im.unit)) return w.wrong(t, .uninitialized);
            const target = im.link(at);
            if (target == null and im.pointed(at, im.unit)) return w.wrong(t, .partial_pointer);
            return .{ .target = target, .offset = try im.word(@intCast(at)) };
        }

        fn metadata(w: *Self, im: Image, at: u64, kind: layouts.Metadata, t: ty.Ty) !Meta {
            switch (kind) {
                .none, .foreign => return .none,
                .length => return .{ .len = @intCast(try w.number(im, at + im.unit, im.unit, t)) },
                .vtable => {
                    const to = try w.address(im, at + im.unit, t);
                    const target = to.target orelse return w.wrong(t, .not_a_vtable);
                    const view = w.pool.view(w.pool.image(target)) orelse return w.wrong(t, .not_a_vtable);
                    if (to.offset != 0) return w.wrong(t, .not_a_vtable);
                    return .{ .table = view };
                },
            }
        }

        /// Whether the program may write to what an image stands for.
        fn writable(w: *Self, id: ImageId, im: Image) bool {
            if (im.static or im.is == .external) return im.writable;
            if (im.is == .function or im.is == .vtable or im.literal) return false;
            return w.owner == .static_mut and @backingInt(id) >= @backingInt(w.first);
        }

        /// How far it goes. Null for a symbol that another part of the program places: only its type says.
        fn reach(w: *const Self, im: Image) ?u64 {
            if (w.pool.abroad(im)) |foreign| return foreign.extent;
            if (im.static and im.bytes.len == 0) return null;
            return im.bytes.len;
        }

        fn reference(w: *Self, im: Image, at: u64, p: Pointee, t: ty.Ty) anyerror!void {
            const to = try w.address(im, at, t);
            const kind = try w.cache.metadata(p.to);
            if (to.target == null and to.offset == 0) return w.wrong(t, .null_pointer);
            const meta = try w.metadata(im, at, kind, t);
            const inner = try w.plan(p.to);
            const size = (try w.extent(p.to, meta)) orelse return w.wrong(t, .too_large);
            if (inner.layout.uninhabited) return w.wrong(t, .uninhabited);
            const id = to.target orelse {
                if (to.offset % size.alignment != 0) return w.wrong(t, .unaligned);
                if (size.size != 0 and !w.may_dangle) return w.wrong(t, .dangling);
                return;
            };
            const target = w.pool.image(id);
            const code = target.is == .function or target.is == .vtable;
            const known = !target.static or target.bytes.len != 0;
            if (!code and known and (to.offset % size.alignment != 0 or target.alignment < size.alignment)) {
                return w.wrong(t, .unaligned);
            }
            if (w.may_dangle) return;
            const can_write = w.writable(id, target);
            // `&mut []` points at memory without a byte.
            if (p.kind != .shared and !can_write and (size.size != 0 or target.bytes.len != 0)) {
                return w.wrong(t, .mutable_to_read_only);
            }
            if (size.size == 0) return;
            if (w.reach(target)) |end| if (to.offset > end or size.size > end - to.offset) return w.wrong(t, .dangling);
            if (target.is == .external) return;
            if (target.static) {
                // A static has its own check, but only for its own type, and only a constant looks behind the
                // reference.
                if (w.owner != .constant or can_write) return;
                if (target.state == .missing) return target.state.missing;
            }
            const read_only = !can_write;
            if (inner.free and !(read_only and inner.cells) and target.whole(to.offset, size.size)) return;
            const place: Place = .{
                .image = id,
                .offset = to.offset,
                .t = p.to,
                .len = if (meta == .len) meta.len else 0,
                .table = if (meta == .table) meta.table.offset() else 0,
                .read_only = read_only,
                .statics = w.owner == .constant,
            };
            const r = reads.from(w.cache.items);
            if ((try w.known.seen.getOrPut(w.cache.arena, place)).found_existing) {
                return w.known.origins.seen.met(r, place);
            }
            w.known.origins.seen.made(r, place);
            try w.waiting.append(w.a, .{
                .image = id,
                .offset = to.offset,
                .t = p.to,
                .meta = meta,
                .read_only = read_only,
            });
        }

        fn elements(w: *Self, id: ImageId, at: u64, elem: ty.Ty, len: u64, read_only: bool) anyerror!void {
            const l = (try w.plan(elem)).layout;
            // Elements without bytes are all the same one.
            for (0..@intCast(if (l.size == 0) @min(len, 1) else len)) |i| {
                try w.value(id, at + i * l.size, elem, .none, read_only);
            }
        }

        fn fieldsOf(w: *Self, id: ImageId, at: u64, fields: []const Field, meta: Meta, read_only: bool) anyerror!void {
            for (fields, 0..) |f, i| {
                const last = i + 1 == fields.len;
                // Only the vtable knows where an object starts.
                const offset = if (last and meta == .table)
                    mem.alignForward(u64, f.offset, meta.table.table.info.alignment)
                else
                    f.offset;
                try w.value(id, at + offset, f.t, if (last) meta else .none, read_only);
            }
        }

        fn value(w: *Self, id: ImageId, at: u64, t: ty.Ty, meta: Meta, read_only: bool) anyerror!void {
            const p = try w.plan(t);
            const l = p.layout;
            const im = w.pool.image(id);
            if (l.uninhabited) return w.wrong(t, .uninhabited);
            if (p.free and !(read_only and p.cells)) {
                if (try w.extent(t, meta)) |size| if (im.whole(at, size.size)) return;
            }
            switch (p.what) {
                .number => {
                    if (l.size == 0) return;
                    const n = l.niche;
                    const v = try w.number(im, at, @intCast(l.size), t);
                    if (n.width != 0 and
                        !(if (n.start <= n.end) n.start <= v and v <= n.end else v >= n.start or v <= n.end))
                    {
                        return w.wrong(t, .out_of_range);
                    }
                },
                .raw => |r| {
                    const to = try w.address(im, at, t);
                    if (r.non_null and to.offset == 0 and to.target == null) return w.wrong(t, .out_of_range);
                    _ = try w.metadata(im, at, try w.cache.metadata(r.to), t);
                },
                .function => {
                    const to = try w.address(im, at, t);
                    const target = to.target orelse return w.wrong(t, .not_a_function);
                    if (w.pool.image(target).function() == null or to.offset != 0) return w.wrong(t, .not_a_function);
                },
                .safe => |r| try w.reference(im, at, r, t),
                .box => |b| {
                    try w.reference(im, at + b.at, b.pointee, t);
                    try w.fieldsOf(id, at, b.rest, .none, read_only);
                },
                .fields => |f| {
                    if (f.cell and
                        read_only and
                        (try w.extent(t, meta) orelse return w.wrong(t, .too_large)).size != 0)
                    {
                        return w.wrong(t, .cell_in_read_only);
                    }
                    const before = w.may_dangle;
                    defer w.may_dangle = before;
                    w.may_dangle = before or f.may_dangle;
                    try w.fieldsOf(id, at, f.list, meta, read_only);
                },
                .array => |x| try w.elements(id, at, x.elem, x.len, read_only),
                .slice => |elem| try w.elements(id, at, elem, meta.len, read_only),
                .text => return w.wrong(t, if (im.missing(at, meta.len)) .uninitialized else .pointer_in_number),
                .object => try w.value(id, at, meta.table.table.key.source, .none, read_only),
                .variants => |v| {
                    const index = try w.variant(im, at, l, v.numbers, v.fields.len, t);
                    if (index < l.variants.len and l.variants[index].uninhabited) {
                        return w.wrong(t, .uninhabited_variant);
                    }
                    try w.fieldsOf(id, at, v.fields[index], .none, read_only);
                },
                .open => if (p.cells and read_only and l.size != 0) return w.wrong(t, .cell_in_read_only),
            }
        }

        fn variant(
            w: *Self,
            im: Image,
            at: u64,
            l: *const layouts.Layout,
            numbers: []const i128,
            count: usize,
            t: ty.Ty,
        ) !usize {
            switch (l.tag) {
                .none => return if (count == 0) w.wrong(t, .uninhabited) else 0,
                .single => |only| return only,
                .direct => |width| {
                    const v = try w.number(im, at, width, t);
                    if (numbers.len == 0) return if (v < count) @intCast(v) else w.wrong(t, .no_such_variant);
                    return for (numbers, 0..) |n, i| {
                        if (@as(u128, @bitCast(n)) & layouts.mask(width) == v) break i;
                    } else w.wrong(t, .no_such_variant);
                },
                .niche => |n| {
                    // Only the payload can hold an address.
                    if (n.width == im.unit and im.link(at + n.offset) != null) return n.payload;
                    const delta = (try w.number(im, at + n.offset, n.width, t) -% n.value) & layouts.mask(n.width);
                    return if (delta <= n.last - n.first) @intCast(delta + n.first) else n.payload;
                },
            }
        }
    };
}
