//! Bind relocatable addresses once per module. Offsets survive growth of
//! the rodata column and both native back ends already relocate str_ptr.
const std = @import("std");
const interchangeable = @import("../types/relate.zig").interchangeable;
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const lower = @import("lower.zig");
const places = @import("places.zig");
const slices = @import("slices.zig");
const floats = @import("floats.zig");
const eval = @import("eval.zig");
const memory = @import("memory.zig");
const dispatch = @import("dispatch.zig");
const virtual = @import("virtual.zig");
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const testing = std.testing;
const Literal = @FieldType(@FieldType(g.Constant, "value"), "bytes");
const Item = @FieldType(@FieldType(g.Constant, "value"), "item");
const Contents = memory.Memory.Contents;

pub const ImageId = enum(u32) { _ };
/// The memory of a finished constant or static. This is the only form of a constant's value.
pub const Image = struct {
    bytes: []const u8,
    alignment: u32,
    /// Ranges without a value, in order.
    undef: []const Contents.Span = &.{},
    /// In order of offset. The word at an offset says where in the target the pointer is.
    pointers: []const Link = &.{},
    state: State = .loose,
    /// The program may write to it: a `static mut`, or one with interior mutability.
    writable: bool = false,
    is: Kind = .data,
    /// It is a static, so `writable` is known from the start, whoever points at it.
    static: bool = false,
    /// Bytes of a pointer in it.
    unit: u8 = 8,
    /// It is a `static mut`, so what it alone points at can be written to as well.
    mutable: bool = false,
    /// It is the text of a literal, or memory made global. Nothing may write to that, also where a static that can be
    /// written to points at it.
    literal: bool = false,

    /// What it stands for. Only `data` has bytes here.
    pub const Kind = union(enum) {
        data,
        /// As an item type. Its home only says that `wanted` has had it.
        function: ty.Ty,
        /// By number in `Pool.views`. The module has it already, so it has its home from the start.
        vtable: u32,
        /// By number in `Pool.foreign`. Another image holds its bytes.
        external: u32,
    };
    comptime {
        // Each constant and literal of a program has one.
        std.debug.assert(@sizeOf(Image) <= 80);
    }
    pub const Link = struct { offset: u32, target: ImageId };
    pub const State = union(enum) {
        /// Why it has no value: a static still being evaluated (`ConstantCycle`), or the fault that ended that.
        missing: anyerror,
        /// It has its value. The module gives it a place when generated code first needs an address.
        loose,
        placed: Home,
    };
    /// What a program may write to by way of a static: nothing, its own bytes (interior mutability), or also what it
    /// points at (`static mut`). A constant's memory behind any other static has no cell and nobody has it by `&mut`:
    /// E0492 and E0764.
    pub const Writes = enum { none, own, all };
    /// Read-only data cannot hold an address, so an image with pointers is a global that `Pool.finish` completes.
    pub const Home = struct { offset: u32, global: bool = false };

    fn placedAlignment(it: Image) u32 {
        return if (it.pointers.len != 0) @max(it.alignment, it.unit) else it.alignment;
    }

    pub fn placement(it: Image) anyerror!Home {
        return switch (it.state) {
            .missing => |err| err,
            .loose => error.UnplacedConstant,
            .placed => |at| at,
        };
    }

    pub fn function(it: Image) ?ty.Ty {
        return if (it.is == .function) it.is.function else null;
    }

    pub fn word(image: Image, at: usize) !u64 {
        if (at + image.unit > image.bytes.len) return error.InvalidConstantImage;
        return memory.Memory.readWord(image.bytes[at..][0..image.unit], image.link(at) != null);
    }

    /// The pointers and gaps that start before `at`.
    fn before(list: anytype, comptime field: []const u8, at: u64) usize {
        return std.sort.partitionPoint(@typeInfo(@TypeOf(list)).pointer.child, list, at, struct {
            fn less(limit: u64, x: @typeInfo(@TypeOf(list)).pointer.child) bool {
                return @field(x, field) < limit;
            }
        }.less);
    }

    pub fn link(image: Image, at: u64) ?ImageId {
        const i = before(image.pointers, "offset", at);
        return if (i < image.pointers.len and image.pointers[i].offset == at) image.pointers[i].target else null;
    }

    /// Whether any of these bytes has no value.
    pub fn missing(image: Image, at: u64, len: u64) bool {
        if (len == 0) return false;
        const i = before(image.undef, "start", at +| len);
        return i != 0 and image.undef[i - 1].start + @as(u64, image.undef[i - 1].len) > at;
    }

    /// Whether any of these bytes belongs to a pointer.
    pub fn pointed(image: Image, at: u64, len: u64) bool {
        if (len == 0) return false;
        const i = before(image.pointers, "offset", at +| len);
        return i != 0 and image.pointers[i - 1].offset + @as(u64, image.unit) > at;
    }

    /// Whether all of these bytes are there, and are numbers.
    pub fn whole(image: Image, at: u64, len: u64) bool {
        return at +| len <= image.bytes.len and !image.missing(at, len) and !image.pointed(at, len);
    }

    pub fn scalar(image: Image) !u128 {
        if (image.pointers.len != 0) return error.PointerAsInteger;
        if (image.undef.len != 0) return error.Uninitialized;
        if (image.bytes.len > 16) return error.GapConstant;
        var buffer: [16]u8 = @splat(0);
        @memcpy(buffer[0..image.bytes.len], image.bytes);
        return mem.readInt(u128, &buffer, .little);
    }
};
pub const Value = struct { t: ty.Ty, image: ImageId };

/// What a caller location points at. An origin does not name its crate.
pub const Site = struct { crate: u32, origin: @FieldType(g.BlockInfo, "origin") };

/// What each thread's copy of a static starts as.
const ThreadLocal = struct {
    t: ty.Ty,
    initial: ImageId,
    /// Its position in `Pool.thread_images`, which is its number in the module.
    number: u32,
};

pub const Span = ssa.DataSpan(ids.Def, ids.Def.none);

pub const Pool = struct {
    threads: IdMap(ids.Def, ThreadLocal) = .empty,
    /// Their homes come last, in `finish`: code needs only the number.
    thread_images: ArrayList(ImageId) = .empty,
    native_threads: ArrayList(ssa.ThreadImage) = .empty,
    /// Addresses in `native_threads`. Each `at` counts from the start of its thread-local.
    thread_pointers: ArrayList(struct { number: u32, pointer: ssa.DataPointer }) = .empty,
    module: *ssa.Module,
    allocator: A,
    images: ArrayList(Image) = .empty,
    views: ArrayList(virtual.View) = .empty,
    foreign: ArrayList(Foreign) = .empty,
    /// Where statics have to lie that name a section: room that the module keeps for them.
    rooms: IdMap(ImageId, Image.Home) = .empty,
    statics: IdMap(ids.Def, ImageId) = .empty,
    /// Statics that point at each other are placed together, once all of them have their values.
    pending: u32 = 0,
    waiting: ArrayList(ids.Def) = .empty,
    literals: IdMap(Literal, ImageId) = .empty,
    items: IdMap(Item, Value) = .empty,
    /// Constants that a type spells out, such as an enum value given to a const parameter.
    trees: IdMap(ty.Term, Value) = .empty,
    /// The placed images that hold pointers.
    linked: ArrayList(ImageId) = .empty,
    locations: IdMap(Site, ImageId) = .empty,
    functions: IdMap(ty.Ty, ImageId) = .empty,
    /// Function images whose placement requires a proof in the instance graph.
    pure: IdMap(ImageId, void) = .empty,
    vtables: IdMap(u32, ImageId) = .empty,
    /// Functions that placed images point at and that need code. The instance queue empties it.
    wanted: ArrayList(ty.Ty) = .empty,
    /// Read-only images with a home, by content: two that are equal share one.
    merged: std.HashMapUnmanaged(ImageId, void, Content, 80) = .empty,
    /// Set where records are made: then these say what each address is, and which static an image is.
    traced: bool = false,
    homes: IdMap(Address, ImageId) = .empty,
    owners: IdMap(ImageId, ids.Def) = .empty,

    /// A foreign static: its symbol in the module, and how many bytes its type has.
    pub const Foreign = struct { symbol: u32, extent: u64 };
    pub const Address = struct { offset: u32, global: u32 };

    const Content = struct {
        pool: *const Pool,

        /// What an address in an image is once the module is laid out.
        const Place = struct { kind: enum { function, external, global, rodata }, at: u32 };

        fn place(c: Content, id: ImageId) Place {
            const it = c.pool.image(id);
            switch (it.is) {
                .function => |f| return .{ .kind = .function, .at = @backingInt(f) },
                .external => |n| return .{ .kind = .external, .at = c.pool.foreign.items[n].symbol },
                .data, .vtable => {},
            }
            const at = it.state.placed;
            return .{ .kind = if (at.global) .global else .rodata, .at = at.offset };
        }

        pub fn hash(c: Content, id: ImageId) u64 {
            const it = c.pool.image(id);
            var h = std.hash.Wyhash.init(it.alignment);
            h.update(it.bytes);
            for (it.pointers) |p| std.hash.autoHash(&h, .{ p.offset, c.place(p.target) });
            return h.final();
        }

        pub fn eql(c: Content, x: ImageId, y: ImageId) bool {
            const m = c.pool.image(x);
            const n = c.pool.image(y);
            if (m.alignment != n.alignment or m.pointers.len != n.pointers.len or !mem.eql(u8, m.bytes, n.bytes)) {
                return false;
            }
            for (m.pointers, n.pointers) |p, q| {
                if (p.offset != q.offset or !std.meta.eql(c.place(p.target), c.place(q.target))) return false;
            }
            return true;
        }
    };

    pub fn deinit(pool: *Pool) void {
        for (pool.images.items) |it| {
            pool.allocator.free(it.bytes);
            pool.allocator.free(it.undef);
            pool.allocator.free(it.pointers);
        }
        pool.images.deinit(pool.allocator);
        pool.views.deinit(pool.allocator);
        pool.foreign.deinit(pool.allocator);
        pool.rooms.deinit(pool.allocator);
        pool.threads.deinit(pool.allocator);
        pool.native_threads.deinit(pool.allocator);
        pool.thread_pointers.deinit(pool.allocator);
        pool.thread_images.deinit(pool.allocator);
        pool.statics.deinit(pool.allocator);
        pool.waiting.deinit(pool.allocator);
        pool.literals.deinit(pool.allocator);
        pool.items.deinit(pool.allocator);
        pool.locations.deinit(pool.allocator);
        pool.trees.deinit(pool.allocator);
        pool.linked.deinit(pool.allocator);
        pool.functions.deinit(pool.allocator);
        pool.pure.deinit(pool.allocator);
        pool.vtables.deinit(pool.allocator);
        pool.wanted.deinit(pool.allocator);
        pool.merged.deinit(pool.allocator);
        pool.homes.deinit(pool.allocator);
        pool.owners.deinit(pool.allocator);
    }

    pub fn image(pool: *const Pool, id: ImageId) Image {
        return pool.images.items[@backingInt(id)];
    }

    pub fn view(pool: *const Pool, it: Image) ?virtual.View {
        return if (it.is == .vtable) pool.views.items[it.is.vtable] else null;
    }

    pub fn abroad(pool: *const Pool, it: Image) ?Foreign {
        return if (it.is == .external) pool.foreign.items[it.is.external] else null;
    }

    pub fn plain(pool: *Pool, bytes: []const u8, alignment: u32) !ImageId {
        return pool.holding(bytes, alignment, &.{});
    }

    pub fn holding(pool: *Pool, bytes: []const u8, alignment: u32, pointers: []const Image.Link) !ImageId {
        const own = try pool.allocator.dupe(u8, bytes);
        errdefer pool.allocator.free(own);
        const links = try pool.allocator.dupe(Image.Link, pointers);
        errdefer pool.allocator.free(links);
        return pool.add(.{ .bytes = own, .alignment = alignment, .pointers = links });
    }

    fn add(pool: *Pool, value: Image) !ImageId {
        const id = math.cast(u32, pool.images.items.len) orelse return error.TooManyConstantImages;
        try pool.images.append(pool.allocator, value);
        pool.images.items[id].unit = pool.module.word;
        return @fromBackingInt(id);
    }

    /// One image a function, so that equal pointers stay equal.
    pub fn code(pool: *Pool, function: ty.Ty) !ImageId {
        if (pool.functions.get(function)) |known| return known;
        const id = try pool.add(.{ .bytes = &.{}, .alignment = 1, .is = .{ .function = function } });
        try pool.functions.put(pool.allocator, function, id);
        return id;
    }

    pub fn pureCode(pool: *Pool, function: ty.Ty) !ImageId {
        const id = try pool.code(function);
        try pool.pure.put(pool.allocator, id, {});
        return id;
    }

    pub fn vtable(pool: *Pool, table: virtual.View) !ImageId {
        if (pool.vtables.get(table.offset())) |known| return known;
        try pool.views.append(pool.allocator, table);
        const id = try pool.add(.{
            .bytes = &.{},
            .alignment = 1,
            .is = .{ .vtable = @intCast(pool.views.items.len - 1) },
            .state = .{ .placed = .{ .offset = table.offset() } },
        });
        try pool.vtables.put(pool.allocator, table.offset(), id);
        return id;
    }

    /// What `sym` names, wherever the loader finds it.
    pub fn imported(pool: *Pool, sym: u32, extent: u64, alignment: u32) !ImageId {
        try pool.foreign.append(pool.allocator, .{ .symbol = sym, .extent = extent });
        return pool.add(.{
            .bytes = &.{},
            .alignment = alignment,
            .writable = true,
            .is = .{ .external = @intCast(pool.foreign.items.len - 1) },
            .state = .{ .placed = .{ .offset = 0 } },
        });
    }

    pub fn foreignStatic(pool: *Pool, def: ids.Def, sym: u32, extent: u64, alignment: u32) !void {
        const id = try pool.imported(sym, extent, alignment);
        try pool.statics.put(pool.allocator, def, id);
        if (pool.traced) try pool.owners.put(pool.allocator, id, def);
    }

    /// A foreign static that stands for an address in the module.
    pub fn boundary(pool: *Pool, def: ids.Def, home: Image.Home) !void {
        const id = try pool.add(.{
            .bytes = &.{},
            .alignment = 1,
            .writable = true,
            .static = true,
            .state = .{ .placed = home },
        });
        try pool.statics.put(pool.allocator, def, id);
    }

    /// Give an image, and all it points at, an address in the module.
    pub fn place(pool: *Pool, id: ImageId, write: bool) anyerror!void {
        const it = &pool.images.items[@backingInt(id)];
        const writable = write and !it.literal;
        if (it.function()) |function| {
            if (it.state != .placed) try pool.wanted.append(pool.allocator, function);
            it.state = .{ .placed = .{ .offset = 0 } };
            return;
        }
        switch (it.state) {
            .missing => |err| return err,
            .placed => return if (writable and !it.writable and !it.static) error.GapSharedMutableImage,
            .loose => {},
        }
        // The loader fills whole words.
        const alignment = it.placedAlignment();
        if (!ssa.Module.validGlobalAlignment(alignment)) return error.GapStaticAlignment;
        const bytes: []const u8 = if (it.bytes.len == 0) &.{0} else it.bytes;
        // Read-only data shares a section whose alignment is 16.
        if (!it.static) it.writable = writable;
        const shared = !it.static and !writable;
        if (shared) {
            for (it.pointers) |p| if (pool.image(p.target).state != .placed) try pool.place(p.target, false);
            // A static that this points at can point back.
            if (it.state == .placed) return;
            const slot = try pool.merged.getOrPutContext(pool.allocator, id, .{ .pool = pool });
            if (slot.found_existing) {
                it.state = pool.image(slot.key_ptr.*).state;
                return;
            }
        }
        // Only a static has one.
        if (if (it.static) pool.rooms.get(id) else null) |room| {
            if (room.offset % alignment != 0) return error.GapStaticAlignment;
            // Nothing can write to the code's segment, not even the loader.
            if (!room.global and (it.writable or it.pointers.len != 0)) return error.GapLinkSection;
            const list = if (room.global) &pool.module.globals else &pool.module.rodata;
            @memcpy(list.items[room.offset..][0..it.bytes.len], it.bytes);
            it.state = .{ .placed = room };
            try pool.module.pieces.append(pool.allocator, .{
                .at = room.offset,
                .len = @intCast(@max(1, it.bytes.len)),
                .alignment = alignment,
                .global = room.global,
                .kept = true,
                .writable = it.writable,
            });
            if (it.pointers.len != 0) try pool.linked.append(pool.allocator, id);
            for (it.pointers) |p| if (pool.image(p.target).state != .placed) try pool.place(p.target, it.mutable);
            return;
        }
        const start = mem.alignForward(u64, pool.module.rodata.items.len, alignment);
        if (start > math.maxInt(u32) or bytes.len > math.maxInt(u32) - start) return error.RodataTooLarge;
        const global = it.writable or it.pointers.len != 0 or alignment > 16;
        const inner = if (it.static) it.mutable else writable;
        const home: Image.Home = .{
            .global = global,
            .offset = if (global)
                try pool.module.addGlobal(pool.allocator, bytes, alignment)
            else
                try pool.module.addAlignedRodata(pool.allocator, bytes, alignment),
        };
        it.state = .{ .placed = home };
        try pool.module.pieces.append(pool.allocator, .{
            .at = home.offset,
            .len = @intCast(bytes.len),
            .alignment = alignment,
            .global = global,
            .writable = it.writable,
        });
        if (global and !it.writable) try pool.module.fix(pool.allocator, home.offset, @intCast(bytes.len));
        if (pool.traced) {
            try pool.homes.put(pool.allocator, .{ .offset = home.offset, .global = @intFromBool(global) }, id);
        }
        if (it.pointers.len != 0) try pool.linked.append(pool.allocator, id);
        if (!shared) for (it.pointers) |p| if (pool.image(p.target).state != .placed) try pool.place(p.target, inner);
    }

    /// The static stays in the program, even if nothing names it.
    pub fn keep(pool: *Pool, def: ids.Def) !void {
        const it = pool.image(pool.statics.get(def) orelse return);
        if (it.state != .placed or it.is != .data) return;
        const home = it.state.placed;
        try pool.module.pieces.append(pool.allocator, .{
            .at = home.offset,
            .len = @intCast(@max(1, it.bytes.len)),
            .alignment = it.placedAlignment(),
            .global = home.global,
            .kept = true,
            .writable = it.writable,
        });
    }

    /// Hand the module the addresses that placed images hold. Everything has its home, and every function its id, by
    /// now.
    pub fn finish(pool: *Pool, instances: *const lower.calls.Instances) !void {
        if (pool.wanted.items.len != 0) return error.UnplacedConstant;
        try pool.placeThreads();
        mem.sort(ImageId, pool.linked.items, pool.images.items, struct {
            fn less(images: []const Image, x: ImageId, y: ImageId) bool {
                return images[@backingInt(x)].state.placed.offset < images[@backingInt(y)].state.placed.offset;
            }
        }.less);
        for (pool.linked.items) |id| {
            const it = pool.image(id);
            for (it.pointers) |p| {
                if (pool.image(p.target).function()) |function| {
                    if (try it.word(p.offset) != 0) return error.InvalidFunctionAddress;
                    const instance = instances.get(function) orelse return error.GapInstance;
                    try pool.module.addDataPointer(pool.allocator, .{
                        .at = it.state.placed.offset + p.offset,
                        .target = try instance.dataAddress(),
                    });
                    continue;
                }
                if (pool.abroad(pool.image(p.target))) |foreign| {
                    const distance = math.cast(i32, @as(i64, @bitCast(try it.word(p.offset)))) orelse
                        return error.GapForeignStaticPointer;
                    try pool.module.addDataPointer(pool.allocator, .{
                        .at = it.state.placed.offset + p.offset,
                        .target = .{ .external = .{ .sym = foreign.symbol, .distance = distance } },
                    });
                    continue;
                }
                const to = try pool.image(p.target).placement();
                if (pool.view(pool.image(p.target))) |table| {
                    if (try it.word(p.offset) != 0) return error.InvalidVtable;
                    const all = table.span();
                    try pool.module.addDataPointer(pool.allocator, .{
                        .at = it.state.placed.offset + p.offset,
                        .target = .{ .rodata = to.offset },
                        .tables = .{ .offset = all.offset, .len = all.len },
                    });
                    continue;
                }
                const offset = math.cast(u32, to.offset +| try it.word(p.offset)) orelse
                    return error.InvalidDataPointer;
                const stop = to.offset + @as(u32, @intCast(pool.image(p.target).bytes.len));
                try pool.module.addDataPointer(pool.allocator, .{
                    .at = it.state.placed.offset + p.offset,
                    .target = if (to.global) .{ .global = offset } else .{ .rodata = offset },
                    .object = to.offset,
                    .len = stop -| offset,
                });
            }
        }
        pool.linked.clearRetainingCapacity();
    }

    /// Moves `thread_pointers` to where `finish` placed the thread-locals, in ascending order.
    pub fn nativePointers(pool: *Pool, a: A) ![]const ssa.DataPointer {
        const out = try a.alloc(ssa.DataPointer, pool.thread_pointers.items.len);
        const block = pool.module.threads;
        for (out, pool.thread_pointers.items) |*to, from| {
            to.* = from.pointer;
            to.at += block.at + block.offsets[from.number];
            // The writer of the image adds nothing to what is there.
            @memset(pool.module.globals.items[to.at..][0..pool.module.word], 0);
        }
        mem.sortUnstable(ssa.DataPointer, out, {}, struct {
            fn less(_: void, x: ssa.DataPointer, y: ssa.DataPointer) bool {
                return x.at < y.at;
            }
        }.less);
        return out;
    }

    /// Where everything lies, after `finish`: the data, then the thread-locals by number.
    pub fn spans(
        pool: *const Pool,
        a: A,
        tables: *const virtual.Registry,
        explain: bool,
    ) !struct { []const Span, []const Span } {
        var defs: IdMap(ImageId, ids.Def) = .empty;
        defer defs.deinit(a);
        var it = pool.statics.iterator();
        while (it.next()) |e| try defs.put(a, e.value_ptr.*, e.key_ptr.*);
        var sites: IdMap(ImageId, void) = .empty;
        defer sites.deinit(a);
        var known = pool.locations.valueIterator();
        while (known.next()) |id| try sites.put(a, id.*, {});
        const threads = try a.alloc(
            Span,
            pool.thread_images.items.len + if (explain) pool.native_threads.items.len else 0,
        );
        var own: IdMap(ImageId, void) = .empty;
        defer own.deinit(a);
        for (threads[0..pool.thread_images.items.len], pool.thread_images.items) |*to, id| {
            const x = pool.image(id);
            to.* = .{
                .at = x.state.placed.offset,
                .len = @intCast(x.bytes.len),
                .global = true,
                .kind = .thread,
                .thread_writable = x.writable,
                .alignment = x.placedAlignment(),
            };
            try own.put(a, id, {});
        }
        if (explain) {
            var locals = pool.threads.iterator();
            while (locals.next()) |e| threads[e.value_ptr.number].def = e.key_ptr.*;
            const block = pool.module.threads;
            const first = pool.thread_images.items.len;
            for (threads[first..], pool.native_threads.items, first..) |*s, start, i| {
                s.* = .{
                    .at = block.at + block.offsets[i],
                    .len = @intCast(start.bytes.len),
                    .global = true,
                    .kind = .thread,
                    .thread_writable = true,
                    .alignment = start.alignment,
                };
            }
        }
        var out: ArrayList(Span) = .empty;
        for (pool.images.items, 0..) |x, i| {
            const id: ImageId = @fromBackingInt(@as(u32, @intCast(i)));
            if (x.state != .placed or own.contains(id)) continue;
            const home = x.state.placed;
            switch (x.is) {
                // The tables follow, also those that only code reads.
                .function, .external, .vtable => {},
                .data => try out.append(a, .{
                    .at = home.offset,
                    .len = @intCast(x.bytes.len),
                    .global = home.global,
                    .alignment = x.placedAlignment(),
                    .kind = if (x.writable) .shared else if (sites.contains(id)) .location else .data,
                    .def = defs.get(id) orelse ids.Def.none,
                }),
            }
        }
        var each = tables.tables.valueIterator();
        while (each.next()) |t| {
            const all = t.span();
            try out.append(a, .{ .at = all.offset, .len = all.len, .global = false, .alignment = 8, .kind = .data });
        }
        return .{ out.items, threads };
    }

    fn placeThreads(pool: *Pool) !void {
        const all = pool.thread_images.items;
        const images = try pool.allocator.alloc(ssa.ThreadImage, all.len + pool.native_threads.items.len);
        defer pool.allocator.free(images);
        const starts = images[0..all.len];
        @memcpy(images[all.len..], pool.native_threads.items);
        for (starts, all) |*start, id| {
            const it = pool.image(id);
            const linked = it.pointers.len != 0;
            start.* = .{ .bytes = it.bytes, .alignment = it.placedAlignment(), .linked = linked };
        }
        try pool.module.placeThreads(pool.allocator, images);
        const block = pool.module.threads;
        for (all, starts, 0..) |id, start, number| {
            pool.images.items[@backingInt(id)].state = .{ .placed = .{
                .global = true,
                .offset = block.at + block.offsets[number],
            } };
            if (start.linked) try pool.linked.append(pool.allocator, id);
        }
    }

    /// Place what generated code addresses when it uses the constant `k`.
    pub fn reach(pool: *Pool, ts: ty.Types, k: g.Constant) !void {
        const value = try find(pool, k) orelse return;
        switch (ts.tag(k.ty)) {
            .adt, .closure, .coroutine, .coroutine_closure, .tuple, .array => try pool.place(value.image, false),
            else => for (pool.image(value.image).pointers) |p|
                if (pool.image(p.target).state != .placed) try pool.place(p.target, false),
        }
    }

    /// What the address of a static is an address of.
    pub const Standing = union(enum) {
        /// The number of its thread's copy.
        thread: u32,
        /// A symbol.
        external: u32,
        /// A foreign static whose name a function of the program has.
        function: ty.Ty,
        own: Image.State,
    };

    pub fn standing(pool: *const Pool, def: ids.Def) ?Standing {
        if (pool.threads.get(def)) |t| return .{ .thread = t.number };
        const it = pool.image(pool.statics.get(def) orelse return null);
        return switch (it.is) {
            .external => |n| .{ .external = pool.foreign.items[n].symbol },
            .function => |f| .{ .function = f },
            .data, .vtable => .{ .own = it.state },
        };
    }

    /// A static whose value is known.
    pub fn static(pool: *Pool, def: ids.Def, id: ImageId, writes: Image.Writes) !void {
        const it = pool.image(id);
        try pool.begin(def, it.bytes.len, it.alignment, writes);
        try pool.end(def, id);
    }

    /// The static has its address from now on, so its value can hold it, by way of other statics or not.
    pub fn begin(pool: *Pool, def: ids.Def, size: u64, alignment: u32, writes: Image.Writes) !void {
        if (pool.statics.contains(def) or pool.threads.contains(def)) return error.DuplicateStatic;
        try pool.waiting.ensureUnusedCapacity(pool.allocator, 1);
        const bytes = try pool.allocator.alloc(u8, math.cast(usize, size) orelse return error.AllocationTooLarge);
        errdefer pool.allocator.free(bytes);
        @memset(bytes, 0);
        const id = try pool.add(.{
            .bytes = bytes,
            .alignment = alignment,
            .writable = writes != .none,
            .mutable = writes == .all,
            .static = true,
            .state = .{ .missing = error.ConstantCycle },
        });
        errdefer pool.images.items.len -= 1;
        try pool.statics.put(pool.allocator, def, id);
        if (pool.traced) try pool.owners.put(pool.allocator, id, def);
        pool.waiting.appendAssumeCapacity(def);
        pool.pending += 1;
    }

    /// `value` is an image that nothing points at yet, or the fault that `begin` was followed by.
    pub fn end(pool: *Pool, def: ids.Def, value: anyerror!ImageId) !void {
        const it = &pool.images.items[@backingInt(pool.statics.get(def).?)];
        pool.pending -= 1;
        defer if (pool.pending == 0) pool.waiting.clearRetainingCapacity();
        // What was evaluated on the way may point at the one that failed. It is evaluated again when it is needed.
        errdefer if (pool.pending == 0) for (pool.waiting.items) |d| {
            if (pool.image(pool.statics.get(d).?).state != .placed) _ = pool.statics.remove(d);
        };
        const id = value catch |err| {
            it.state = .{ .missing = err };
            return err;
        };
        const from = &pool.images.items[@backingInt(id)];
        if (from.bytes.len != it.bytes.len or from.alignment != it.alignment) {
            it.state = .{ .missing = error.InvalidConstantImage };
            return error.InvalidConstantImage;
        }
        pool.allocator.free(it.bytes);
        it.bytes = from.bytes;
        it.undef = from.undef;
        it.pointers = from.pointers;
        it.state = .loose;
        from.* = .{ .bytes = &.{}, .alignment = 1 };
        if (pool.pending != 0) return;
        for (pool.waiting.items) |d| {
            const own = pool.statics.get(d).?;
            // Its fault stopped only what asked for it.
            if (pool.image(own).state == .missing) _ = pool.statics.remove(d) else try pool.place(own, false);
        }
    }

    pub fn threadLocal(pool: *Pool, def: ids.Def, t: ty.Ty, id: ImageId, writes: Image.Writes) !void {
        if (pool.statics.contains(def) or pool.threads.contains(def)) return error.DuplicateStatic;
        if (!ssa.Module.validGlobalAlignment(pool.image(id).alignment)) return error.GapStaticAlignment;
        const number = math.cast(u32, pool.thread_images.items.len) orelse return error.TooManyConstantImages;
        try pool.thread_images.append(pool.allocator, id);
        try pool.threads.put(pool.allocator, def, .{ .t = t, .initial = id, .number = number });
        pool.images.items[@backingInt(id)].writable = writes != .none;
        // All copies start with the same addresses, so what they point at is shared, as for a static.
        for (pool.image(id).pointers) |p| {
            if (pool.image(p.target).state != .placed) try pool.place(p.target, writes == .all);
        }
    }

    pub fn literal(pool: *Pool, key: Literal, bytes: []const u8) !ImageId {
        if (pool.literals.contains(key)) return error.DuplicateLiteral;
        if (key.kind == .str and !std.unicode.utf8ValidateSlice(bytes)) return error.InvalidUtf8;
        if (key.kind == .c_str and
            (bytes.len == 0 or
                bytes[bytes.len - 1] != 0 or
                mem.indexOfScalar(u8, bytes[0 .. bytes.len - 1], 0) != null))
        {
            return error.InvalidCString;
        }
        const id = try pool.plain(bytes, 1);
        pool.images.items[@backingInt(id)].literal = true;
        try pool.literals.put(pool.allocator, key, id);
        return id;
    }

    /// Sites may share an image, which is a whole `core::panic::Location`.
    pub fn locate(pool: *Pool, site: Site, at: ImageId) !void {
        const slot = try pool.locations.getOrPut(pool.allocator, site);
        if (slot.found_existing and slot.value_ptr.* != at) return error.DuplicateLocation;
        slot.value_ptr.* = at;
    }

    pub fn item(pool: *Pool, key: Item, t: ty.Ty, id: ImageId) !void {
        if (pool.items.contains(key)) return error.DuplicateConstant;
        try pool.items.put(pool.allocator, key, .{ .t = t, .image = id });
    }
};

/// The image that holds the value of `k` itself. A literal's and a static's constant is an address, so it has none.
pub fn find(pool: ?*const Pool, k: g.Constant) !?Value {
    const p = pool orelse return null;
    const value = switch (k.value) {
        .item => |key| p.items.get(key) orelse return error.GapConstantItem,
        .term => |term| p.trees.get(term) orelse return null,
        .static, .bytes, .zero_sized, .assembly => return null,
    };
    if (value.t != k.ty) return error.ConstantTypeMismatch;
    return value;
}

fn target(pool: ?*const Pool, k: g.Constant) !ImageId {
    const p = pool orelse return error.GapConstantPool;
    return switch (k.value) {
        .static => |def| p.statics.get(def) orelse error.GapStatic,
        .bytes => |key| p.literals.get(key) orelse error.GapLiteral,
        else => error.GapAddressConstant,
    };
}

pub fn bits(ts: ty.Types, pool: ?*const Pool, k: g.Constant) !u128 {
    if (try find(pool, k)) |value| return pool.?.image(value.image).scalar();
    switch (k.value) {
        .term => |term| {
            if (ts.tag(term) != .ct_int) return error.GapConstantTerm;
            const n = ts.get(term).ct_int;
            return @as(u128, n.w0) | @as(u128, n.w1) << 32 | @as(u128, n.w2) << 64 | @as(u128, n.w3) << 96;
        },
        .item => return error.GapConstantPool,
        else => return error.GapConstant,
    }
}

/// The address of the caller's location that `site` reports.
pub fn located(pool: ?*const Pool, b: *ssa.SsaBuilder, site: Site) !ssa.ValueId {
    const p = pool orelse return error.GapCallerLocation;
    return address(p, b, p.locations.get(site) orelse return error.GapCallerLocation);
}

fn address(pool: *const Pool, b: *ssa.SsaBuilder, id: ImageId) !ssa.ValueId {
    const it = pool.image(id);
    switch (it.is) {
        .function => return error.InvalidFunctionAddress,
        .vtable => |n| return virtual.address(b, pool.views.items[n]),
        .external => |n| return b.reinterpret(try b.externAddr(pool.foreign.items[n].symbol), .u64),
        .data => {},
    }
    const home = try it.placement();
    return b.reinterpret(
        if (home.global) try b.globalAddr(home.offset) else try b.strPtr(home.offset, @intCast(it.bytes.len)),
        .u64,
    );
}

fn part(c: *lower.Context, it: Image, at: usize) !ssa.ValueId {
    const n = try it.word(at);
    const to = it.link(at) orelse return c.b.constU64(n);
    if (c.pool.?.image(to).function()) |function| {
        return if (n == 0) dispatch.pointer(c, function) else error.InvalidFunctionAddress;
    }
    const base = try address(c.pool.?, c.b, to);
    return if (n == 0) base else c.b.add(base, try c.b.constU64(n));
}

pub fn operand(c: *lower.Context, k: g.Constant) !ssa.ValueId {
    if (places.pointer(c.ts, k.ty)) {
        try places.thinWith(c.ts, k.ty, c.records);
        if (try find(c.pool, k)) |value| return part(c, c.pool.?.image(value.image), 0);
        const p = c.pool orelse return error.GapConstantPool;
        const id = try target(c.pool, k);
        return if (p.image(id).function()) |function| dispatch.pointer(c, function) else address(p, c.b, id);
    }
    const v = try bits(c.ts, c.pool, k);
    if (floats.kind(k.ty)) |f| return c.b.reinterpret(try c.b.constU64(@truncate(v)), f);
    const int = try lower.Integer.of(c.ts, k.ty);
    return c.b.constU64(int.word(@truncate(v)));
}

pub fn literalSlice(c: *lower.Context, k: g.Constant) !@import("wide.zig").Pair {
    if (try find(c.pool, k)) |value| {
        const it = c.pool.?.image(value.image);
        return .{ .lo = try part(c, it, 0), .hi = try part(c, it, it.unit) };
    }
    const id = try target(c.pool, k);
    return .{
        .lo = try address(c.pool.?, c.b, id),
        .hi = try c.b.constU64(try literalLength(c.ts, c.records, c.pool.?, k, id)),
    };
}

/// A C string counts its final zero: `CStr` is a record around the whole slice.
fn literalLength(
    ts: ty.Types,
    table: ?*const @import("records.zig").Table,
    pool: *const Pool,
    k: g.Constant,
    id: ImageId,
) !u64 {
    if (k.value != .bytes) return error.GapSliceConstant;
    const counted = switch (k.value.bytes.kind) {
        .str => try places.pointee(ts, k.ty) == ty.Ty.prim(.str),
        .c_str => try slices.meta(ts, table, k.ty) == .length,
        .byte_str => false,
    };
    return if (counted) pool.image(id).bytes.len else error.GapSliceConstant;
}

/// The address of a record, tuple or array constant.
pub fn composite(c: *lower.Context, k: g.Constant) !ssa.ValueId {
    const value = try find(c.pool, k) orelse return error.GapAggregateConstant;
    return address(c.pool.?, c.b, value.image);
}

fn threadInfo(pool: ?*const Pool, ts: ty.Types, t: ty.Ty, def: ids.Def) !ThreadLocal {
    const p = pool orelse return error.GapThreadLocal;
    const info = p.threads.get(def) orelse return error.GapThreadLocal;
    if (try places.pointee(ts, t) != info.t) return error.PointerTypeMismatch;
    return info;
}

pub fn threadAddress(c: *lower.Context, t: ty.Ty, def: ids.Def) !ssa.ValueId {
    return c.b.threadAddr((try threadInfo(c.pool, c.ts, t, def)).number);
}

pub const Loaded = struct {
    pool: ?*const Pool,
    stage: eval.Stage = .running,
    images: IdMap(ImageId, memory.Pointer) = .empty,
    sources: IdMap(u32, ImageId) = .empty,

    pub fn deinit(state: *Loaded, a: A) void {
        state.images.deinit(a);
        state.sources.deinit(a);
    }

    pub fn threadAddressEval(state: *Loaded, frame: *eval.Frame, dst: eval.Slot, def: ids.Def) !void {
        const info = try threadInfo(state.pool, frame.ts, dst.t, def);
        // One evaluation is one thread.
        try frame.mem.writePointer(dst.address, dst.by(frame.mem.word), try state.load(frame, info.initial));
    }

    pub fn load(state: *Loaded, frame: *eval.Frame, id: ImageId) anyerror!memory.Pointer {
        if (state.images.get(id)) |known| return known;
        const it = state.pool.?.image(id);
        if (it.function()) |function| {
            const p = try frame.functions.address(frame, function);
            try state.images.put(frame.a, id, p);
            try state.sources.put(frame.a, p.id, id);
            return p;
        }
        if (state.pool.?.view(it)) |view| {
            const p = try frame.vtables.view(frame, view);
            try state.images.put(frame.a, id, p);
            try state.sources.put(frame.a, p.id, id);
            return p;
        }
        try frame.charge(it.bytes.len);
        const foreign = state.pool.?.abroad(it);
        const why: ?memory.Error = if (it.state == .missing)
            error.ConstantCycle
        else if (foreign != null)
            error.ForeignStaticInConstant
        else if (it.static and it.writable and state.stage == .constant)
            error.MutableStaticInConstant
        else
            null;
        if (why) |err| {
            const p = try frame.mem.closed(frame.a, if (foreign) |f| f.extent else it.bytes.len, it.alignment, err);
            try state.images.put(frame.a, id, p);
            try state.sources.put(frame.a, p.id, id);
            return p;
        }
        const p = try frame.mem.initialized(frame.a, it.bytes, it.alignment);
        // A static may point at itself.
        try state.images.put(frame.a, id, p);
        try state.sources.put(frame.a, p.id, id);
        for (it.undef) |span| try frame.mem.uninit(try frame.mem.offset(p, span.start), span.len);
        for (it.pointers) |link| {
            const to = try state.load(frame, link.target);
            try frame.mem.writePointer(try frame.mem.offset(p, link.offset), 1, .{
                .id = to.id,
                .offset = try it.word(link.offset),
            });
        }
        if (!it.writable or state.stage != .running) try frame.mem.freeze(p);
        return p;
    }

    /// Keep an allocation, and everything it points at, after the evaluation ends.
    pub fn capture(state: *Loaded, frame: *eval.Frame, pool: *Pool, id: u32) anyerror!ImageId {
        // A previously loaded address can have acquired a pure coercion since.
        if (frame.functions.by_address.get(id)) |function|
            return if (frame.functions.pure.contains(id)) pool.pureCode(function) else pool.code(function);
        if (state.sources.get(id)) |known| return known;
        if (frame.vtables.tables.get(id)) |view| {
            const image = try pool.vtable(view);
            try state.sources.put(frame.a, id, image);
            return image;
        }
        const origin = try frame.mem.origin(id);
        if (origin == .own) return error.NotMadeGlobal;
        const found = try frame.mem.contents(pool.allocator, id);
        errdefer pool.allocator.free(found.undef);
        defer pool.allocator.free(found.pointers);
        const image = try pool.plain(found.bytes, found.alignment);
        try state.sources.put(frame.a, id, image);
        const links = try pool.allocator.alloc(Image.Link, found.pointers.len);
        errdefer pool.allocator.free(links);
        for (found.pointers, links) |from, *to| {
            to.* = .{ .offset = from.offset, .target = try state.capture(frame, pool, from.target) };
        }
        const it = &pool.images.items[@backingInt(image)];
        it.undef = found.undef;
        it.literal = origin == .global;
        it.pointers = links;
        return image;
    }

    pub fn assign(state: *Loaded, frame: *eval.Frame, dst: eval.Slot, k: g.Constant) !void {
        if (!try interchangeable(frame.ts, dst.t, k.ty)) return error.ConstantTypeMismatch;
        if (try find(state.pool, k)) |value| {
            const size = state.pool.?.image(value.image).bytes.len;
            return frame.mem.copy(dst.address, try state.load(frame, value.image), size, 1, false);
        }
        const id = try target(state.pool, k);
        try frame.mem.writePointer(dst.address, dst.by(frame.mem.word), try state.load(frame, id));
        if (slices.fat(frame.ts, frame.table, k.ty)) {
            try frame.mem.write(
                try frame.mem.offset(dst.address, frame.mem.word),
                frame.mem.word,
                dst.by(frame.mem.word),
                try literalLength(frame.ts, frame.table, state.pool.?, k, id),
            );
        }
    }
};

test "rust.code immutable static and string addresses relocate with the image" {
    const native = @import("native_test.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var module: ssa.Module = .{};
    var pool = Pool{ .allocator = a, .module = &module };
    defer pool.deinit();
    const def = ids.Def.fromRaw(3);
    const key: Literal = .{ .text = @fromBackingInt(1), .kind = .str };
    const item: Item = .{ .def = .fromRaw(1), .args = .no_args };
    const word = ty.Ty.prim(.u64);
    const text = "three";
    const initial: u64 = 0xabcde992b303c6e0;
    try pool.place(try pool.literal(key, text), false);
    try pool.static(def, try pool.plain(mem.asBytes(&initial), 8), .none);
    try pool.item(item, word, try pool.plain(&.{ 0xe1, 0xbc, 0, 0, 0, 0, 0, 0 }, 8));
    var body = try native.parse(
        a,
        "1 u64 u64 u64 u64 usize u64; 2 copy 1; 3 copy 1; 4 copy 3; 5 cast 4; 0 add 1 2; 0 add 0 5; 0 bit_xor 0 1; ret",
    );
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[2].ty = try ts.make(.{ .ref = .{ .ty = word, .region = .re_erased, .mutability = .not } });
    locals[3].ty = try ts.make(.{ .ref = .{ .ty = .prim(.str), .region = .re_erased, .mutability = .not } });
    const stmts = try a.dupe(g.Statement, body.statements);
    body.statements = stmts;
    stmts[0].assign.value.use = .{ .constant = .{ .ty = locals[2].ty, .value = .{ .static = def } } };
    stmts[1].assign.value.use = .{ .constant = .{ .ty = locals[3].ty, .value = .{ .bytes = key } } };
    stmts[2].assign.value = .{ .unary = .{ .op = .ptr_metadata, .value = .{ .copy = .of(@fromBackingInt(3)) } } };
    stmts[4].assign.value.binary.rhs.copy.path.len = 1;
    stmts[6].assign.value.binary.rhs = .{ .constant = .{ .ty = word, .value = .{ .item = item } } };
    body.projections = &.{.deref};
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .pool = &pool }));
    var code = try calling.publish(a, &module);
    defer code.deinit();
    const run = try code.getFn(*const fn (u64) callconv(.c) u64, id);
    var scratch = heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();
    var random = std.Random.DefaultPrng.init(9203);
    const rng = random.random();
    for (0..2048) |_| {
        defer _ = scratch.reset(.retain_capacity);
        const x = rng.int(u64);
        const expected = try eval.program(scratch.allocator(), ts, &body, &.{x}, &.{}, 100, .{ .pool = &pool });
        try testing.expectEqual(@as(u128, (x +% initial +% text.len) ^ 0xbce1), expected);
        try testing.expectEqual(expected, @as(u128, run(x)));
    }
}

test "rust.code each thread starts with its own copy of a thread local" {
    const native = @import("native_test.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    const Entry = *const fn (u64) callconv(.c) u64;
    const Lane = struct {
        fn worker(run: Entry, out: *[2]u64) void {
            out.* = .{ run(11), run(21) };
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var module: ssa.Module = .{};
    var pool = Pool{ .allocator = a, .module = &module };
    defer pool.deinit();
    const def = ids.Def.fromRaw(3);
    const word = ty.Ty.prim(.u64);
    var body = try native.parse(a, "1 u64 u64 u64 u64; 2 copy 1; 2 add 2 1; 3 copy 1; 0 copy 3; ret");
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[2].ty = try ts.make(.{ .ptr = .{ .mutability = .mut, .ty = word } });
    locals[3].ty = locals[2].ty;
    const stmts = try a.dupe(g.Statement, body.statements);
    body.statements = stmts;
    body.projections = &.{.deref};
    stmts[0].assign.value = .{ .thread_local = def };
    stmts[1].assign.place.path.len = 1;
    stmts[1].assign.value.binary.lhs.copy.path.len = 1;
    stmts[2].assign.value = .{ .thread_local = def };
    stmts[3].assign.value.use.copy.path.len = 1;
    try testing.expectError(error.GapThreadLocal, lower.lowerWith(a, ts, &body, .{ .pool = &pool }));
    // Neither number nor place of the one that the code uses is zero.
    try pool.threadLocal(ids.Def.fromRaw(2), ty.Ty.prim(.u8), try pool.plain("x", 1), .none);
    const initial: u64 = 17;
    try pool.threadLocal(def, word, try pool.plain(mem.asBytes(&initial), 8), .own);
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .pool = &pool }));
    try pool.placeThreads();
    // A second image starts from the image again, also in a thread that ran the first.
    for (0..2) |_| {
        var code = try calling.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(Entry, id);
        try testing.expectEqual(@as(u64, 22), run(5));
        var result: [2]u64 = undefined;
        const thread = try std.Thread.spawn(.{}, Lane.worker, .{ run, &result });
        thread.join();
        try testing.expectEqualSlices(u64, &.{ 28, 49 }, &result);
        try testing.expectEqual(@as(u64, 23), run(1));
    }
    for (0..64) |i| {
        try testing.expectEqual(@as(u128, 17 + i), try eval.program(a, ts, &body, &.{i}, &.{}, 64, .{ .pool = &pool }));
    }
}

test "rust.code mutable static aliases share writes within one image" {
    const native = @import("native_test.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var module: ssa.Module = .{};
    var pool = Pool{ .allocator = a, .module = &module };
    defer pool.deinit();
    const def = ids.Def.fromRaw(3);
    const word = ty.Ty.i32;
    var body = try native.parse(a, "1 i32 i32 u64 u64; 2 copy 1; 2 add 2 1; 3 copy 1; 0 copy 3; ret");
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[2].ty = try ts.make(.{ .ptr = .{ .mutability = .mut, .ty = word } });
    locals[3].ty = locals[2].ty;
    const stmts = try a.dupe(g.Statement, body.statements);
    body.statements = stmts;
    body.projections = &.{.deref};
    stmts[0].assign.value = .{ .use = .{ .constant = .{ .ty = locals[2].ty, .value = .{ .static = def } } } };
    stmts[1].assign.place.path.len = 1;
    stmts[1].assign.value.binary.lhs.copy.path.len = 1;
    stmts[2].assign.value = .{ .use = .{ .constant = .{ .ty = locals[2].ty, .value = .{ .static = def } } } };
    stmts[3].assign.value.use.copy.path.len = 1;
    const initial: i32 = 2;
    try pool.static(def, try pool.plain(mem.asBytes(&initial), 4), .all);
    try testing.expectError(error.DuplicateStatic, pool.static(def, @fromBackingInt(0), .none));
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .pool = &pool }));
    for (0..2) |_| {
        var code = try calling.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (u64) callconv(.c) u64, id);
        try testing.expectEqual(@as(u64, 4), run(2));
        try testing.expectEqual(@as(u64, 7), run(3));
        try testing.expectEqual(@as(u128, 4), try eval.program(a, ts, &body, &.{2}, &.{}, 64, .{ .pool = &pool }));
    }
}

test "rust.code a literal has one read-only place, also when memory that is written to points at it" {
    const a = testing.allocator;
    var module: ssa.Module = .{};
    defer module.deinit(a);
    var pool = Pool{ .allocator = a, .module = &module };
    defer pool.deinit();
    const id = try pool.literal(.{ .text = @fromBackingInt(1), .kind = .str }, "key");
    try pool.static(.fromRaw(3), try pool.holding(&@as([8]u8, @splat(0)), 8, &.{.{ .offset = 0, .target = id }}), .all);
    const same = try pool.plain("key", 1);
    try pool.place(same, false);
    try testing.expect(!pool.image(id).state.placed.global);
    try testing.expectEqual(pool.image(id).state, pool.image(same).state);
    // Nobody can write to what another static points at, so it lies where equal data does.
    const owned = try pool.plain("owned", 1);
    try pool.static(
        .fromRaw(4),
        try pool.holding(&@as([8]u8, @splat(0)), 8, &.{.{ .offset = 0, .target = owned }}),
        .own,
    );
    const twin = try pool.plain("owned", 1);
    try pool.place(twin, false);
    try testing.expectEqual(pool.image(owned).state, pool.image(twin).state);
    // A literal that was placed first is no memory that the static could share with others.
    try pool.place(id, true);
}
