//! Which concrete types own a value that must end explicitly. One graph per
//! query worker: a body adds the types it owns, and the answer of every node
//! is final once its batch settles, so instances share the walk.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const reads = @import("../types/reads.zig");
const Def = ids.Def;
const A = std.mem.Allocator;
const Ty = ty.Ty;
const ArrayList = std.ArrayList;

pub const Bits = packed struct(u8) {
    linear: bool = false,
    must_handle: bool = false,
    /// Some obligation has no `Drop`, so an error exit cannot abandon it.
    bound: bool = false,
    /// Some obligation is outside every field marked `#[blaze::consumes]`, so no `Drop` around it can take it over.
    loose: bool = false,
    _: u4 = 0,

    pub fn any(b: Bits) bool {
        return b.linear or b.must_handle;
    }

    pub fn join(a: Bits, b: Bits) Bits {
        return @bitCast(@as(u8, @bitCast(a)) | @as(u8, @bitCast(b)));
    }
};
pub const Part = struct {
    variant: u32 = 0,
    field: u32 = whole,
    node: u32,
    /// Marked `#[blaze::consumes]`: unsafe code can take the value out through a borrow.
    carried: bool = false,

    pub fn bits(p: Part, of: Bits) Bits {
        var b = of;
        if (p.carried) b.loose = false;
        return b;
    }
};
/// Elements of a sequence and the owner behind `PhantomData` have no field path.
pub const whole = std.math.maxInt(u32);
const Node = struct {
    t: Ty,
    mark: Bits = .{},
    /// Of the parts alone.
    held: Bits = .{},
    is_enum: bool = false,
    consumes_fields: bool = false,
    /// Its own `Drop` or `End` takes over what its fields carry. That body is then judged: flow/linear.zig.
    takes: bool = false,
    parts: struct { start: u32 = 0, len: u32 = 0 } = .{},
    /// What its marks and parts were read from, then those of its parts.
    from: reads.Ref = .none,

    fn inherit(n: *Node, part: Bits, field: bool) bool {
        // The destructor cannot answer for a caller's type argument or ignore an error.
        if (field and n.consumes_fields and !part.must_handle) return false;
        if (field and n.takes and !part.loose) return false;
        const joined = n.held.join(part);
        if (joined == n.held) return false;
        n.held = joined;
        return true;
    }

    pub fn bits(n: Node) Bits {
        return n.mark.join(n.held);
    }
};

pub const Callee = enum {
    plain,
    /// Safe and without a body. A value given to it never comes back.
    sink,
    /// Its caller vouches for what becomes of the places it borrows.
    hazard,
};

pub const Holding = struct {
    /// Only on a body-local graph. Provider obligations depend on the
    /// instantiated End signature in this body's environment.
    contexts: IdMap(Ty, void) = .empty,
    ids: IdMap(Ty, u32) = .empty,
    nodes: ArrayList(Node) = .empty,
    list: ArrayList(Part) = .empty,
    sinks: IdMap(Def, Callee) = .empty,
    sinks_from: reads.Origins(Def) = .{},

    pub fn find(h: *const Holding, t: Ty) ?u32 {
        const id = h.ids.get(t) orelse return null;
        return if (h.nodes.items[id].bits().any()) id else null;
    }

    pub fn marked(h: *const Holding, t: Ty) bool {
        return if (h.ids.get(t)) |id| h.nodes.items[id].mark.any() else false;
    }

    pub fn parts(h: *const Holding, id: u32) []const Part {
        const r = h.nodes.items[id].parts;
        return h.list.items[r.start..][0..r.len];
    }

    fn intern(h: *Holding, a: A, t: Ty) !u32 {
        const slot = try h.ids.getOrPut(a, t);
        if (!slot.found_existing) {
            slot.value_ptr.* = @intCast(h.nodes.items.len);
            try h.nodes.append(a, .{ .t = t });
        }
        return slot.value_ptr.*;
    }

    fn part(h: *Holding, solver: anytype, raw: Ty, variant: u32, field: u32, carried: bool) !void {
        const ts = solver.ts;
        var t = raw;
        if (ts.flags(t).has_alias and !ts.flags(t).has_param and (try solver.normalize(&t)).status != .yes) {
            return error.GapLinearProjection;
        }
        t = try fold.erase(ts, t);
        switch (ts.tag(t)) {
            .adt, .tuple, .array, .slice => {},
            // A parameter is decided in each instance. References and pointers own
            // nothing, and a callable is refused where it captures an obligation.
            else => return,
        }
        try h.list.append(solver.q.a, .{
            .variant = variant,
            .field = field,
            .node = try h.intern(solver.q.a, t),
            .carried = carried,
        });
    }

    /// The types that `t`, a field of an owner, carries in fields marked `#[blaze::consumes]`.
    fn carries(solver: anytype, t: Ty, list: *ArrayList(Ty)) !void {
        const ts = solver.ts;
        if (ts.tag(t) != .adt) return;
        const x = ts.get(t).adt;
        for ((try solver.q.adt(x.def)).variants) |variant| {
            for (variant.fields) |field| {
                if (!(try solver.q.marks(field)).contains(.consumes)) continue;
                try list.append(solver.q.a, try fold.erase(ts, try fold.subst(ts, try solver.q.typeOf(field), x.args)));
            }
        }
    }

    /// Whether `t` is a marker of nothing but what a field carries, which is then one value and not two.
    fn repeated(solver: anytype, t: Ty, list: []const Ty) !bool {
        const ts = solver.ts;
        if (list.len == 0 or ts.tag(t) != .adt or !(try solver.q.adt(ts.get(t).adt.def)).flags.phantom_data) {
            return false;
        }
        for (ts.items(ts.get(t).adt.args)) |arg| {
            if (arg.sort != .ty) continue;
            if (std.mem.indexOfScalar(Ty, list, try fold.erase(ts, arg.term())) == null) return false;
        }
        return true;
    }

    fn expand(h: *Holding, solver: anytype, id: usize, comptime reach: type) !void {
        const ts = solver.ts;
        const q = solver.q;
        const t = h.nodes.items[id].t;
        const start = h.list.items.len;
        const record = reads.from(q);
        if (record) |x| {
            x.open();
            h.nodes.items[id].from = x.here();
        }
        defer if (record) |x| {
            _ = x.close();
        };
        switch (ts.get(t)) {
            .tuple => |v| for (ts.items(v.elems), 0..) |f, i| try h.part(solver, f.term(), 0, @intCast(i), false),
            .slice => |v| try h.part(solver, v.elem, 0, whole, false),
            .array => |v| {
                const n = ts.get(v.len);
                if (n != .ct_int or n.ct_int.w0 | n.ct_int.w1 | n.ct_int.w2 | n.ct_int.w3 != 0) {
                    try h.part(solver, v.elem, 0, whole, false);
                }
            },
            .adt => |v| {
                const marks = try q.marks(v.def);
                const info = try q.adt(v.def);
                var mark: Bits = .{
                    .linear = marks.contains(.linear) or h.contexts.contains(t),
                    .must_handle = marks.contains(.must_handle),
                };
                mark.loose = mark.any();
                if (mark.any()) {
                    const tr = q.lang(.drop) orelse return error.GapDropLangItem;
                    mark.bound = !mark.linear or
                        ts.flags(t).has_param or
                        try solver.selectImpl(tr, try ts.list(&.{.of(.ty, t)})) == null;
                }
                h.nodes.items[id].mark = mark;
                h.nodes.items[id].is_enum = info.kind == .enum_;
                const plain = !mark.any() and !info.flags.owned_box and info.kind != .union_;
                const consumes = plain and try reach.consumesFields(q, v.def);
                h.nodes.items[id].consumes_fields = consumes;
                const takes = plain and !info.flags.phantom_data and try reach.ends(q, v.def);
                h.nodes.items[id].takes = takes;
                if (info.flags.phantom_data or consumes) {
                    for (ts.items(v.args)) |arg| if (arg.sort == .ty) try h.part(solver, arg.term(), 0, whole, false);
                }
                if (!info.flags.phantom_data and info.kind != .union_) {
                    var carried: ArrayList(Ty) = .empty;
                    if (takes) {
                        for (info.variants) |variant| {
                            for (variant.fields) |field| {
                                try carries(solver, try fold.subst(ts, try q.typeOf(field), v.args), &carried);
                            }
                        }
                    }
                    for (info.variants, 0..) |variant, i| {
                        for (variant.fields, 0..) |field, j| {
                            const ft = try fold.subst(ts, try q.typeOf(field), v.args);
                            if (!try repeated(solver, ft, carried.items)) {
                                try h.part(
                                    solver,
                                    ft,
                                    @intCast(i),
                                    @intCast(j),
                                    (try q.marks(field)).contains(.consumes),
                                );
                            }
                        }
                    }
                }
            },
            else => {},
        }
        h.nodes.items[id].parts = .{ .start = @intCast(start), .len = @intCast(h.list.items.len - start) };
    }

    /// Adds the owned types of one body and settles them.
    /// `receiver` is what the body ends, which it can reach through a borrow alone.
    pub fn collect(h: *Holding, solver: anytype, types: anytype, receiver: ?Ty, comptime reach: type) !void {
        const a = solver.q.a;
        errdefer h.* = .{};
        const base = h.nodes.items.len;
        var owned: ArrayList(u32) = .empty;
        if (receiver) |t| try owned.append(a, try h.intern(a, t));
        var it = types.iterator();
        while (it.next()) |entry| switch (solver.ts.tag(entry.key_ptr.*)) {
            .adt => {
                if (entry.value_ptr.* != .copy) {
                    const flags = solver.ts.flags(entry.key_ptr.*);
                    var t = entry.key_ptr.*;
                    if (flags.has_alias and !flags.has_param) {
                        if ((try solver.normalize(&t)).status != .yes) return error.GapLinearProjection;
                        t = try fold.erase(solver.ts, t);
                    }
                    const id = try h.intern(a, t);
                    try h.ids.put(a, entry.key_ptr.*, id);
                    try owned.append(a, id);
                } else {
                    const marks = try solver.q.marks(solver.ts.field(entry.key_ptr.*, .adt, .def));
                    // A copy is a second value made where nothing moves.
                    if (marks.contains(.linear) or marks.contains(.must_handle)) return error.LinearCopy;
                }
            },
            .tuple, .array => if (entry.value_ptr.* != .copy) {
                try owned.append(a, try h.intern(a, entry.key_ptr.*));
            },
            // A signature can name what it returns by a projection such as `Self::Buffer`.
            .alias => if (entry.value_ptr.* != .copy) {
                var t = entry.key_ptr.*;
                if ((try solver.normalize(&t)).status != .yes) continue;
                t = try fold.erase(solver.ts, t);
                switch (solver.ts.tag(t)) {
                    .adt, .tuple, .array => {},
                    else => continue,
                }
                const id = try h.intern(a, t);
                try h.ids.put(a, entry.key_ptr.*, id);
                try owned.append(a, id);
            },
            else => {},
        };
        var i = base;
        while (i < h.nodes.items.len) : (i += 1) {
            if (i - base >= 1 << 16) return error.GapLinearTypeDepth;
            try h.expand(solver, i, reach);
        }
        if (reads.from(solver.q)) |x| {
            for (h.nodes.items[base..], base..) |node, id| {
                for (h.parts(@intCast(id))) |p| x.also(node.from, h.nodes.items[p.node].from);
            }
            for (owned.items) |id| x.touch(h.nodes.items[id].from);
        }
        // Obligations flow from parts to owners. Recursive types need the
        // whole batch, so no answer is read before this loop ends.
        const n = h.nodes.items.len - base;
        if (n == 0) return;
        const Link = struct { offset: u16, field: bool, carried: bool, next: u32 };
        const none = std.math.maxInt(u32);
        const heads = try a.alloc(u32, n);
        @memset(heads, none);
        var links: ArrayList(Link) = .empty;
        var work: ArrayList(u32) = .empty;
        for (h.nodes.items[base..], base..) |*node, id| {
            for (h.parts(@intCast(id))) |p| {
                if (p.node < base) {
                    _ = node.inherit(p.bits(h.nodes.items[p.node].bits()), p.field != whole);
                    continue;
                }
                try links.append(a, .{
                    .offset = @intCast(id - base),
                    .field = p.field != whole,
                    .carried = p.carried,
                    .next = heads[p.node - base],
                });
                heads[p.node - base] = @intCast(links.items.len - 1);
            }
            if (node.bits().any()) try work.append(a, @intCast(id));
        }
        while (work.pop()) |id| {
            const whole_bits = h.nodes.items[id].bits();
            var l = heads[id - base];
            while (l != none) : (l = links.items[l].next) {
                const owner = base + links.items[l].offset;
                const bits = (Part{ .node = @intCast(id), .carried = links.items[l].carried }).bits(whole_bits);
                if (h.nodes.items[owner].inherit(bits, links.items[l].field)) try work.append(a, @intCast(owner));
            }
        }
    }

    pub fn callee(h: *Holding, q: anytype, d: Def) !void {
        const slot = try h.sinks.getOrPut(q.a, d);
        if (slot.found_existing) return h.sinks_from.met(reads.from(q), d);
        slot.value_ptr.* = .plain;
        if (reads.from(q)) |x| x.open();
        defer h.sinks_from.close(reads.from(q), d);
        const node = q.node(d);
        if (node != .item_fn) return;
        if (q.types.field((try q.signature(d)).sig, .sig, .flags).is_unsafe) {
            slot.value_ptr.* = .hazard;
            return;
        }
        const foreign = if (q.parent(d)) |p| q.kind(p) == .foreign_mod else false;
        if (!foreign and !@import("data.zig").hasAttribute(q, d, .rustc_intrinsic)) return;
        if (!(try q.marks(d)).contains(.consumes)) slot.value_ptr.* = .sink;
    }
};
