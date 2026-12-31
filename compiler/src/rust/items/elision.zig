//! The lifetimes that the inputs of a function offer to an output that leaves its own out.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const defs = @import("../names/defs.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const Error = @import("../types/query.zig").Error;
const Def = ids.Def;

/// The lifetime that some inputs of a function offer to its output.
pub const Said = union(enum) {
    none,
    unique: ty.Region,
    /// More than one, or one that an output cannot name.
    unusable,

    pub fn output(s: Said) ?ty.Region {
        return if (s == .unique) s.unique else null;
    }

    /// What `s` says, or `other` where it says nothing.
    pub fn orElse(s: Said, other: Said) Said {
        return if (s == .none) other else s;
    }

    pub fn add(s: *Said, q: anytype, r: ty.Region, depth: u32) !void {
        var at = r;
        switch (q.types.get(r)) {
            .re_bound => |b| {
                if (b.depth < depth) return;
                at = try q.types.make(.{ .re_bound = .{ .depth = b.depth - depth, .index = b.index } });
            },
            .re_param, .re_static => {},
            else => return,
        }
        switch (s.*) {
            .none => s.* = .{ .unique = at },
            .unique => |previous| if (previous != at) {
                s.* = .unusable;
            },
            .unusable => {},
        }
    }
};

/// What the inputs of a function offer to its output.
pub const Offered = struct {
    receiver: Said = .none,
    others: Said = .none,
    /// See `SelfBorrow.unread`.
    unread: bool = false,
};

/// The references of a receiver with `Self` in them, as in `Pin<&mut Self>` and `&Box<Self>`. Only what is written
/// counts: `Self`, or the type that the header of the impl names. An alias of that type does not lead to `Self`.
/// Blaze 2027 goes by the type instead: `typeLends`.
pub const SelfBorrow = struct {
    /// How often the type has named `Self` so far.
    mentions: u32 = 0,
    lent: Said = .none,
    /// The type has an `impl Trait` with arguments, as in `impl Tr<&Self>`. They are read elsewhere and can hold more
    /// of these references, so `lent` is not all that the receiver says.
    unread: bool = false,

    /// Reads one node of the type.
    pub fn read(b: *SelfBorrow, q: anytype, d: Def, n: tree.Index) void {
        const t = &q.source(d).tree;
        switch (t.get(n)) {
            .ty_self_implicit => b.mentions += 1,
            .ty_path => |x| b.mentions += @intFromBool(writesSelf(q, d, x.path)),
            .ty_impl => |x| for (t.list(x.bounds)) |bound| {
                if (t.tag(bound) != .bound_trait) continue;
                for (t.list(t.as(.path, t.as(.bound_trait, bound).path).segments)) |segment| {
                    if (t.as(.segment, segment).args != .none) b.unread = true;
                }
            },
            else => {},
        }
    }

    /// Notes such a reference with the lifetime `r`, `depth` binders inside of the signature.
    pub fn lend(b: *SelfBorrow, q: anytype, r: ty.Region, depth: u32) !void {
        const region = q.types.get(r);
        if (region == .re_bound and region.re_bound.depth < depth) {
            // A `for<..>` or `fn(..)` inside of the type binds it.
            b.lent = .unusable;
            return;
        }
        try b.lent.add(q, r, depth);
    }
};

fn writesSelf(q: anytype, d: Def, path: tree.Index) bool {
    const found = q.path(d, path) orelse return false;
    if (found.unresolved != 0) return false;
    return found.res == .self_type or std.meta.eql(header(q, d), found.res);
}

/// The struct, enum, union or primitive type that the header of the nearest impl around `d` names, through macros but
/// not through parentheses. A trait inside of a method is in the impl of that method. One inside of the header of an
/// impl is not in that impl.
fn header(q: anytype, d: Def) ?defs.Res {
    var item = d;
    const owner = while (q.parent(item)) |around| : (item = around) {
        if (q.kind(around) == .impl) switch (q.kind(item)) {
            .assoc_fn, .assoc_const, .assoc_type => break around,
            else => {},
        };
    } else return null;
    const crate = q.fact(owner, .shell);
    var at: defs.Place = .{ .buffer = q.bufferOf(owner), .node = q.node(owner).item_impl.self };
    // Ends: a macro's output is a buffer of its own, and expansion has a depth limit.
    while (q.src(owner, at).tree.tag(at.node) == .ty_macro) at = crate.output(at) orelse return null;
    const t = q.src(owner, at).tree;
    if (t.tag(at.node) != .ty_path) return null;
    const found = crate.path(.{ .buffer = at.buffer, .node = t.as(.ty_path, at.node).path }) orelse return null;
    if (found.unresolved != 0) return null;
    return switch (found.res) {
        .prim, .arbitrary_int => found.res,
        .def => |def| switch (q.kind(def)) {
            .struct_, .enum_, .union_ => found.res,
            else => null,
        },
        else => null,
    };
}

/// What a receiver of the type `receiver` lends in Blaze 2027: the lifetime of its references to something that holds
/// `self`, however either is written.
pub fn typeLends(q: anytype, d: Def, receiver: ty.Ty, self: ty.Ty) Error!Said {
    var walk: Walk(@TypeOf(q)) = .{ .q = q, .self = self };
    _ = walk.visit(receiver) catch |err| switch (err) {
        error.TooDeep => return q.gap(d, "elision nesting"),
        else => |e| return e,
    };
    return walk.lent;
}

fn Walk(Q: type) type {
    return struct {
        q: Q,
        self: ty.Ty,
        found: bool = false,
        lent: Said = .none,
        nesting: u32 = 0,

        pub fn visit(w: *@This(), t: ty.Term) (ty.Error || error{TooDeep})!ty.Term {
            if (t == w.self) {
                w.found = true;
                return t;
            }
            if (w.nesting == ty.nesting_limit) return error.TooDeep;
            w.nesting += 1;
            defer w.nesting -= 1;
            switch (w.q.types.get(t)) {
                .ref => |r| {
                    const outside = w.found;
                    w.found = false;
                    _ = try w.visit(r.ty);
                    if (w.found) try w.lent.add(w.q, r.region, 0);
                    w.found = w.found or outside;
                    return t;
                },
                // A region bound inside is not one of the signature's.
                .fn_ptr, .dynamic => return t,
                else => return fold.mapChildren(w.q.types, t, w),
            }
        }
    };
}
