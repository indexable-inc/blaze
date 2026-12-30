//! Which lifetime the output of a function takes where it leaves one out.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const defs = @import("../names/defs.zig");
const ty = @import("../types/ty.zig");
const Def = ids.Def;

/// The lifetimes that the inputs of a function write or elide, for what its output elides. One that only a type's
/// value shows is not among them: neither those of `Self`, nor of `Self::X`, nor of an alias. Nor is one inside
/// a function pointer or `Fn(..)`, or bound by a `for<..>`.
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

/// The references of a receiver with `Self` in them, as in `Pin<&mut Self>` and `&Box<Self>`. Only what is written
/// counts: `Self`, or the type that the header of the impl names. An alias of that type does not lead to `Self`.
pub const SelfBorrow = struct {
    /// How often the type has named `Self` so far.
    mentions: u32 = 0,
    lent: Said = .none,

    /// Reads one node of the type.
    pub fn read(b: *SelfBorrow, q: anytype, d: Def, n: tree.Index) void {
        b.mentions += @intFromBool(switch (q.source(d).tree.get(n)) {
            .ty_self_implicit => true,
            .ty_path => |x| writesSelf(q, d, x.path),
            else => false,
        });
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
/// not through parentheses. A trait inside of a method is in the impl of that method.
fn header(q: anytype, d: Def) ?defs.Res {
    var owner = q.parent(d) orelse return null;
    while (q.kind(owner) != .impl) owner = q.parent(owner) orelse return null;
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
